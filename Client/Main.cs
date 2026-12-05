using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Net;
using System.Threading;
using System.Windows.Forms;
using GTA;
using GTA.Math;
using GTA.Native;
using Lidgren.Network;
using Newtonsoft.Json;
using ProtoBuf;
using Control = GTA.Control;
using System.Text.RegularExpressions;
using System.Globalization;
using MaxMind.GeoIP2;
using MaxMind.GeoIP2.Exceptions;
using GTA.UI;
using LemonUI;
using LemonUI.Menus;

#if VOICE
using NAudio.Wave;
#endif

namespace GTACoOp
{
    public class Main : Script
    {
        public static PlayerSettings PlayerSettings;
        public static ScriptVersion LocalScriptVersion = ScriptVersion.VERSION_0_9_4;

        private readonly NativeMenu _mainMenu;
        public NativeMenu _serverBrowserMenu;
        private readonly NativeMenu _settingsMenu;
        private readonly ObjectPool _menuPool;

        private string _clientIp;
        private string _masterIP;
        private readonly Chat _chat;

        private static NetClient _client;
        private static NetPeerConfiguration _config;

        private static int _channel;

        private readonly Queue<Action> _threadJumping;
        private string _password;
        private bool _lastDead;
        private bool _wasTyping;
        private DebugWindow _debug;

        // STATS
        private static int _bytesSent = 0;
        private static int _bytesReceived = 0;

        private static int _messagesSent = 0;
        private static int _messagesReceived = 0;
        private string _lastIP = "";
        private int _lastPort = 4499;
        //

        private bool debug;

        public static Debug DebugLogger;
        private static Logger _logger;

        private bool _isGoingToCar;

        public static Dictionary<long, SyncPed> Opponents;
        public static Dictionary<string, SyncPed> Npcs;
        public static float Latency;
        private int Port;

        private static Dictionary<int, int> _emptyVehicleMods;
        private Dictionary<string, NativeData> _tickNatives;
        private Dictionary<string, NativeData> _dcNatives;
        private List<int> _entityCleanup;
        private List<int> _blipCleanup;

        private static Dictionary<int, int> _vehMods = new Dictionary<int, int>();
        private static Dictionary<int, int> _pedClothes = new Dictionary<int, int>();

        private static PlayerList _playerList;

        private static NativeItem _passItem;

        // whether player blips are enabled
        private bool _blips = true;

        // Combat / Anti-ESC tracking
        private static int _lastCombatTime;
        private static int _lastPauseWarnTime;
        private static bool _strictAntiEsc = false;

        // Verified GTA V 64-bit native hashes
        private const Hash N_IS_PED_RAGDOLL = (Hash)0x47E4E977581C5B55;
        private const Hash N_SET_PED_TO_RAGDOLL = (Hash)0xAE99FB955581844A;
        private const Hash N_IS_ENTITY_ON_FIRE = (Hash)0x28D3FED7190D3A0B;
        private const Hash N_IS_PED_RELOADING = (Hash)0x24B100C68C645951;
        private const Hash N_IS_PED_IN_MELEE_COMBAT = (Hash)0x4E209B2C1EAD5159;
        private const Hash N_GET_PED_STEALTH_MOVEMENT = (Hash)0x7C2AC9CA66575FBF;
        private const Hash N_IS_PED_IN_COVER = (Hash)0x60DFD0691A170B88;
        private const Hash N_IS_PED_IN_COVER_FACING_LEFT = (Hash)0x845333B3150583AB;
        private const Hash N_IS_PED_SWIMMING = (Hash)0x9DE327631295B4C2;
        private const Hash N_IS_PED_SWIMMING_UNDER_WATER = (Hash)0xC024869A53992F34;
        private const Hash N_IS_PED_DIVING = (Hash)0x5527B8246FEF9B11;
        private const Hash N_IS_PED_CLIMBING = (Hash)0x53E8CB4F48BFE623;
        private const Hash N_IS_PED_VAULTING = (Hash)0x117C70D1F5730B5E;
        private const Hash N_IS_PED_GETTING_UP = (Hash)0x2A74E1D5F2F00EEC;
        private const Hash N_IS_PED_WALKING = (Hash)0xDE4C184B2B9B071A;
        private const Hash N_IS_PED_RUNNING = (Hash)0xC5286FFC176F28A2;
        private const Hash N_IS_PED_SPRINTING = (Hash)0x57E457CD2C0FC168;
        private const Hash N_GET_IS_TASK_ACTIVE = (Hash)0xB0760331C7AA4155;
        private const Hash N_IS_ENTITY_IN_AIR = (Hash)0x886E37EC497200B6;
        private const Hash N_IS_PAUSE_MENU_ACTIVE = (Hash)0xB0034A223497FFCB;
        private const Hash N_SET_FRONTEND_ACTIVE = (Hash)0x745711A75AB09277;
        private const Hash N_DISABLE_CONTROL_ACTION = (Hash)0xFE99B66D079CF6BC;

#if VOICE
        // NAUDIO
        private static WaveInEvent _waveInput;
        private static WaveOut _waveOutput;
        private static WaveFileWriter _waveWriter;

        private static BufferedWaveProvider _playBuffer;

        private static bool _isTalking = false;
#endif

        private enum NativeType
        {
            Unknown = 0,
            ReturnsBlip = 1,
            ReturnsEntity = 2,
            ReturnsEntityNeedsModel1 = 3,
            ReturnsEntityNeedsModel2 = 4,
            ReturnsEntityNeedsModel3 = 5,
        }

        public static Logger Logger
        {
            get
            {
                return _logger;
            }
        }

        public static void RegisterCombatAction()
        {
            _lastCombatTime = Game.GameTime;
        }

        private static uint CollectExtendedFlags(Ped ped, out float moveBlend)
        {
            uint flags = 0;
            moveBlend = 0f;

            if (Function.Call<bool>(N_IS_PED_RAGDOLL, ped.Handle)) flags |= (uint)PedExtendedFlags.IsRagdoll;
            if (ped.IsDead || ped.Health <= 0) flags |= (uint)PedExtendedFlags.IsDead;
            if (Function.Call<bool>(N_IS_ENTITY_ON_FIRE, ped.Handle)) flags |= (uint)PedExtendedFlags.IsOnFire;
            if (Function.Call<bool>(N_IS_PED_RELOADING, ped.Handle)) flags |= (uint)PedExtendedFlags.IsReloading;
            if (Function.Call<bool>(N_IS_PED_IN_MELEE_COMBAT, ped.Handle) || Function.Call<bool>(N_GET_IS_TASK_ACTIVE, ped.Handle, 130))
                flags |= (uint)PedExtendedFlags.IsInMeleeCombat;
            if (Function.Call<bool>(N_GET_PED_STEALTH_MOVEMENT, ped.Handle)) flags |= (uint)PedExtendedFlags.IsStealth;
            if (Function.Call<bool>(N_IS_PED_IN_COVER, ped.Handle, false))
            {
                flags |= (uint)PedExtendedFlags.IsInCover;
                if (Function.Call<bool>(N_IS_PED_IN_COVER_FACING_LEFT, ped.Handle))
                    flags |= (uint)PedExtendedFlags.IsCoverFacingLeft;
            }
            if (Function.Call<bool>(N_IS_PED_SWIMMING, ped.Handle)) flags |= (uint)PedExtendedFlags.IsSwimming;
            if (Function.Call<bool>(N_IS_PED_SWIMMING_UNDER_WATER, ped.Handle)) flags |= (uint)PedExtendedFlags.IsSwimmingUnderWater;
            if (Function.Call<bool>(N_IS_PED_DIVING, ped.Handle)) flags |= (uint)PedExtendedFlags.IsDiving;
            if (Function.Call<bool>(N_IS_PED_CLIMBING, ped.Handle)) flags |= (uint)PedExtendedFlags.IsClimbing;
            if (Function.Call<bool>(N_IS_PED_VAULTING, ped.Handle)) flags |= (uint)PedExtendedFlags.IsVaulting;
            if (Function.Call<bool>(N_GET_IS_TASK_ACTIVE, ped.Handle, 1)) flags |= (uint)PedExtendedFlags.IsOnLadder;
            if (Function.Call<bool>(N_IS_PED_GETTING_UP, ped.Handle)) flags |= (uint)PedExtendedFlags.IsGettingUp;

            if (Function.Call<bool>(N_IS_PED_SPRINTING, ped.Handle))
            {
                flags |= (uint)PedExtendedFlags.IsSprinting;
                moveBlend = 3.0f;
            }
            else if (Function.Call<bool>(N_IS_PED_RUNNING, ped.Handle))
            {
                flags |= (uint)PedExtendedFlags.IsRunning;
                moveBlend = 2.0f;
            }
            else if (Function.Call<bool>(N_IS_PED_WALKING, ped.Handle))
            {
                flags |= (uint)PedExtendedFlags.IsWalking;
                moveBlend = 1.0f;
            }

            return flags;
        }

        public static void SendPlayerHit(long targetId, int damage, Vector3 impulse, byte hitType, int weaponHash, int ragdollDuration)
        {
            if (_client == null || _client.ConnectionStatus != NetConnectionStatus.Connected)
                return;

            var hit = new PlayerHitData
            {
                TargetId = targetId,
                Damage = damage,
                Impulse = impulse.ToLVector(),
                HitType = hitType,
                WeaponHash = weaponHash,
                RagdollDuration = ragdollDuration
            };

            var bin = SerializeBinary(hit);
            var msg = _client.CreateMessage();
            msg.Write((int)PacketType.PlayerHit);
            msg.Write(bin.Length);
            msg.Write(bin);
            _client.SendMessage(msg, NetDeliveryMethod.ReliableOrdered, _channel);

            _bytesSent += bin.Length;
            _messagesSent++;
        }

        public static string ReadableScriptVersion()
        {
            return Regex.Replace(Regex.Replace(LocalScriptVersion.ToString(), "VERSION_", "", RegexOptions.IgnoreCase), "_", ".", RegexOptions.IgnoreCase);
        }

        public Main()
        {
#if VOICE
            //NAUDIO
            _waveInput = new WaveInEvent();
            _waveOutput = new WaveOut();
            _waveInput.BufferMilliseconds = 15;
            _waveInput.NumberOfBuffers = 3;

            // Sets the input device is the default one.
            _waveInput.DeviceNumber = 0;
            _waveInput.DataAvailable += SendVoiceData;
            _waveInput.WaveFormat = new WaveFormat(44200, 2);

            var voiceStream = new MemoryStream();
            _waveWriter = new WaveFileWriter(voiceStream, _waveInput.WaveFormat);

            _playBuffer = new BufferedWaveProvider(_waveInput.WaveFormat);

            _waveOutput.Init(_playBuffer);
            _waveOutput.Play();
#endif
            try
            {
                PlayerSettings = Util.ReadSettings(Program.Location + Path.DirectorySeparatorChar + "ClientSettings.xml");
            }
            catch (Exception)
            {
                Notification.Show("Failed to open ClientSettings.xml, will use default settings");
                PlayerSettings = new PlayerSettings();
            }

            _threadJumping = new Queue<Action>();

            Opponents = new Dictionary<long, SyncPed>();
            Npcs = new Dictionary<string, SyncPed>();
            _tickNatives = new Dictionary<string, NativeData>();
            _dcNatives = new Dictionary<string, NativeData>();

            _entityCleanup = new List<int>();
            _blipCleanup = new List<int>();

            _emptyVehicleMods = new Dictionary<int, int>();
            for (int i = 0; i < 50; i++) _emptyVehicleMods.Add(i, 0);

            _chat = new Chat();
            _chat.OnComplete += (sender, args) =>
            {
                var message = _chat.CurrentInput;
                if (!string.IsNullOrWhiteSpace(message))
                {
                    var obj = new ChatData()
                    {
                        Message = message,
                    };
                    var data = SerializeBinary(obj);

                    var msg = _client.CreateMessage();
                    msg.Write((int)PacketType.ChatData);
                    msg.Write(data.Length);
                    msg.Write(data);
                    _client.SendMessage(msg, NetDeliveryMethod.ReliableOrdered, 1);
                }
                _chat.IsFocused = false;
            };

            Tick += OnTick;
            Aborted += OnShutdown;
            KeyDown += OnKeyDown;

            KeyUp += (sender, args) =>
            {
                if (args.KeyCode == Keys.Escape && _wasTyping)
                {
                    _wasTyping = false;
                }
            };

            _config = new NetPeerConfiguration("GTAVOnlineRaces");
            _config.Port = 8888;
            _config.EnableMessageType(NetIncomingMessageType.ConnectionLatencyUpdated);

            #region Menu Set up
            // #warning Affects performance when open, drops from 80~100 on a GTX 980 to high 30s ~ 60
            _menuPool = new ObjectPool();

            _mainMenu = new NativeMenu("GTA CooP", "MAIN MENU");
            _settingsMenu = new NativeMenu("GTA CooP", "Client Settings");
            _settingsMenu.Width += 100;
            _serverBrowserMenu = new NativeMenu("GTA CooP", "Server Browser");
            _serverBrowserMenu.Width += 300;
            _serverBrowserMenu.UseMouse = false;
            _serverBrowserMenu.ItemCount = CountVisibility.Always;
            _serverBrowserMenu.Opening += (object sender, System.ComponentModel.CancelEventArgs e) =>
            {
                RebuildServerBrowser();
            };
            _serverBrowserMenu.Closing += (object sender, System.ComponentModel.CancelEventArgs e) =>
            {
                _serverBrowserMenu.Clear();
            };

            var listenItem = new NativeItem("Server IP");
            listenItem.AltTitle = PlayerSettings.LastIP;
            listenItem.Activated += (menu, item) =>
            {
                _clientIp = Game.GetUserInput(listenItem.AltTitle);
                if (!string.IsNullOrWhiteSpace(_clientIp))
                {
                    PlayerSettings.LastIP = _clientIp;
                    Util.SaveSettings(null);
                    listenItem.AltTitle = PlayerSettings.LastIP;
                }
            };

            var portItem = new NativeItem("Port");
            portItem.AltTitle = PlayerSettings.LastPort.ToString();
            Port = PlayerSettings.LastPort;
            portItem.Activated += (menu, item) =>
            {
                string newPort = Game.GetUserInput(Port.ToString());
                int nPort; bool success = int.TryParse(newPort, out nPort);
                if (!success)
                {
                    Notification.Show("Wrong port format.");
                    return;
                }
                Port = nPort;
                PlayerSettings.LastPort = nPort;
                Util.SaveSettings(null);
                portItem.AltTitle = nPort.ToString();
            };

            _passItem = new NativeItem("Password");
            if (PlayerSettings.HidePasswords)
            {
                _passItem.AltTitle = new String('*', PlayerSettings.LastPassword.Length);
            }
            else
            {
                _passItem.AltTitle = PlayerSettings.LastPassword.ToString();
            }

            _password = PlayerSettings.LastPassword;

            _passItem.Activated += (menu, item) =>
            {
                string lastPassword = Game.GetUserInput(_passItem.AltTitle);
                if (!string.IsNullOrEmpty(lastPassword))
                {
                    PlayerSettings.LastPassword = lastPassword;
                    Util.SaveSettings(null);
                    if (PlayerSettings.HidePasswords)
                    {
                        _passItem.AltTitle = new String('*', lastPassword.Length);
                    }
                    else
                    {
                        _passItem.AltTitle = lastPassword;
                    }

                    _password = lastPassword;
                }
            };

            var connectItem = new NativeItem("Connect");
            _clientIp = PlayerSettings.LastIP;
            connectItem.Activated += (sender, item) =>
            {
                if (!IsOnServer())
                {
                    if (string.IsNullOrEmpty(_clientIp))
                    {
                        Notification.Show("No IP adress specified.");
                        return;
                    }

                    ConnectToServer(_clientIp, Port);
                }
                else
                {
                    if (_client != null) _client.Disconnect("Connection closed by peer.");
                }
            };

            var aboutItem = new NativeItem("About", "~g~GTA V~w~ Coop mod v" + ReadableScriptVersion() + " by ~b~community~w~");
            aboutItem.Activated += (menu, item) =>
            {
                Notification.Show("Credits: Guad, Bluscream, wolfmitchell, TheIndra, oldnapalm, EntenKoeniq, BsCaBl");
            };

            _mainMenu.AddSubMenu(_serverBrowserMenu);
            _mainMenu.Add(connectItem);
            _mainMenu.Add(listenItem);
            _mainMenu.Add(portItem);
            _mainMenu.Add(_passItem);
            _mainMenu.AddSubMenu(_settingsMenu);
            _mainMenu.Add(aboutItem);

            var nameItem = new NativeItem("Display Name");
            nameItem.AltTitle = PlayerSettings.Username;
            nameItem.Activated += (menu, item) =>
            {
                string _DisplayName = Game.GetUserInput();
                if (!string.IsNullOrWhiteSpace(_DisplayName))
                {
                    PlayerSettings.Username = _DisplayName;
                    Util.SaveSettings(null);
                    nameItem.AltTitle = PlayerSettings.Username;
                }
            };

#if VOICE
            var inputDeviceItem = WaveIn.DeviceCount > 0 ? new NativeListItem<string>("Input device", GetInputDevices().ToArray()) : null;
            if (inputDeviceItem != null)
            {
                inputDeviceItem.SelectedIndex = 0;
                inputDeviceItem.ItemChanged += (sender, e) => { _waveInput.DeviceNumber = inputDeviceItem.SelectedIndex; };
            }
#endif

            var masterItem = new NativeItem("Master Server");
            masterItem.AltTitle = PlayerSettings.MasterServerAddress;
            masterItem.Activated += (menu, item) =>
            {
                _masterIP = Game.GetUserInput();
                if (!string.IsNullOrWhiteSpace(_masterIP))
                {
                    PlayerSettings.MasterServerAddress = _masterIP;
                    Util.SaveSettings(null);
                    masterItem.AltTitle = PlayerSettings.MasterServerAddress;
                }
            };

            var backupMasterItem = new NativeItem("Backup Master Server");
            backupMasterItem.AltTitle = PlayerSettings.BackupMasterServerAddress;
            backupMasterItem.Activated += (menu, item) =>
            {
                var _input = Game.GetUserInput();
                if (!string.IsNullOrWhiteSpace(_input))
                {
                    PlayerSettings.BackupMasterServerAddress = _input;
                    Util.SaveSettings(null);
                    backupMasterItem.AltTitle = PlayerSettings.BackupMasterServerAddress;
                }
            };

            var chatLogItem = new NativeCheckboxItem("Log Chats", PlayerSettings.ChatLog);
            chatLogItem.CheckboxChanged += (item, check) =>
            {
                PlayerSettings.ChatLog = chatLogItem.Checked;
                Util.SaveSettings(null);
            };

            var hidePasswordsItem = new NativeCheckboxItem("Hide Passwords (Restart required)", PlayerSettings.HidePasswords);
            hidePasswordsItem.CheckboxChanged += (item, check) =>
            {
                PlayerSettings.HidePasswords = hidePasswordsItem.Checked;
                Util.SaveSettings(null);
            };

            var npcItem = new NativeCheckboxItem("Share NPCs", PlayerSettings.SyncWorld);
            npcItem.CheckboxChanged += (item, check) =>
            {
                if (!npcItem.Checked && _client != null)
                {
                    var msg = _client.CreateMessage();
                    var obj = new PlayerDisconnect();
                    obj.Id = _client.UniqueIdentifier;
                    var bin = SerializeBinary(obj);

                    msg.Write((int)PacketType.WorldSharingStop);
                    msg.Write(bin.Length);
                    msg.Write(bin);

                    _client.SendMessage(msg, NetDeliveryMethod.ReliableOrdered, 3);
                }
                PlayerSettings.SyncWorld = npcItem.Checked;
                Util.SaveSettings(null);
            };

            var disableTrafficItem = new NativeCheckboxItem("Disable Traffic", PlayerSettings.DisableTraffic);
            disableTrafficItem.CheckboxChanged += (item, check) =>
            {
                if (disableTrafficItem.Checked && IsOnServer())
                {
                    var pos = Game.Player.Character.Position;
                    Function.Call(Hash.CLEAR_AREA_OF_VEHICLES, pos.X, pos.Y, pos.Z, 1000f, 0);
                }
                PlayerSettings.DisableTraffic = disableTrafficItem.Checked;
                Util.SaveSettings(null);
            };

            var disablePedsItem = new NativeCheckboxItem("Disable Peds", PlayerSettings.DisablePeds);
            disablePedsItem.CheckboxChanged += (item, check) =>
            {
                if (disablePedsItem.Checked && IsOnServer())
                {
                    var pos = Game.Player.Character.Position;
                    Function.Call(Hash.CLEAR_AREA_OF_PEDS, pos.X, pos.Y, pos.Z, 1000f, 0);
                }
                PlayerSettings.DisablePeds = disablePedsItem.Checked;
                Util.SaveSettings(null);
            };

            var autoConnectItem = new NativeCheckboxItem("Auto Connect On Startup", PlayerSettings.AutoConnect);
            autoConnectItem.CheckboxChanged += (item, check) =>
            {
                PlayerSettings.AutoConnect = autoConnectItem.Checked;
                Util.SaveSettings(null);
            };

            var autoReconnectItem = new NativeCheckboxItem("Auto Reconnect", PlayerSettings.AutoReconnect);
            autoReconnectItem.CheckboxChanged += (item, check) =>
            {
                PlayerSettings.AutoReconnect = autoReconnectItem.Checked;
                Util.SaveSettings(null);
            };
            var autoLoginItem = new NativeItem("Auto Login");
            if (PlayerSettings.HidePasswords)
            {
                autoLoginItem.AltTitle = new String('*', PlayerSettings.AutoLogin.Length);
            }
            else
            {
                autoLoginItem.AltTitle = PlayerSettings.AutoLogin.ToString();
            }
            autoLoginItem.Activated += (menu, item) =>
            {
                string _AutoLogin = Game.GetUserInput();
                if (!string.IsNullOrEmpty(_AutoLogin))
                {
                    PlayerSettings.AutoLogin = _AutoLogin;
                    Util.SaveSettings(null);
                    if (PlayerSettings.HidePasswords)
                    {
                        autoLoginItem.AltTitle = new String('*', PlayerSettings.AutoLogin.Length);
                    }
                    else
                    {
                        autoLoginItem.AltTitle = PlayerSettings.AutoLogin.ToString();
                    }
                }
            };

            var autoRegisterItem = new NativeCheckboxItem("Auto Register", PlayerSettings.AutoRegister);
            autoRegisterItem.CheckboxChanged += (item, check) =>
            {
                PlayerSettings.AutoRegister = autoRegisterItem.Checked;
                Util.SaveSettings(null);
            };

            var netGraphItem = new NativeCheckboxItem("Show Network Info", PlayerSettings.ShowNetGraph);
            netGraphItem.CheckboxChanged += (item, check) =>
            {
                PlayerSettings.ShowNetGraph = netGraphItem.Checked;
                DebugLogger.Enabled = netGraphItem.Checked;

                Util.SaveSettings(null);
            };

            var strictAntiEscItem = new NativeCheckboxItem("Block Pause Menu (Strict)", _strictAntiEsc);
            strictAntiEscItem.CheckboxChanged += (item, check) =>
            {
                _strictAntiEsc = strictAntiEscItem.Checked;
            };

#if DEBUGSYNCPED
            var debugItem = new NativeCheckboxItem("Debug", false);
            debugItem.CheckboxChanged += (item, check) =>
            {
                debug = debugItem.Checked;
            };
#endif

            _settingsMenu.Add(nameItem);
            _settingsMenu.Add(npcItem);
            _settingsMenu.Add(disableTrafficItem);
            _settingsMenu.Add(disablePedsItem);
#if VOICE
            if (inputDeviceItem != null)
                _settingsMenu.Add(inputDeviceItem);
#endif
            _settingsMenu.Add(chatLogItem);
            _settingsMenu.Add(hidePasswordsItem);
            _settingsMenu.Add(autoConnectItem);
            _settingsMenu.Add(autoReconnectItem);
            _settingsMenu.Add(autoLoginItem);
            _settingsMenu.Add(autoRegisterItem);
            _settingsMenu.Add(masterItem);
#if DEBUGSYNCPED
            _settingsMenu.Add(debugItem);
#endif
            _settingsMenu.Add(netGraphItem);
            _settingsMenu.Add(strictAntiEscItem);

            _menuPool.Add(_mainMenu);
            _menuPool.Add(_serverBrowserMenu);
            _menuPool.Add(_settingsMenu);

            _menuPool.RefreshAll();
            #endregion

            _debug = new DebugWindow();
            _logger = new Logger();

            DebugLogger = new Debug();
            DebugLogger.Enabled = PlayerSettings.ShowNetGraph;

            Notification.Show("~g~GTA V Coop mod v" + ReadableScriptVersion() + " loaded successfully.~w~");
            if (PlayerSettings.AutoConnect && !String.IsNullOrWhiteSpace(PlayerSettings.LastIP) && PlayerSettings.LastPort != -1 && PlayerSettings.LastPort != 0)
            {
                ConnectToServer(PlayerSettings.LastIP.ToString(), PlayerSettings.LastPort);
            }

            _playerList = new PlayerList();
        }

        private void RebuildServerBrowser()
        {
            _serverBrowserMenu.Clear();

            if (_client == null)
            {
                var port = GetOpenUdpPort();
                if (port == 0)
                {
                    Notification.Show("No available UDP port was found.");
                    return;
                }
                _config.Port = port;
                _client = new NetClient(_config);
                _client.Start();

                DebugLogger.NetClient = _client;
            }

            _client.DiscoverLocalPeers(4499);

            if (string.IsNullOrEmpty(PlayerSettings.MasterServerAddress))
            {
                Notification.Show("No master server has been configured.");
                return;
            }

            string body = null;
            try
            {
                using (var wc = new WebClient())
                {
                    wc.Headers.Add("User-Agent", "Mozilla/5.0 (GTA Coop " + ReadableScriptVersion() + ")");
                    body = wc.DownloadString(PlayerSettings.MasterServerAddress);
                }
            }
            catch (Exception e)
            {
                Notification.Show("~r~Error: ~s~Failed to contact master server, please check your configured master server");
                _logger.WriteException("Failed to connect to master " + PlayerSettings.MasterServerAddress, e);

                // backup master server
                try
                {
                    using (var wc = new WebClient())
                    {
                        wc.Headers.Add("User-Agent", "Mozilla/5.0 (GTA Coop " + ReadableScriptVersion() + ")");
                        body = wc.DownloadString(PlayerSettings.BackupMasterServerAddress);

                        Notification.Show("Backup master server is online, using that one.");
                    }
                }
                catch (Exception ex)
                {
                    Notification.Show("~r~Error: ~s~Failed to contact backup master server.");
                    _logger.WriteException("Failed to connect to master " + PlayerSettings.BackupMasterServerAddress, ex);
                }
            }

            if (body == null)
                return;

            MasterServerList response;
            try
            {
                response = JsonConvert.DeserializeObject<MasterServerList>(body);
            }
            catch (JsonException e)
            {
                Notification.Show("~r~Error: ~s~Master server returned unusual response. Check error log for details.");
                _logger.WriteException("Failed to parse master server response", e);

                return;
            }

            Console.WriteLine("Servers returned by master server: " + response.List.Count);

            foreach (var server in response.List)
            {
                var split = server.Split(':');

                int port;
                if (!int.TryParse(split[split.Length - 1], out port))
                    continue;
                _client.DiscoverKnownPeer(split[0], port);
            }
        }

        private static int _lastDataSend;
        private static int _tickRate = 60;
        private static int _lastFullDataSend;

        public static void SendPlayerData(bool force = false)
        {
            if (!force && Game.GameTime - _lastDataSend < 1000 / _tickRate) return;
            _lastDataSend = Game.GameTime;

            var player = Game.Player.Character;
            if (player.IsInVehicle())
            {
                var veh = player.CurrentVehicle;

                var obj = new VehicleData();
                obj.Position = veh.Position.ToLVector();
                obj.Quaternion = veh.Quaternion.ToLQuaternion();
                obj.Velocity = veh.Velocity.ToLVector();
                obj.PedModelHash = player.Model.Hash;
                obj.VehicleModelHash = veh.Model.Hash;
                obj.PrimaryColor = (int)veh.Mods.PrimaryColor;
                obj.SecondaryColor = (int)veh.Mods.SecondaryColor;
                obj.PlayerHealth = player.Health;
                obj.VehicleHealth = veh.Health;
                obj.VehicleSeat = Util.GetPedSeat(player);
                if (Game.GameTime >= _lastFullDataSend + 3000)
                {
                    _lastFullDataSend = Game.GameTime;
                    obj.VehicleMods = Util.GetVehicleMods(veh);
                    obj.PedProps = Util.GetPlayerProps(player);
                }
                obj.WheelSpeed = veh.WheelSpeed;
                obj.Steering = veh.SteeringAngle;
                obj.Speed = veh.Speed;
                obj.Plate = veh.Mods.LicensePlate;
                obj.Livery = veh.Mods.Livery;

                obj.RadioStation = (int)Game.RadioStation;

                if (veh.Model.IsPlane)
                    obj.LandingGearState = veh.LandingGearState;

                if (Game.Player.IsPressingHorn)
                    obj.Flag |= (byte)VehicleDataFlags.PressingHorn;

                if (veh.IsSirenActive)
                    obj.Flag |= (byte)VehicleDataFlags.SirenActive;

                if (veh.AreHighBeamsOn)
                    obj.Flag |= (byte)VehicleDataFlags.HighBeamsOn;

                if (veh.AreLightsOn)
                    obj.Flag |= (byte)VehicleDataFlags.LightsOn;

                if (veh.IsEngineRunning)
                    obj.Flag |= (byte)VehicleDataFlags.EngineRunning;

                if (veh.IsInBurnout)
                    obj.Flag |= (byte)VehicleDataFlags.InBurnout;

                var bin = SerializeBinary(obj);

                var msg = _client.CreateMessage();
                msg.Write((int)PacketType.VehiclePositionData);
                msg.Write(bin.Length);
                msg.Write(bin);

                _client.SendMessage(msg, NetDeliveryMethod.UnreliableSequenced, _channel);

                _bytesSent += bin.Length;
                _messagesSent++;
            }
            else
            {
                bool aiming = Game.IsControlPressed(GTA.Control.Aim);
                bool shooting = player.IsShooting && player.Weapons.Current?.AmmoInClip != 0;

                if (shooting) RegisterCombatAction();

                GTA.Math.Vector3 aimCoord = new GTA.Math.Vector3();
                if (aiming || shooting)
                {
                    var crosshair = World.GetCrosshairCoordinates();
                    if (crosshair.DidHit)
                        aimCoord = crosshair.HitPosition;
                    else
                        aimCoord = ScreenRelToWorld(GameplayCamera.Position, GameplayCamera.Rotation, new Vector2(0, 0));
                }

                float moveBlend;
                uint extFlags = CollectExtendedFlags(player, out moveBlend);

                var obj = new PedData();
                obj.AimCoords = aimCoord.ToLVector();
                obj.Position = player.Position.ToLVector();
                obj.Quaternion = player.Quaternion.ToLQuaternion();
                obj.Velocity = player.Velocity.ToLVector();
                obj.PedModelHash = player.Model.Hash;
                obj.WeaponHash = (int)player.Weapons.Current.Hash;
                obj.PlayerHealth = player.Health;
                obj.Armor = player.Armor;
                obj.ExtendedFlag = extFlags;
                obj.MoveBlendRatio = moveBlend;

                if (Game.GameTime >= _lastFullDataSend + 3000)
                {
                    _lastFullDataSend = Game.GameTime;
                    obj.PedProps = Util.GetPlayerProps(player);
                }

                if (aiming)
                    obj.Flag |= (byte)PedDataFlags.IsAiming;
                if (shooting)
                    obj.Flag |= (byte)PedDataFlags.IsShooting;
                if (Function.Call<bool>(Hash.IS_PED_JUMPING, player.Handle))
                    obj.Flag |= (byte)PedDataFlags.IsJumping;
                if (Function.Call<bool>(Hash.IS_PED_FALLING, player.Handle))
                    obj.Flag |= (byte)PedDataFlags.IsFalling;
                if (Function.Call<int>(Hash.GET_PED_PARACHUTE_STATE, Game.Player.Character.Handle) == 2)
                    obj.Flag |= (byte)PedDataFlags.IsParachuteOpen;
                if (Function.Call<bool>(Hash.IS_PED_IN_PARACHUTE_FREE_FALL, player.Handle))
                    obj.Flag |= (byte)PedDataFlags.IsInParachuteFreeFall;

                var bin = SerializeBinary(obj);

                var msg = _client.CreateMessage();

                msg.Write((int)PacketType.PedPositionData);
                msg.Write(bin.Length);
                msg.Write(bin);

                _client.SendMessage(msg, NetDeliveryMethod.UnreliableSequenced, _channel);

                _bytesSent += bin.Length;
                _messagesSent++;
            }
        }

        public static void SendPedData(Ped ped)
        {
            if (ped.IsInVehicle())
            {
                var veh = ped.CurrentVehicle;

                var obj = new VehicleData();
                obj.Position = veh.Position.ToLVector();
                obj.Quaternion = veh.Quaternion.ToLQuaternion();
                obj.Velocity = veh.Velocity.ToLVector();
                obj.PedModelHash = ped.Model.Hash;
                obj.VehicleModelHash = veh.Model.Hash;
                obj.PrimaryColor = (int)veh.Mods.PrimaryColor;
                obj.SecondaryColor = (int)veh.Mods.SecondaryColor;
                obj.PlayerHealth = ped.Health;
                obj.VehicleHealth = veh.Health;
                obj.VehicleSeat = Util.GetPedSeat(ped);
                obj.Name = ped.Handle.ToString();
                obj.Speed = veh.Speed;
                obj.WheelSpeed = veh.WheelSpeed;
                obj.Steering = veh.SteeringAngle;
                obj.Plate = veh.Mods.LicensePlate;
                obj.Livery = veh.Mods.Livery;

                if (veh.Model.IsPlane)
                    obj.LandingGearState = veh.LandingGearState;

                if (veh.IsSirenActive)
                    obj.Flag |= (byte)VehicleDataFlags.SirenActive;

                if (veh.AreHighBeamsOn)
                    obj.Flag |= (byte)VehicleDataFlags.HighBeamsOn;

                if (veh.AreLightsOn)
                    obj.Flag |= (byte)VehicleDataFlags.LightsOn;

                if (veh.IsEngineRunning)
                    obj.Flag |= (byte)VehicleDataFlags.EngineRunning;

                if (veh.IsInBurnout)
                    obj.Flag |= (byte)VehicleDataFlags.InBurnout;

                var bin = SerializeBinary(obj);

                var msg = _client.CreateMessage();
                msg.Write((int)PacketType.NpcVehPositionData);
                msg.Write(bin.Length);
                msg.Write(bin);

                _client.SendMessage(msg, NetDeliveryMethod.Unreliable, _channel);

                _bytesSent += bin.Length;
                _messagesSent++;
            }
            else
            {
                bool shooting = ped.IsShooting && ped.Weapons.Current?.AmmoInClip != 0;

                GTA.Math.Vector3 aimCoord = new GTA.Math.Vector3();
                if (shooting)
                    aimCoord = Util.GetLastWeaponImpact(ped);

                float npcMoveBlend;
                uint npcExtFlags = CollectExtendedFlags(ped, out npcMoveBlend);

                var obj = new PedData();
                obj.AimCoords = aimCoord.ToLVector();
                obj.Position = ped.Position.ToLVector();
                obj.Quaternion = ped.Quaternion.ToLQuaternion();
                obj.Velocity = ped.Velocity.ToLVector();
                obj.PedModelHash = ped.Model.Hash;
                obj.WeaponHash = (int)ped.Weapons.Current.Hash;
                obj.PlayerHealth = ped.Health;
                obj.Armor = ped.Armor;
                obj.ExtendedFlag = npcExtFlags;
                obj.MoveBlendRatio = npcMoveBlend;
                obj.Name = ped.Handle.ToString();

                if (shooting)
                    obj.Flag |= (byte)PedDataFlags.IsShooting;
                if (Function.Call<bool>(Hash.IS_PED_JUMPING, ped.Handle))
                    obj.Flag |= (byte)PedDataFlags.IsJumping;
                if (Function.Call<bool>(Hash.IS_PED_FALLING, ped.Handle))
                    obj.Flag |= (byte)PedDataFlags.IsFalling;
                if (Function.Call<int>(Hash.GET_PED_PARACHUTE_STATE, ped.Handle) == 2)
                    obj.Flag |= (byte)PedDataFlags.IsParachuteOpen;
                if (Function.Call<bool>(Hash.IS_PED_IN_PARACHUTE_FREE_FALL, ped.Handle))
                    obj.Flag |= (byte)PedDataFlags.IsInParachuteFreeFall;

                var bin = SerializeBinary(obj);

                var msg = _client.CreateMessage();

                msg.Write((int)PacketType.NpcPedPositionData);
                msg.Write(bin.Length);
                msg.Write(bin);

                _client.SendMessage(msg, NetDeliveryMethod.Unreliable, _channel);

                _bytesSent += bin.Length;
                _messagesSent++;
            }
        }

#if VOICE
        void SendVoiceData(object sender, WaveInEventArgs e)
        {
            if (!IsOnServer())
                return;

            if (_isTalking)
            {
                var msg = _client.CreateMessage();

                msg.Write((int)PacketType.VoiceChatData);

                msg.Write(e.Buffer.Length);
                msg.Write(e.Buffer);

                _client.SendMessage(msg, NetDeliveryMethod.Unreliable, _channel);
            }
        }
#endif

        public void OnTick(object sender, EventArgs e)
        {
            try
            {
                Ped player = Game.Player.Character;
                _menuPool.Process();
                _chat.Tick();
                _playerList.Tick(!_menuPool.AreAnyVisible);

                if (_isGoingToCar && Game.IsControlJustPressed(Control.PhoneCancel))
                {
                    Game.Player.Character.Task.ClearAll();
                    _isGoingToCar = false;
                }

                if (IsOnServer())
                {
                    if (!_mainMenu.Items[1].Title.Equals("Disconnect"))
                    {
                        _mainMenu.Items[1].Title = "Disconnect";
                    }
                    if (_settingsMenu.Items[0].Enabled)
                    {
                        _settingsMenu.Items[0].Enabled = false;
#if VOICE
                        _settingsMenu.Items[4].Enabled = false;
#endif
                    }
                }
                else
                {
                    if (_mainMenu.Items[1].Title.Equals("Disconnect"))
                    {
                        _mainMenu.Items[1].Title = "Connect";
                    }
                    if (!_settingsMenu.Items[0].Enabled)
                    {
                        _settingsMenu.Items[0].Enabled = true;
#if VOICE
                        _settingsMenu.Items[4].Enabled = true;
#endif
                    }
                }

                if (debug)
                {
                    Debug();
                }
                ProcessMessages();
                DebugLogger.Tick();

                if (_client == null || _client.ConnectionStatus == NetConnectionStatus.Disconnected ||
                    _client.ConnectionStatus == NetConnectionStatus.None) return;

                // Anti-ESC: block pause menu while moving, airborne, ragdolled, or in combat
                bool inAction = _strictAntiEsc ||
                                (Game.GameTime - _lastCombatTime < 5000) ||
                                Function.Call<bool>(N_IS_PED_RAGDOLL, player.Handle) ||
                                Function.Call<bool>(N_IS_ENTITY_IN_AIR, player.Handle) ||
                                Function.Call<bool>(Hash.IS_PED_FALLING, player.Handle) ||
                                (player.IsInVehicle()
                                    ? (player.CurrentVehicle != null && player.CurrentVehicle.Speed > 1.0f)
                                    : player.Velocity.Length() > 0.45f);

                if (inAction)
                {
                    Function.Call(N_DISABLE_CONTROL_ACTION, 0, 200, true); // INPUT_FRONTEND_PAUSE (ESC)
                    Function.Call(N_DISABLE_CONTROL_ACTION, 0, 199, true); // INPUT_FRONTEND_PAUSE_ALTERNATE (P)

                    if (Function.Call<bool>(N_IS_PAUSE_MENU_ACTIVE))
                    {
                        Function.Call(N_SET_FRONTEND_ACTIVE, false);
                        if (Game.GameTime - _lastPauseWarnTime > 2000)
                        {
                            _lastPauseWarnTime = Game.GameTime;
                            Notification.Show("~y~Stop moving / exit combat to open Pause Menu.");
                        }
                    }
                }

                if (_wasTyping)
                    Game.DisableControlThisFrame(Control.FrontendPauseAlternate);

                int time = 1000;
                if ((time = Function.Call<int>(Hash.GET_TIME_SINCE_LAST_DEATH)) < 50 && !_lastDead)
                {
                    _lastDead = true;
                    var msg = _client.CreateMessage();
                    msg.Write((int)PacketType.PlayerKilled);
                    _client.SendMessage(msg, NetDeliveryMethod.ReliableOrdered, 0);
                }

                if (time > 50 && _lastDead)
                    _lastDead = false;

                if (PlayerSettings.DisableTraffic)
                {
                    Function.Call(Hash.SET_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME, 0f);
                    Function.Call(Hash.SET_RANDOM_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME, 0f);
                    Function.Call(Hash.SET_PARKED_VEHICLE_DENSITY_MULTIPLIER_THIS_FRAME, 0f);
                }

                if (PlayerSettings.DisablePeds)
                {
                    Function.Call(Hash.SET_PED_DENSITY_MULTIPLIER_THIS_FRAME, 0f);
                    Function.Call(Hash.SET_SCENARIO_PED_DENSITY_MULTIPLIER_THIS_FRAME, 0f, 0f);
                }

                if (PlayerSettings.SyncWorld || PlayerSettings.DisableTraffic || PlayerSettings.DisablePeds)
                {
                    Function.Call((Hash)0x2F9A292AD0A3BD89);
                    Function.Call((Hash)0x5F3B7749C112D552);
                }
                Function.Call(Hash.SET_TIME_SCALE, 1f);

                lock (_threadJumping)
                {
                    if (_threadJumping.Any())
                    {
                        Action action = _threadJumping.Dequeue();
                        if (action != null) action.Invoke();
                    }
                }

#if VOICE
                // push to talk
                if (Game.IsControlPressed(Control.PushToTalk))
                    _isTalking = true;
                else
                    _isTalking = false;
#endif

                Dictionary<string, NativeData> tickNatives = null;
                lock (_tickNatives) tickNatives = new Dictionary<string, NativeData>(_tickNatives);

                for (int i = 0; i < tickNatives.Count; i++) DecodeNativeCall(tickNatives.ElementAt(i).Value);
            }
            catch (Exception ex)
            {
                Notification.Show("<ERROR> Could not handle this tick: " + ex.ToString());
                _logger.WriteException("Could not handle tick", ex);
            }
        }

        private void OnShutdown(object sender, EventArgs e)
        {
            if (IsOnServer())
                _client.Disconnect("Connection closed by peer.");

#if VOICE
            if (_waveOutput != null)
            {
                _waveOutput.Stop();
                _waveOutput.Dispose();
            }

            if (_waveInput != null)
            {
                _waveInput.StopRecording();
                _waveInput.Dispose();
            }

            if (_waveWriter != null)
            {
                _waveWriter.Dispose();
            }
#endif
        }

        public static bool IsOnServer()
        {
            return _client != null && _client.ConnectionStatus == NetConnectionStatus.Connected;
        }

        public void OnKeyDown(object sender, KeyEventArgs e)
        {
            _chat.OnKeyDown(e.KeyCode);
            if (e.KeyCode == PlayerSettings.ActivationKey && !_chat.IsFocused)
            {
                if (_menuPool.AreAnyVisible)
                {
                    _menuPool.HideAll();
                }
                else
                {
                    _mainMenu.Visible = true;
                }
            }

            if (e.KeyCode == Keys.G && !Game.Player.Character.IsInVehicle() && IsOnServer() && !_chat.IsFocused)
            {
                var vehs = World.GetAllVehicles().OrderBy(v => (v.Position - Game.Player.Character.Position).Length()).Take(1).ToList();
                if (vehs.Any() && Game.Player.Character.IsInRange(vehs[0].Position, 5f))
                {
                    Game.Player.Character.Task.EnterVehicle(vehs[0], (VehicleSeat)Util.GetFreePassengerSeat(vehs[0]));
                    _isGoingToCar = true;
                }
            }

            if (Game.IsControlPressed(Control.MpTextChatAll) && IsOnServer())
            {
                _chat.IsFocused = true;
                _wasTyping = true;
            }

            if (Game.IsControlJustPressed(Control.MultiplayerInfo) && IsOnServer() && !_chat.IsFocused)
            {
                var time = Function.Call<long>(Hash.GET_GAME_TIMER);

                if ((time - _playerList.Pressed) < 5000)
                {
                    // still being drawn
                    _playerList.Pressed = time - 6000;
                }
                else
                {
                    _playerList.Pressed = time;
                }
            }
        }

        public void ConnectToServer(string ip, int port = 4499)
        {
            SynchronizationContext.SetSynchronizationContext(new SynchronizationContext());

            _chat.Init();

            if (_client == null)
            {
                var cport = GetOpenUdpPort();
                if (cport == 0)
                {
                    Notification.Show("No available UDP port was found.");
                    return;
                }
                _config.Port = cport;
                _client = new NetClient(_config);
                _client.Start();

                DebugLogger.NetClient = _client;
            }

            lock (Opponents) Opponents = new Dictionary<long, SyncPed>();
            lock (Npcs) Npcs = new Dictionary<string, SyncPed>();
            lock (_tickNatives) _tickNatives = new Dictionary<string, NativeData>();

            var msg = _client.CreateMessage();

            var obj = new ConnectionRequest();
            obj.Name = string.IsNullOrWhiteSpace(Game.Player.Name) ? "Player" : Game.Player.Name;
            obj.DisplayName = string.IsNullOrWhiteSpace(PlayerSettings.Username) ? obj.Name : PlayerSettings.Username.Trim();
            if (!string.IsNullOrEmpty(_password)) obj.Password = _password;
            obj.ScriptVersion = (byte)LocalScriptVersion;
            obj.GameVersion = (int)Game.Version;

            var bin = SerializeBinary(obj);

            msg.Write((int)PacketType.ConnectionRequest);
            msg.Write(bin.Length);
            msg.Write(bin);

            _client.Connect(ip, port == 0 ? Port : port, msg);

            var pos = Game.Player.Character.Position;
            if (PlayerSettings.DisableTraffic)
                Function.Call(Hash.CLEAR_AREA_OF_VEHICLES, pos.X, pos.Y, pos.Z, 1000f, 0);
            if (PlayerSettings.DisablePeds)
                Function.Call(Hash.CLEAR_AREA_OF_PEDS, pos.X, pos.Y, pos.Z, 1000f, 0);

            Function.Call(Hash.SET_GARBAGE_TRUCKS, 0);
            Function.Call(Hash.SET_RANDOM_BOATS, 0);
            Function.Call(Hash.SET_RANDOM_TRAINS, 0);
            _lastIP = ip; _lastPort = port;
        }

        public void ProcessMessages()
        {
            NetIncomingMessage msg;
            while (_client != null && (msg = _client.ReadMessage()) != null)
            {
                _messagesReceived++;
                _bytesReceived += msg.LengthBytes;

                if (msg.MessageType == NetIncomingMessageType.Data)
                {
                    var type = (PacketType)msg.ReadInt32();
                    switch (type)
                    {
#if VOICE
                        case PacketType.VoiceChatData:
                            {
                                var user = msg.ReadInt32();

                                var len = msg.ReadInt32();
                                var data = msg.ReadBytes(len);

                                _playBuffer.AddSamples(data, 0, data.Length);
                            }
                            break;
#endif
                        case PacketType.VehiclePositionData:
                            {
                                var len = msg.ReadInt32();
                                var data = DeserializeBinary<VehicleData>(msg.ReadBytes(len)) as VehicleData;

                                if (data == null) break;

                                lock (Opponents)
                                {
                                    if (!Opponents.ContainsKey(data.Id))
                                    {
                                        var repr = new SyncPed(data.PedModelHash, data.Position.ToVector(),
                                            data.Quaternion.ToQuaternion(), _blips);
                                        repr.RemoteId = data.Id;
                                        repr.IsNpc = false;
                                        Opponents.Add(data.Id, repr);

                                        Opponents[data.Id].Name = data.Name;
                                        Opponents[data.Id].Latency = data.Latency;

                                        _playerList.Update(Opponents);
                                    }

                                    Opponents[data.Id].RemoteId = data.Id;
                                    Opponents[data.Id].IsNpc = false;
                                    Opponents[data.Id].Name = data.Name;
                                    Opponents[data.Id].LastUpdateReceived = Game.GameTime;
                                    Opponents[data.Id].VehiclePosition = data.Position.ToVector();
                                    Opponents[data.Id].VehicleVelocity = data.Velocity.ToVector();
                                    Opponents[data.Id].ModelHash = data.PedModelHash;
                                    Opponents[data.Id].VehicleHash = data.VehicleModelHash;
                                    Opponents[data.Id].VehicleRotation = data.Quaternion.ToQuaternion();
                                    Opponents[data.Id].PedHealth = data.PlayerHealth;
                                    Opponents[data.Id].VehicleHealth = data.VehicleHealth;
                                    Opponents[data.Id].VehiclePrimaryColor = data.PrimaryColor;
                                    Opponents[data.Id].VehicleSecondaryColor = data.SecondaryColor;
                                    Opponents[data.Id].VehicleSeat = data.VehicleSeat;
                                    Opponents[data.Id].IsInVehicle = true;
                                    Opponents[data.Id].Latency = data.Latency;
                                    Opponents[data.Id].VehicleMods = data.VehicleMods;

                                    Opponents[data.Id].IsHornPressed = (data.Flag & (byte)VehicleDataFlags.PressingHorn) > 0;
                                    Opponents[data.Id].Siren = (data.Flag & (byte)VehicleDataFlags.SirenActive) > 0;
                                    Opponents[data.Id].IsInBurnout = (data.Flag & (short)VehicleDataFlags.InBurnout) > 0;
                                    Opponents[data.Id].HighBeamsOn = (data.Flag & (short)VehicleDataFlags.HighBeamsOn) > 0;
                                    Opponents[data.Id].LightsOn = (data.Flag & (short)VehicleDataFlags.LightsOn) > 0;
                                    Opponents[data.Id].IsEngineRunning = (data.Flag & (short)VehicleDataFlags.EngineRunning) > 0;

                                    Opponents[data.Id].Speed = data.Speed;
                                    Opponents[data.Id].WheelSpeed = data.WheelSpeed;
                                    Opponents[data.Id].Steering = data.Steering;
                                    Opponents[data.Id].RadioStation = data.RadioStation;
                                    Opponents[data.Id].Plate = data.Plate;
                                    Opponents[data.Id].LandingGear = data.LandingGearState;
                                    Opponents[data.Id].Livery = data.Livery;
                                    Opponents[data.Id].PedProps = data.PedProps;
                                }
                            }
                            break;
                        case PacketType.PedPositionData:
                            {
                                var len = msg.ReadInt32();
                                var data = DeserializeBinary<PedData>(msg.ReadBytes(len)) as PedData;
                                if (data == null) break;

                                lock (Opponents)
                                {
                                    if (!Opponents.ContainsKey(data.Id))
                                    {
                                        var repr = new SyncPed(data.PedModelHash, data.Position.ToVector(),
                                            data.Quaternion.ToQuaternion(), _blips);
                                        repr.RemoteId = data.Id;
                                        repr.IsNpc = false;
                                        Opponents.Add(data.Id, repr);

                                        Opponents[data.Id].Name = data.Name;
                                        Opponents[data.Id].Latency = data.Latency;

                                        _playerList.Update(Opponents);
                                    }

                                    Opponents[data.Id].RemoteId = data.Id;
                                    Opponents[data.Id].IsNpc = false;
                                    Opponents[data.Id].Name = data.Name;
                                    Opponents[data.Id].LastUpdateReceived = Game.GameTime;
                                    Opponents[data.Id].Position = data.Position.ToVector();
                                    Opponents[data.Id].Velocity = data.Velocity != null ? data.Velocity.ToVector() : Vector3.Zero;
                                    Opponents[data.Id].ModelHash = data.PedModelHash;
                                    Opponents[data.Id].Rotation = data.Quaternion.ToQuaternion();
                                    Opponents[data.Id].PedHealth = data.PlayerHealth;
                                    Opponents[data.Id].PedArmor = data.Armor;
                                    Opponents[data.Id].IsInVehicle = false;
                                    Opponents[data.Id].AimCoords = data.AimCoords.ToVector();
                                    Opponents[data.Id].CurrentWeapon = data.WeaponHash;
                                    Opponents[data.Id].IsAiming = (data.Flag & (byte)PedDataFlags.IsAiming) > 0;
                                    Opponents[data.Id].IsJumping = (data.Flag & (byte)PedDataFlags.IsJumping) > 0;
                                    Opponents[data.Id].IsFalling = (data.Flag & (byte)PedDataFlags.IsFalling) > 0;
                                    Opponents[data.Id].IsShooting = (data.Flag & (byte)PedDataFlags.IsShooting) > 0;
                                    Opponents[data.Id].Latency = data.Latency;
                                    Opponents[data.Id].IsParachuteOpen = (data.Flag & (byte)PedDataFlags.IsParachuteOpen) > 0;
                                    Opponents[data.Id].IsInParachuteFreeFall = (data.Flag & (byte)PedDataFlags.IsInParachuteFreeFall) > 0;
                                    Opponents[data.Id].ExtendedFlags = data.ExtendedFlag;
                                    Opponents[data.Id].MoveBlendRatio = data.MoveBlendRatio;
                                    Opponents[data.Id].PedProps = data.PedProps;
                                }
                            }
                            break;
                        case PacketType.NpcVehPositionData:
                            {
                                var len = msg.ReadInt32();
                                var data = DeserializeBinary<VehicleData>(msg.ReadBytes(len)) as VehicleData;
                                if (data == null) break;

                                lock (Npcs)
                                {
                                    if (!Npcs.ContainsKey(data.Name))
                                    {
                                        var repr = new SyncPed(data.PedModelHash, data.Position.ToVector(),
                                            data.Quaternion.ToQuaternion(), false);
                                        repr.IsNpc = true;
                                        Npcs.Add(data.Name, repr);
                                        Npcs[data.Name].Name = "";
                                        Npcs[data.Name].Host = data.Id;
                                    }

                                    Npcs[data.Name].IsNpc = true;
                                    Npcs[data.Name].LastUpdateReceived = Game.GameTime;
                                    Npcs[data.Name].VehiclePosition = data.Position.ToVector();
                                    Npcs[data.Name].VehicleVelocity = data.Velocity.ToVector();
                                    Npcs[data.Name].ModelHash = data.PedModelHash;
                                    Npcs[data.Name].VehicleHash = data.VehicleModelHash;
                                    Npcs[data.Name].VehicleRotation = data.Quaternion.ToQuaternion();
                                    Npcs[data.Name].PedHealth = data.PlayerHealth;
                                    Npcs[data.Name].VehicleHealth = data.VehicleHealth;
                                    Npcs[data.Name].VehiclePrimaryColor = data.PrimaryColor;
                                    Npcs[data.Name].VehicleSecondaryColor = data.SecondaryColor;
                                    Npcs[data.Name].VehicleSeat = data.VehicleSeat;
                                    Npcs[data.Name].IsInVehicle = true;

                                    Npcs[data.Name].IsHornPressed = (data.Flag & (byte)VehicleDataFlags.PressingHorn) > 0;
                                    Npcs[data.Name].Siren = (data.Flag & (byte)VehicleDataFlags.SirenActive) > 0;
                                    Npcs[data.Name].IsInBurnout = (data.Flag & (short)VehicleDataFlags.InBurnout) > 0;
                                    Npcs[data.Name].HighBeamsOn = (data.Flag & (short)VehicleDataFlags.HighBeamsOn) > 0;
                                    Npcs[data.Name].LightsOn = (data.Flag & (short)VehicleDataFlags.LightsOn) > 0;
                                    Npcs[data.Name].IsEngineRunning = (data.Flag & (short)VehicleDataFlags.EngineRunning) > 0;

                                    Npcs[data.Name].Speed = data.Speed;
                                    Npcs[data.Name].WheelSpeed = data.WheelSpeed;
                                    Npcs[data.Name].Steering = data.Steering;
                                    Npcs[data.Name].RadioStation = data.RadioStation;
                                    Npcs[data.Name].Plate = data.Plate;
                                    Npcs[data.Name].LandingGear = data.LandingGearState;
                                    Npcs[data.Name].Livery = data.Livery;
                                    Npcs[data.Name].PedProps = data.PedProps;
                                }
                            }
                            break;
                        case PacketType.NpcPedPositionData:
                            {
                                var len = msg.ReadInt32();
                                var data = DeserializeBinary<PedData>(msg.ReadBytes(len)) as PedData;
                                if (data == null) break;

                                lock (Npcs)
                                {
                                    if (!Npcs.ContainsKey(data.Name))
                                    {
                                        var repr = new SyncPed(data.PedModelHash, data.Position.ToVector(),
                                            data.Quaternion.ToQuaternion(), false);
                                        repr.IsNpc = true;
                                        Npcs.Add(data.Name, repr);
                                        Npcs[data.Name].Name = "";
                                        Npcs[data.Name].Host = data.Id;
                                    }

                                    Npcs[data.Name].IsNpc = true;
                                    Npcs[data.Name].LastUpdateReceived = Game.GameTime;
                                    Npcs[data.Name].Position = data.Position.ToVector();
                                    Npcs[data.Name].Velocity = data.Velocity != null ? data.Velocity.ToVector() : Vector3.Zero;
                                    Npcs[data.Name].ModelHash = data.PedModelHash;
                                    Npcs[data.Name].Rotation = data.Quaternion.ToQuaternion();
                                    Npcs[data.Name].PedHealth = data.PlayerHealth;
                                    Npcs[data.Name].PedArmor = data.Armor;
                                    Npcs[data.Name].IsInVehicle = false;
                                    Npcs[data.Name].AimCoords = data.AimCoords.ToVector();
                                    Npcs[data.Name].CurrentWeapon = data.WeaponHash;
                                    Npcs[data.Name].IsAiming = (data.Flag & (byte)PedDataFlags.IsAiming) > 0;
                                    Npcs[data.Name].IsJumping = (data.Flag & (byte)PedDataFlags.IsJumping) > 0;
                                    Npcs[data.Name].IsFalling = (data.Flag & (byte)PedDataFlags.IsFalling) > 0;
                                    Npcs[data.Name].IsShooting = (data.Flag & (byte)PedDataFlags.IsShooting) > 0;
                                    Npcs[data.Name].IsParachuteOpen = (data.Flag & (byte)PedDataFlags.IsParachuteOpen) > 0;
                                    Npcs[data.Name].IsInParachuteFreeFall = (data.Flag & (byte)PedDataFlags.IsInParachuteFreeFall) > 0;
                                    Npcs[data.Name].ExtendedFlags = data.ExtendedFlag;
                                    Npcs[data.Name].MoveBlendRatio = data.MoveBlendRatio;
                                }
                            }
                            break;
                        case PacketType.PlayerHit:
                            {
                                var len = msg.ReadInt32();
                                var hit = DeserializeBinary<PlayerHitData>(msg.ReadBytes(len)) as PlayerHitData;
                                if (hit == null) break;

                                Ped me = Game.Player.Character;
                                if (me == null || !me.Exists() || me.IsDead) break;

                                RegisterCombatAction();

                                // Apply damage (armor absorbs weapon/melee hits first)
                                int remainingDmg = hit.Damage;
                                if (hit.HitType != 1 && me.Armor > 0)
                                {
                                    int absorbed = Math.Min(me.Armor, remainingDmg);
                                    me.Armor -= absorbed;
                                    remainingDmg -= absorbed;
                                }

                                if (remainingDmg > 0)
                                {
                                    me.Health = Math.Max(0, me.Health - remainingDmg);
                                }

                                // Apply ragdoll and knockback impulse when on foot
                                if (!me.IsInVehicle() && hit.RagdollDuration > 0 && !me.IsDead)
                                {
                                    me.CanRagdoll = true;
                                    Function.Call(N_SET_PED_TO_RAGDOLL, me.Handle, hit.RagdollDuration, hit.RagdollDuration, 0, false, false, false);

                                    if (hit.Impulse != null)
                                    {
                                        me.Velocity = hit.Impulse.ToVector();
                                    }
                                }

                                // Immediately push updated ragdoll/health state back to all clients
                                SendPlayerData(true);
                            }
                            break;
                        case PacketType.ChatData:
                            {
                                var len = msg.ReadInt32();
                                var data = DeserializeBinary<ChatData>(msg.ReadBytes(len)) as ChatData;
                                if (data != null && !string.IsNullOrEmpty(data.Message))
                                {
                                    var sender = string.IsNullOrEmpty(data.Sender) ? "SERVER" : data.Sender;
                                    if (data.Message.ToString().Equals("Welcome back, use /login (password) to login to your account"))
                                    {
                                        if (!String.IsNullOrWhiteSpace(PlayerSettings.AutoLogin))
                                        {
                                            var obj = new ChatData()
                                            {
                                                Message = "/login " + PlayerSettings.AutoLogin,
                                            };
                                            var Data = SerializeBinary(obj);

                                            var Msg = _client.CreateMessage();
                                            Msg.Write((int)PacketType.ChatData);
                                            Msg.Write(Data.Length);
                                            Msg.Write(Data);
                                            _client.SendMessage(Msg, NetDeliveryMethod.ReliableOrdered, 0);
                                            return;
                                        }
                                    }
                                    if (data.Message.ToString().Equals("You can register an account using /register (password)"))
                                    {
                                        if (!String.IsNullOrWhiteSpace(PlayerSettings.AutoLogin) && PlayerSettings.AutoRegister)
                                        {
                                            var obj = new ChatData()
                                            {
                                                Message = "/register " + PlayerSettings.AutoLogin,
                                            };
                                            var Data = SerializeBinary(obj);

                                            var Msg = _client.CreateMessage();
                                            Msg.Write((int)PacketType.ChatData);
                                            Msg.Write(Data.Length);
                                            Msg.Write(Data);
                                            _client.SendMessage(Msg, NetDeliveryMethod.ReliableOrdered, 0);
                                            return;
                                        }
                                    }
                                    _chat.AddMessage(sender, data.Message);
                                }
                            }
                            break;
                        case PacketType.PlayerDisconnect:
                            {
                                var len = msg.ReadInt32();
                                var data = DeserializeBinary<PlayerDisconnect>(msg.ReadBytes(len)) as PlayerDisconnect;
                                lock (Opponents)
                                {
                                    if (data != null && Opponents.ContainsKey(data.Id))
                                    {
                                        Opponents[data.Id].Clear();
                                        Opponents.Remove(data.Id);

                                        lock (Npcs)
                                        {
                                            foreach (var pair in new Dictionary<string, SyncPed>(Npcs).Where(p => p.Value.Host == data.Id))
                                            {
                                                pair.Value.Clear();
                                                Npcs.Remove(pair.Key);
                                            }
                                        }

                                        _playerList.Update(Opponents);
                                    }
                                }
                            }
                            break;
                        case PacketType.WorldSharingStop:
                            {
                                var len = msg.ReadInt32();
                                var data = DeserializeBinary<PlayerDisconnect>(msg.ReadBytes(len)) as PlayerDisconnect;
                                if (data == null) break;
                                lock (Npcs)
                                {
                                    foreach (var pair in new Dictionary<string, SyncPed>(Npcs).Where(p => p.Value.Host == data.Id).ToList())
                                    {
                                        pair.Value.Clear();
                                        Npcs.Remove(pair.Key);
                                    }
                                }
                            }
                            break;
                        case PacketType.NativeCall:
                            {
                                var len = msg.ReadInt32();
                                var data = (NativeData)DeserializeBinary<NativeData>(msg.ReadBytes(len));
                                if (data == null) break;
                                DecodeNativeCall(data);
                            }
                            break;
                        case PacketType.NativeTick:
                            {
                                var len = msg.ReadInt32();
                                var data = (NativeTickCall)DeserializeBinary<NativeTickCall>(msg.ReadBytes(len));
                                if (data == null) break;
                                lock (_tickNatives)
                                {
                                    if (!_tickNatives.ContainsKey(data.Identifier)) _tickNatives.Add(data.Identifier, data.Native);

                                    _tickNatives[data.Identifier] = data.Native;
                                }
                            }
                            break;
                        case PacketType.NativeTickRecall:
                            {
                                var len = msg.ReadInt32();
                                var data = (NativeTickCall)DeserializeBinary<NativeTickCall>(msg.ReadBytes(len));
                                if (data == null) break;
                                lock (_tickNatives) if (_tickNatives.ContainsKey(data.Identifier)) _tickNatives.Remove(data.Identifier);
                            }
                            break;
                        case PacketType.NativeOnDisconnect:
                            {
                                var len = msg.ReadInt32();
                                var data = (NativeData)DeserializeBinary<NativeData>(msg.ReadBytes(len));
                                if (data == null) break;
                                lock (_dcNatives)
                                {
                                    if (!_dcNatives.ContainsKey(data.Id)) _dcNatives.Add(data.Id, data);
                                    _dcNatives[data.Id] = data;
                                }
                            }
                            break;
                        case PacketType.NativeOnDisconnectRecall:
                            {
                                var len = msg.ReadInt32();
                                var data = (NativeData)DeserializeBinary<NativeData>(msg.ReadBytes(len));
                                if (data == null) break;
                                lock (_dcNatives) if (_dcNatives.ContainsKey(data.Id)) _dcNatives.Remove(data.Id);
                            }
                            break;
                        case PacketType.WorldCleanUpRequest:
                            WorldCleanUp();
                            break;
                        case PacketType.PluginMessage:
                            {
                                var name = msg.ReadString();

                                // read the message data
                                var len = msg.ReadInt32();
                                var data = msg.ReadBytes(len);

                                OnPluginMessage(name, data);
                            }
                            break;
                    }
                }
                else if (msg.MessageType == NetIncomingMessageType.ConnectionLatencyUpdated)
                {
                    Latency = msg.ReadFloat();
                }
                else if (msg.MessageType == NetIncomingMessageType.StatusChanged)
                {
                    var newStatus = (NetConnectionStatus)msg.ReadByte();
                    switch (newStatus)
                    {
                        case NetConnectionStatus.InitiatedConnect:
                            Notification.Show("Connecting...");
                            UpdateStatusText("Connecting to server");

                            break;
                        case NetConnectionStatus.Connected:
                            Notification.Show("Connection successful!");
                            UpdateStatusText(null);

                            Util.DisplayHelpText("Press ~INPUT_MULTIPLAYER_INFO~ to view a list of online players");
#if VOICE
                            if (WaveIn.DeviceCount > 0) _waveInput.StartRecording();
#endif

                            // close F9 menu when connected
                            if (_menuPool.AreAnyVisible)
                            {
                                _menuPool.HideAll();
                            }

                            _channel = msg.SenderConnection.RemoteHailMessage.ReadInt32();

                            break;
                        case NetConnectionStatus.Disconnected:
                            var reason = msg.ReadString();
                            Notification.Show("You have been disconnected" + (string.IsNullOrEmpty(reason) ? " from the server." : ": " + reason));
                            UpdateStatusText(null);

#if VOICE
                            if (WaveIn.DeviceCount > 0) _waveInput.StopRecording();
#endif

                            lock (Opponents)
                            {
                                if (Opponents != null)
                                {
                                    Opponents.ToList().ForEach(pair => pair.Value.Clear());
                                    Opponents.Clear();
                                }
                            }

                            lock (Npcs)
                            {
                                if (Npcs != null)
                                {
                                    Npcs.ToList().ForEach(pair => pair.Value.Clear());
                                    Npcs.Clear();
                                }
                            }

                            lock (_dcNatives)
                                if (_dcNatives != null && _dcNatives.Any())
                                {
                                    _dcNatives.ToList().ForEach(pair => DecodeNativeCall(pair.Value));
                                    _dcNatives.Clear();
                                }

                            lock (_tickNatives) if (_tickNatives != null) _tickNatives.Clear();

                            WorldCleanUp();

                            if (PlayerSettings.AutoConnect && (reason.Equals("Connection timed out") || reason.StartsWith("Could not connect to remote host:")))
                            {
                                ConnectToServer(_lastIP, _lastPort);
                            }

                            _blips = true;

                            // clear chat
                            _chat.Reset();

                            break;
                    }
                }
                else if (msg.MessageType == NetIncomingMessageType.DiscoveryResponse)
                {
                    var type = msg.ReadInt32();
                    var len = msg.ReadInt32();
                    var bin = msg.ReadBytes(len);
                    var data = DeserializeBinary<DiscoveryResponse>(bin) as DiscoveryResponse;

                    if (data == null) return;

                    var database = Path.Combine(AppDomain.CurrentDomain.BaseDirectory, "GeoLite2.mmdb");
                    string description = msg.SenderEndPoint.Address.ToString() + ":" + data.Port;

                    try
                    {
                        using (var reader = new DatabaseReader(database))
                        {
                            var country = reader.Country(msg.SenderEndPoint.Address.ToString());
                            description = $"[{country.Continent.Code}/{country.Country.IsoCode}] " + description;
                        }
                    }
                    catch (AddressNotFoundException)
                    {
                    }
                    catch (Exception e)
                    {
                        Notification.Show("GeoIP2 failed, check error log for details.");
                        _logger.WriteException("Failed GeoIP2", e);
                    }

                    var item = new NativeItem(data.ServerName);

                    TextInfo textinfo = new CultureInfo("en-US", false).TextInfo;
                    string title = textinfo.ToTitleCase(data.Gamemode.ToString());

                    var gamemode = data.Gamemode == null ? "Unknown" : title;

                    item.AltTitle = gamemode + " | " + data.PlayerCount + "/" + data.MaxPlayers;
                    item.Description = description;

                    if (data.PasswordProtected)
                        item.LeftBadge = new LemonUI.Elements.ScaledTexture("commonmenu", "shop_lock");

                    var gMsg = msg;
                    item.Activated += (sender, selectedItem) =>
                    {
                        if (IsOnServer())
                        {
                            _client.Disconnect("Switching servers.");

                            if (Opponents != null)
                            {
                                Opponents.ToList().ForEach(pair => pair.Value.Clear());
                                Opponents.Clear();
                            }

                            if (Npcs != null)
                            {
                                Npcs.ToList().ForEach(pair => pair.Value.Clear());
                                Npcs.Clear();
                            }

                            while (IsOnServer()) Script.Yield();
                        }

                        if (data.PasswordProtected)
                        {
                            _password = Game.GetUserInput();
                            _passItem.AltTitle = _password;
                        }
                        ConnectToServer(gMsg.SenderEndPoint.Address.ToString(), data.Port);
                        _serverBrowserMenu.Visible = false;
                    };

                    _serverBrowserMenu.Add(item);
                }
            }
        }

        public void WorldCleanUp()
        {
            lock (_entityCleanup)
            {
                _entityCleanup.ForEach(ent => Entity.FromHandle(ent).Delete());
                _entityCleanup.Clear();
            }
            lock (_blipCleanup)
            {
                _blipCleanup.ForEach(blip => new Blip(blip).Delete());
                _blipCleanup.Clear();
            }
        }

        private void OnPluginMessage(string name, byte[] data)
        {
            var reader = new BinaryReader(new MemoryStream(data));

            switch (name)
            {
                case "builtin:toggleblips":
                    {
                        var toggle = reader.ReadBoolean();

                        if (!toggle)
                        {
                            Notification.Show("Player blips have been disabled on this server.");
                        }

                        _blips = toggle;
                        foreach (var pair in Opponents)
                        {
                            pair.Value.Blip = toggle;
                        }
                    }
                    break;
            }
        }

        #region debug stuff

        private DateTime _artificialLagCounter = DateTime.MinValue;
        private bool _debugStarted;
        private SyncPed _debugSyncPed;

        private void Debug()
        {
            _debug.Visible = true;
            _debug.Draw();

#if DEBUGSYNCPED
            var player = Game.Player.Character;
            if (_debugSyncPed == null)
            {
                _debugSyncPed = new SyncPed(player.Model.Hash, player.Position, player.Quaternion, false);
                _debugSyncPed.IsNpc = true;
            }

            if (DateTime.Now.Subtract(_artificialLagCounter).TotalMilliseconds >= 300)
            {
                _artificialLagCounter = DateTime.Now;
                if (player.IsInVehicle())
                {
                    var veh = player.CurrentVehicle;

                    _debugSyncPed.VehiclePosition = veh.Position;
                    _debugSyncPed.VehicleRotation = veh.Quaternion;
                    _debugSyncPed.VehicleVelocity = veh.Velocity;
                    _debugSyncPed.ModelHash = player.Model.Hash;
                    _debugSyncPed.VehicleHash = veh.Model.Hash;
                    _debugSyncPed.VehiclePrimaryColor = (int)veh.Mods.PrimaryColor;
                    _debugSyncPed.VehicleSecondaryColor = (int)veh.Mods.SecondaryColor;
                    _debugSyncPed.PedHealth = player.Health;
                    _debugSyncPed.VehicleHealth = veh.Health;
                    _debugSyncPed.VehicleSeat = Util.GetPedSeat(player);
                    _debugSyncPed.IsHornPressed = Game.Player.IsPressingHorn;
                    _debugSyncPed.Siren = veh.IsSirenActive;
                    _debugSyncPed.VehicleMods = Util.GetVehicleMods(veh);
                    _debugSyncPed.Speed = veh.Speed;
                    _debugSyncPed.Steering = veh.SteeringAngle;
                    _debugSyncPed.IsInVehicle = true;
                    _debugSyncPed.PedProps = Util.GetPlayerProps(player);
                    _debugSyncPed.LastUpdateReceived = Environment.TickCount;
                }
                else
                {
                    bool aiming = Game.IsControlPressed(GTA.Control.Aim);
                    bool shooting = player.IsShooting && player.Weapons.Current?.AmmoInClip != 0;

                    GTA.Math.Vector3 aimCoord = new GTA.Math.Vector3();
                    if (aiming || shooting)
                        aimCoord = ScreenRelToWorld(GameplayCamera.Position, GameplayCamera.Rotation,
                            new Vector2(0, 0));

                    float dbgBlend;
                    uint dbgExtFlags = CollectExtendedFlags(player, out dbgBlend);

                    _debugSyncPed.AimCoords = aimCoord;
                    _debugSyncPed.Position = player.Position;
                    _debugSyncPed.Velocity = player.Velocity;
                    _debugSyncPed.Rotation = player.Quaternion;
                    _debugSyncPed.ModelHash = player.Model.Hash;
                    _debugSyncPed.CurrentWeapon = (int)player.Weapons.Current.Hash;
                    _debugSyncPed.PedHealth = player.Health;
                    _debugSyncPed.PedArmor = player.Armor;
                    _debugSyncPed.IsAiming = aiming;
                    _debugSyncPed.IsShooting = shooting;
                    _debugSyncPed.IsJumping = Function.Call<bool>(Hash.IS_PED_JUMPING, player.Handle);
                    _debugSyncPed.IsFalling = Function.Call<bool>(Hash.IS_PED_FALLING, player.Handle);
                    _debugSyncPed.IsParachuteOpen = Function.Call<int>(Hash.GET_PED_PARACHUTE_STATE, Game.Player.Character.Handle) == 2;
                    _debugSyncPed.IsInParachuteFreeFall = Function.Call<bool>(Hash.IS_PED_IN_PARACHUTE_FREE_FALL, player.Handle);
                    _debugSyncPed.ExtendedFlags = dbgExtFlags;
                    _debugSyncPed.MoveBlendRatio = dbgBlend;
                    _debugSyncPed.IsInVehicle = false;
                    _debugSyncPed.PedProps = Util.GetPlayerProps(player);
                    _debugSyncPed.LastUpdateReceived = Environment.TickCount;
                }
            }

            _debugSyncPed.DisplayLocally();

            if (_debugSyncPed.Character != null)
            {
                Function.Call(Hash.SET_ENTITY_NO_COLLISION_ENTITY, _debugSyncPed.Character.Handle, player.Handle, false);
                Function.Call(Hash.SET_ENTITY_NO_COLLISION_ENTITY, player.Handle, _debugSyncPed.Character.Handle, false);
            }

            if (_debugSyncPed.MainVehicle != null && player.IsInVehicle())
            {
                Function.Call(Hash.SET_ENTITY_NO_COLLISION_ENTITY, _debugSyncPed.MainVehicle.Handle, player.CurrentVehicle.Handle, false);
                Function.Call(Hash.SET_ENTITY_NO_COLLISION_ENTITY, player.CurrentVehicle.Handle, _debugSyncPed.MainVehicle.Handle, false);
            }
#endif
        }

        #endregion

        public void DecodeNativeCall(NativeData obj)
        {
            if (IsNativeBlocked(obj.Hash))
            {
                SendNativeCallResponse(obj.Id, "Native execution of this native blocked by client");
                return;
            }

            var list = new List<InputArgument>();

            foreach (var arg in obj.Arguments)
            {
                if (arg is IntArgument)
                {
                    list.Add(new InputArgument((uint)((IntArgument)arg).Data));
                }
                else if (arg is UIntArgument)
                {
                    list.Add(new InputArgument(((UIntArgument)arg).Data));
                }
                else if (arg is StringArgument)
                {
                    list.Add(new InputArgument(((StringArgument)arg).Data));
                }
                else if (arg is FloatArgument)
                {
                    var valueFloat = ((FloatArgument)arg).Data;
                    unsafe
                    {
                        list.Add(new InputArgument(*(uint*)&valueFloat));
                    }
                }
                else if (arg is BooleanArgument)
                {
                    list.Add(new InputArgument(((BooleanArgument)arg).Data ? 1ul : 0ul));
                }
                else if (arg is LocalPlayerArgument)
                {
                    list.Add(new InputArgument((uint)Game.Player.Character.Handle));
                }
                else if (arg is OpponentPedHandleArgument)
                {
                    var handle = ((OpponentPedHandleArgument)arg).Data;
                    lock (Opponents) if (Opponents.ContainsKey(handle) && Opponents[handle].Character != null) list.Add(new InputArgument((uint)Opponents[handle].Character.Handle));
                }
                else if (arg is Vector3Argument)
                {
                    var tmp = (Vector3Argument)arg;
                    var valueFloat = tmp.X;
                    unsafe
                    {
                        list.Add(new InputArgument(*(uint*)&valueFloat));
                        valueFloat = tmp.Y;
                        list.Add(new InputArgument(*(uint*)&valueFloat));
                        valueFloat = tmp.Z;
                        list.Add(new InputArgument(*(uint*)&valueFloat));
                    }
                }
                else if (arg is LocalGamePlayerArgument)
                {
                    list.Add(new InputArgument((uint)Game.Player.Handle));
                }
            }

            var nativeType = CheckNativeHash(obj.Hash);

            if ((int)nativeType >= 2)
            {
                if ((int)nativeType >= 3)
                {
                    var modelObj = obj.Arguments[(int)nativeType - 3];
                    int modelHash = 0;

                    if (modelObj is UIntArgument)
                    {
                        modelHash = unchecked((int)((UIntArgument)modelObj).Data);
                    }
                    else if (modelObj is IntArgument)
                    {
                        modelHash = ((IntArgument)modelObj).Data;
                    }
                    var model = new Model(modelHash);

                    if (model.IsValid)
                    {
                        model.Request(10000);
                    }
                }

                var entId = Function.Call<int>((Hash)obj.Hash, list.ToArray());
                lock (_entityCleanup) _entityCleanup.Add(entId);
                if (obj.ReturnType is IntArgument)
                {
                    SendNativeCallResponse(obj.Id, entId);
                }
                return;
            }

            if (nativeType == NativeType.ReturnsBlip)
            {
                var blipId = Function.Call<int>((Hash)obj.Hash, list.ToArray());
                lock (_blipCleanup) _blipCleanup.Add(blipId);
                if (obj.ReturnType is IntArgument)
                {
                    SendNativeCallResponse(obj.Id, blipId);
                }
                return;
            }

            if (obj.ReturnType == null)
            {
                Function.Call((Hash)obj.Hash, list.ToArray());
            }
            else
            {
                if (obj.ReturnType is IntArgument)
                {
                    SendNativeCallResponse(obj.Id, Function.Call<int>((Hash)obj.Hash, list.ToArray()));
                }
                else if (obj.ReturnType is UIntArgument)
                {
                    SendNativeCallResponse(obj.Id, Function.Call<uint>((Hash)obj.Hash, list.ToArray()));
                }
                else if (obj.ReturnType is StringArgument)
                {
                    SendNativeCallResponse(obj.Id, Function.Call<string>((Hash)obj.Hash, list.ToArray()));
                }
                else if (obj.ReturnType is FloatArgument)
                {
                    SendNativeCallResponse(obj.Id, Function.Call<float>((Hash)obj.Hash, list.ToArray()));
                }
                else if (obj.ReturnType is BooleanArgument)
                {
                    SendNativeCallResponse(obj.Id, Function.Call<bool>((Hash)obj.Hash, list.ToArray()));
                }
                else if (obj.ReturnType is Vector3Argument)
                {
                    SendNativeCallResponse(obj.Id, Function.Call<GTA.Math.Vector3>((Hash)obj.Hash, list.ToArray()));
                }
            }
        }

        public void SendNativeCallResponse(string id, object response)
        {
            var obj = new NativeResponse();
            obj.Id = id;

            if (response is int)
            {
                obj.Response = new IntArgument() { Data = ((int)response) };
            }
            else if (response is uint)
            {
                obj.Response = new UIntArgument() { Data = ((uint)response) };
            }
            else if (response is string)
            {
                obj.Response = new StringArgument() { Data = ((string)response) };
            }
            else if (response is float)
            {
                obj.Response = new FloatArgument() { Data = ((float)response) };
            }
            else if (response is bool)
            {
                obj.Response = new BooleanArgument() { Data = ((bool)response) };
            }
            else if (response is GTA.Math.Vector3)
            {
                var tmp = (GTA.Math.Vector3)response;
                obj.Response = new Vector3Argument()
                {
                    X = tmp.X,
                    Y = tmp.Y,
                    Z = tmp.Z,
                };
            }

            var msg = _client.CreateMessage();
            var bin = SerializeBinary(obj);
            msg.Write((int)PacketType.NativeResponse);
            msg.Write(bin.Length);
            msg.Write(bin);
            _client.SendMessage(msg, NetDeliveryMethod.ReliableOrdered, 0);
        }

        private NativeType CheckNativeHash(ulong hash)
        {
            switch (hash)
            {
                default:
                    return NativeType.Unknown;
                case 0xD49F9B0955C367DE:
                    return NativeType.ReturnsEntityNeedsModel2;
                case 0x7DD959874C1FD534:
                    return NativeType.ReturnsEntityNeedsModel3;
                case 0xAF35D0D2583051B0:
                case 0x509D5878EB39E842:
                case 0x9A294B2138ABB884:
                    return NativeType.ReturnsEntityNeedsModel1;
                case 0xEF29A16337FACADB:
                case 0xB4AC7D0CF06BFE8F:
                case 0x9B62392B474F44A0:
                case 0x63C6CCA8E68AE8C8:
                    return NativeType.ReturnsEntity;
                case 0x46818D79B1F7499A:
                case 0x5CDE92C702A8FCE7:
                case 0xBE339365C863BD36:
                case 0x5A039BB0BCA604B6:
                    return NativeType.ReturnsBlip;
            }
        }

        private bool IsNativeBlocked(ulong hash)
        {
            switch (hash)
            {
                default:
                    return false;
                case 0x213AEB2B90CBA7AC: // _COPY_MEMORY
                case 0x5A5F40FE637EB584: // STRING_TO_INT
                case 0xE80492A9AC099A93: // CLEAR_BIT
                case 0x8EF07E15701D61ED: // SET_BITS_IN_RANGE
                case 0x933D6A9EEC1BACD0: // SET_BIT
                    return true;
            }
        }

        public static int GetPedSpeed(GTA.Math.Vector3 firstVector, GTA.Math.Vector3 secondVector)
        {
            float speed = (firstVector - secondVector).Length();
            if (speed < 0.02f)
            {
                return 0;
            }
            else if (speed >= 0.02f && speed < 0.05f)
            {
                return 1;
            }
            else if (speed >= 0.05f && speed < 0.12f)
            {
                return 2;
            }
            else if (speed >= 0.12f)
                return 3;
            return 0;
        }

        public static bool WorldToScreenRel(GTA.Math.Vector3 worldCoords, out Vector2 screenCoords)
        {
            var num1 = new OutputArgument();
            var num2 = new OutputArgument();

            if (!Function.Call<bool>(Hash.GET_SCREEN_COORD_FROM_WORLD_COORD, worldCoords.X, worldCoords.Y, worldCoords.Z, num1, num2))
            {
                screenCoords = new Vector2();
                return false;
            }
            screenCoords = new Vector2((num1.GetResult<float>() - 0.5f) * 2, (num2.GetResult<float>() - 0.5f) * 2);
            return true;
        }

        public static GTA.Math.Vector3 ScreenRelToWorld(GTA.Math.Vector3 camPos, GTA.Math.Vector3 camRot, Vector2 coord)
        {
            var camForward = RotationToDirection(camRot);
            var rotUp = camRot + new GTA.Math.Vector3(10, 0, 0);
            var rotDown = camRot + new GTA.Math.Vector3(-10, 0, 0);
            var rotLeft = camRot + new GTA.Math.Vector3(0, 0, -10);
            var rotRight = camRot + new GTA.Math.Vector3(0, 0, 10);

            var camRight = RotationToDirection(rotRight) - RotationToDirection(rotLeft);
            var camUp = RotationToDirection(rotUp) - RotationToDirection(rotDown);

            var rollRad = -DegToRad(camRot.Y);

            var camRightRoll = camRight * (float)Math.Cos(rollRad) - camUp * (float)Math.Sin(rollRad);
            var camUpRoll = camRight * (float)Math.Sin(rollRad) + camUp * (float)Math.Cos(rollRad);

            var point3D = camPos + camForward * 10.0f + camRightRoll + camUpRoll;
            Vector2 point2D;
            if (!WorldToScreenRel(point3D, out point2D)) return camPos + camForward * 10.0f;
            var point3DZero = camPos + camForward * 10.0f;
            Vector2 point2DZero;
            if (!WorldToScreenRel(point3DZero, out point2DZero)) return camPos + camForward * 10.0f;

            const double eps = 0.001;
            if (Math.Abs(point2D.X - point2DZero.X) < eps || Math.Abs(point2D.Y - point2DZero.Y) < eps) return camPos + camForward * 10.0f;
            var scaleX = (coord.X - point2DZero.X) / (point2D.X - point2DZero.X);
            var scaleY = (coord.Y - point2DZero.Y) / (point2D.Y - point2DZero.Y);
            var point3Dret = camPos + camForward * 10.0f + camRightRoll * scaleX + camUpRoll * scaleY;
            return point3Dret;
        }

        public static GTA.Math.Vector3 RotationToDirection(GTA.Math.Vector3 rotation)
        {
            var z = DegToRad(rotation.Z);
            var x = DegToRad(rotation.X);
            var num = Math.Abs(Math.Cos(x));
            return new GTA.Math.Vector3
            {
                X = (float)(-Math.Sin(z) * num),
                Y = (float)(Math.Cos(z) * num),
                Z = (float)Math.Sin(x)
            };
        }

        public static GTA.Math.Vector3 DirectionToRotation(GTA.Math.Vector3 direction)
        {
            direction.Normalize();

            var x = Math.Atan2(direction.Z, direction.Y);
            var y = 0;
            var z = -Math.Atan2(direction.X, direction.Y);

            return new GTA.Math.Vector3
            {
                X = (float)RadToDeg(x),
                Y = (float)RadToDeg(y),
                Z = (float)RadToDeg(z)
            };
        }

        public static double DegToRad(double deg)
        {
            return deg * Math.PI / 180.0;
        }

        public static double RadToDeg(double deg)
        {
            return deg * 180.0 / Math.PI;
        }

        public static double BoundRotationDeg(double angleDeg)
        {
            var twoPi = (int)(angleDeg / 360);
            var res = angleDeg - twoPi * 360;
            if (res < 0) res += 360;
            return res;
        }

        public static GTA.Math.Vector3 RaycastEverything(Vector2 screenCoord)
        {
            var camPos = GameplayCamera.Position;
            var camRot = GameplayCamera.Rotation;
            const float raycastToDist = 100.0f;
            const float raycastFromDist = 1f;

            var target3D = ScreenRelToWorld(camPos, camRot, screenCoord);
            var source3D = camPos;

            Entity ignoreEntity = Game.Player.Character;
            if (Game.Player.Character.IsInVehicle())
            {
                ignoreEntity = Game.Player.Character.CurrentVehicle;
            }

            var dir = (target3D - source3D);
            dir.Normalize();
            var raycastResults = World.Raycast(source3D + dir * raycastFromDist,
                source3D + dir * raycastToDist, IntersectFlags.Everything, ignoreEntity);

            if (raycastResults.DidHit)
            {
                return raycastResults.HitPosition;
            }

            return camPos + dir * raycastToDist;
        }

        public static object DeserializeBinary<T>(byte[] data)
        {
            object output;
            using (var stream = new MemoryStream(data))
            {
                try
                {
                    output = Serializer.Deserialize<T>(stream);
                }
                catch (ProtoException)
                {
                    return null;
                }
            }
            return output;
        }

        public static byte[] SerializeBinary(object data)
        {
            using (var stream = new MemoryStream())
            {
                stream.SetLength(0);
                Serializer.Serialize(stream, data);
                return stream.ToArray();
            }
        }

        public int GetOpenUdpPort()
        {
            var startingAtPort = 5000;
            var maxNumberOfPortsToCheck = 500;
            var range = Enumerable.Range(startingAtPort, maxNumberOfPortsToCheck);
            var portsInUse =
                from p in range
                join used in System.Net.NetworkInformation.IPGlobalProperties.GetIPGlobalProperties().GetActiveUdpListeners()
                on p equals used.Port
                select p;

            return range.Except(portsInUse).FirstOrDefault();
        }

#if VOICE
        public static List<string> GetInputDevices()
        {
            var list = new List<string>();

            for (int n = 0; n < WaveIn.DeviceCount; n++)
            {
                var capabilities = WaveIn.GetCapabilities(n);
                list.Add(capabilities.ProductName);
            }
            return list;
        }
#endif

        public void UpdateStatusText(string text)
        {
            if (text == null)
            {
                Util.HideBusySpinner();
                return;
            }

            Util.ShowBusySpinner(text);
        }
    }

    public class MasterServerList
    {
        [JsonProperty("list")]
        public List<string> List { get; set; }
    }
}
