using System;
using System.Collections.Generic;
using System.Linq;
using GTA;

namespace GTACoOp
{
    public class PedThread : Script
    {
        public static bool IsZoneTrafficHost { get; private set; } = true;
        private static bool _wasZoneTrafficHost = true;
        private static int _lastNpcSendTime = 0;

        public PedThread()
        {
            Tick += OnTick;
        }

        public void OnTick(object sender, EventArgs e)
        {
            if (!Main.IsOnServer()) return;

            Ped localPed = Game.Player.Character;
            if (localPed == null || !localPed.Exists()) return;

            const int npcThreshold = 5000; // 5 second timeout
            const int playerThreshold = 60000; // 60 second timeout

            Dictionary<long, SyncPed> localOpps = null;
            lock (Main.Opponents) localOpps = new Dictionary<long, SyncPed>(Main.Opponents);
            foreach (var key in localOpps.Keys.ToList())
            {
                var opp = localOpps[key];
                if (opp == null || Game.GameTime - opp.LastUpdateReceived > playerThreshold)
                {
                    opp?.Clear();
                    localOpps.Remove(key);
                }
            }

            Dictionary<string, SyncPed> localNpcs = null;
            lock (Main.Npcs) localNpcs = new Dictionary<string, SyncPed>(Main.Npcs);
            foreach (var key in localNpcs.Keys.ToList())
            {
                var npc = localNpcs[key];
                if (npc == null || Game.GameTime - npc.LastUpdateReceived > npcThreshold)
                {
                    npc?.Clear();
                    localNpcs.Remove(key);
                }
            }

            lock (Main.Opponents)
            {
                foreach (var key in Main.Opponents.Keys.ToList())
                    if (!localOpps.ContainsKey(key)) Main.Opponents.Remove(key);
            }

            lock (Main.Npcs)
            {
                foreach (var key in Main.Npcs.Keys.ToList())
                    if (!localNpcs.ContainsKey(key)) Main.Npcs.Remove(key);
            }

            foreach (var opp in localOpps.Values) opp.DisplayLocally();
            foreach (var npc in localNpcs.Values) npc.DisplayLocally();

            if (Main.PlayerSettings.SyncWorld)
            {
                long localId = Main.LocalPlayerId;
                var localPos = localPed.Position;
                bool hasLowerIdNearby = false;

                if (localId != 0)
                {
                    foreach (var opp in localOpps)
                    {
                        var oppPos = opp.Value.IsInVehicle ? opp.Value.VehiclePosition : opp.Value.Position;
                        if (opp.Key < localId && oppPos.DistanceTo(localPos) < 220f)
                        {
                            hasLowerIdNearby = true;
                            break;
                        }
                    }
                }

                IsZoneTrafficHost = !hasLowerIdNearby;
                if (_wasZoneTrafficHost && !IsZoneTrafficHost)
                {
                    Main.SendWorldSharingStop();
                }
                _wasZoneTrafficHost = IsZoneTrafficHost;

                int now = Game.GameTime;
                if (IsZoneTrafficHost && now - _lastNpcSendTime >= 50)
                {
                    _lastNpcSendTime = now;

                    var excluded = new HashSet<int> { localPed.Handle };
                    foreach (var opp in localOpps.Values)
                        if (opp.Character != null && opp.Character.Exists()) excluded.Add(opp.Character.Handle);
                    foreach (var npc in localNpcs.Values)
                        if (npc.Character != null && npc.Character.Exists()) excluded.Add(npc.Character.Handle);

                    int maxNpcs = Main.PlayerSettings.MaxStreamedNpcs <= 0 ? 20 : Main.PlayerSettings.MaxStreamedNpcs;
                    foreach (Ped ped in World.GetAllPeds()
                        .Where(p => p != null && p.Exists() && !excluded.Contains(p.Handle))
                        .OrderBy(p => (p.Position - localPos).LengthSquared())
                        .Take(maxNpcs))
                    {
                        Main.SendPedData(ped);
                    }
                }
            }
            else
            {
                IsZoneTrafficHost = true;
                _wasZoneTrafficHost = true;
            }

            Main.SendPlayerData();
        }
    }
}