import HydraWorkerRecoverySQLite.ReservationScope
import HydraWorkerRecoverySQLite.Recovery
import HydraCompletionSQLite.ResourceReserved
import HydraPlanning.Planning.Baseline.Producer
import HydraElasticityRpc.Planning.Baseline.Grpc
import HydraElasticityFiles.Planning.Baseline.Relay
import HydraElasticity.WarmPool.Fleet
import HydraElasticity.WarmPool.Pressure.Observe
import HydraElasticityFiles.WarmPool.Pressure
import HydraElasticity.WarmPool.Inspection
import HydraElasticitySQLite.WarmPool
import Std.Time
import HydraTestSupport.Assertions

/-! Synthetic meter and replica provider with in-process unary calls.
The relay and scaler share the actual file and the scaler observes SQLite grants. -/

open Hydra.Agent Hydra.Completion Hydra.Controller.WarmPool
open Hydra.Controller.Planning.Baseline
open Hydra.TestSupport (check)

private def reserve (ledger : ReservedStore) (who : UInt64) : IO Unit := do
  let key : Key := ⟨who, 0⟩
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"job", #[⟨"cpu", 1⟩]⟩)
  ledger.reserve key
  let .grant (.recorded (.granted 0)) ← ledger.grant key 7 ⟨who, none, descriptor⟩
    | throw (IO.userError "missing grant")

private def exercise (sqlite dir : System.FilePath) : IO Unit := do
  let db := dir / "ledger.sqlite"
  let sample := dir / "sample.json"
  let ledger := (← ResourceReservedSQLite.openStore sqlite db "pool" #[⟨"cpu", 2⟩]).authority
  let some history := ledger.lineage | throw (IO.userError "missing history")
  discard <| Recovery.openNamedSQLite sqlite db (some history)
  ReservationScope.prepareSQLite sqlite db .named history
  let (_, some scope) ← ReservationScope.observePinnedSQLite sqlite db .named history
    | throw (IO.userError "missing scope")
  let pool ← SQLite.openLedger sqlite db history scope #[19, 20]
  let meter : Hydra.Scheduler.HeldLoad.Meter :=
    ⟨"source", ⟨"cpu", "population", .resourceGroup, some .charged⟩, "unit", "boot"⟩
  let config : Relay.Config := ⟨"unused", 20075, 10000, 100, ⟨meter, 120000000, 60000000, sample⟩⟩
  -- A first publication must not stage directly into a sample path.
  let target := fun name => { config with meter := {config.meter with sample := dir / name} }
  for name in [".hydra-00000000000000000000000000000000", ".HYDRA-aBCdef0123456789abcdef0123456789"] do
    let rejected ← (Relay.relayOnce (target name) (pure none)).toBaseIO
    check (!rejected.isOk) "a reserved staging name was accepted as a destination"
  for name in [".hydra-0123", ".hydra-0000000000000000000000000000000x"] do
    check (target name).validate.isOk "unrelated destination was rejected"
  -- Two standbys share the same source and meter, but read distinct files.
  let cold := dir / "cold.json"
  let files : Array Pressure.FileRule := #[
    ⟨19, 21, {config.meter with sample := cold}, 1000, 500⟩,
    ⟨19, 20, config.meter, 1000, 500⟩]
  let sources := Pressure.fileSources files
  let some (rule, readHot) := sources[(20 : UInt64)]? | throw (IO.userError "missing pressure rule")
  let worker : Worker := ⟨20, false⟩
  let view ← IO.mkRef (⟨"a", false, none⟩ : View)
  let provider : Provider := {
    observe := fun _ => view.get
    set := fun who version desired => do
      let v ← view.get
      check (who == 20 && version == v.version) "wrong deployment"
      view.set { v with version := version ++ "+", desired } }
  let .ofNat now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val
    | throw (IO.userError "bad UTC")
  let pair := fun (index cpu : Nat) =>
    let base := index * 1000
    (⟨meter, ⟨"unit", index * 2000, some base, none, some 7⟩,
      ⟨"unit", index * 2000 + 1000, some (base + cpu), some 0, none⟩,
      now - 1000 + index * 2⟩ : Pair)
  let input ← IO.mkRef (none : Option Pair)
  let source ← Producer.new do
    let some p ← input.get | throw (IO.userError "sample lost")
    input.set none
    return p
  let read : IO (Option Pair) := do
    let nonce ← IO.getRandomBytes 32
    let (reply, status) ← Grpc.handle source.latest (Grpc.encodeRequest nonce)
    if status.code != .ok then return none
    check (Grpc.decodeReply (nonce.set! 0 (nonce[0]! + 1)) reply).isNone "crossed reply"
    return Grpc.decodeReply nonce reply
  let contents : IO (Option String) := do
    if ← sample.pathExists then some <$> IO.FS.readFile sample else pure none
  let deliver := fun (p : Option Pair) (accept : Bool) => do
    let before ← contents
    input.set p
    check ((← source.refresh) == p.isSome) "unexpected sampling outcome"
    check ((← read) == p && (← read) == p) "read consumed or changed the sample"
    let result ← Relay.relayOnce config read
    if accept then
      let decoded : Pair ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile sample)).bind Lean.fromJson?)
      check (result == p && some decoded == p) "relay changed pair or timestamps"
    else
      check (result.isNone && before == (← contents)) "bad update crossed the relay"
  let step := fun (seen : Nat) (expected : Option Nat) (action : Action) => do
    let (next, signal) ← checkPressure pool readHot rule worker (some (now - 2000)) seen
    check (signal == expected) "wrong pressure"
    let (_, actual) ← reconcile pool provider 10 (pure 0) (Pressure.effective worker signal) none
    check (!(← pool.observe 19).openForLaunch) "pressure opened the source"
    check (actual == action) s!"unexpected action {repr actual}"
    return next

  check (← read).isNone "published before any sample"
  let (_, status) ← Grpc.handle (throw (IO.userError "unexpected read")) ByteArray.empty
  check (status.code == .invalidArgument) "missing challenge"
  let challenge := Grpc.encodeRequest (ByteArray.mk (Array.replicate 32 0))
  for latest in [source.latest, throw (IO.userError "lost sample")] do
    let (body, unavailable) ← Grpc.handle latest challenge
    check (body.isEmpty && unavailable == .unavailable "no baseline observation") "missing or failed sample"
  let high := pair 1 500
  let bad := pair 100 500
  for p in [{ bad with meter := { meter with worker := "other" } },
            { bad with meter := { meter with scope := { meter.scope with identity := "other" } } },
            { bad with meter := { meter with clockId := "other" } },
            { bad with last := { bad.last with cpuUsec := none } },
            { bad with last := { bad.last with cpuUsec := some 0 } },
            { bad with lastAtMs := now + 600000 },
            { bad with lastAtMs := now - 90000 },
            { bad with last := { bad.last with clockUsec := 121200000, cpuUsec := some 60600000 } }] do
    deliver (some p) false
  discard <| step 0 none .cold
  deliver (some high) true
  let seen ← step 0 none .cold
  check (seen == high.last.clockUsec) "uncharged evidence not consumed"
  reserve ledger 19
  deliver (some high) false
  discard <| step seen none .cold
  check ((← checkPressure pool readHot rule worker (some (now - 2000)) 0) == (high.last.clockUsec, some 500))
    "missing high interval before replacement"
  let start := some (now - 2000)
  let expected := (high.last.clockUsec, some 500)
  check ((← checkPressure pool (pure (some high)) rule worker start 0) == expected)
    "same observation changed with delivery method"
  for meter' in [{meter with clockId := "other"}, {meter with scope := {meter.scope with memoryBasis := none}}] do
    let crossed := {high with meter := meter'}
    check (bindAt now rule.meter crossed).isNone "accepted a mismatched meter"
    check ((← checkPressure pool (pure (some crossed)) rule worker start 1) == (1, none))
      "crossed observation advanced the pressure watermark"
  for unavailable in [pure none, throw (IO.userError "sample lost")] do
    check ((← checkPressure pool unavailable rule worker start 1) == (1, none))
      "missing measurement changed the watermark"
  let zero := pair 2 0
  IO.FS.writeFile cold zero.encode.compress
  let charged ← pool.observe 19
  check (Inspection.pressure rule worker charged zero now == some (0, false))
    "inspection lost measured zero"
  let unknown := {zero with last := {zero.last with cpuUsec := none}}
  check (Inspection.pressure rule worker charged unknown now).isNone "inspection invented zero CPU"
  let roster ← (#[20, 21] : Array UInt64).mapM fun id => do
    let some (link, _) := sources[id]? | throw (IO.userError "missing standby")
    return (⟨⟨id, false⟩, toString id, provider, some link⟩ : Fleet.Descriptor)
  for lane in (Fleet.lanes 2 roster).reverse do
    for state in lane do
      let target := state.descriptor.worker
      let some link := state.descriptor.link | throw (IO.userError "missing pressure link")
      let some (_, sampleFor) := sources[link.standby]? | throw (IO.userError "missing reader")
      let actual ← checkPressure pool sampleFor link target start 0
      check (actual == if target.claimant == 20 then expected else (zero.last.clockUsec, none))
        "pressure followed source or lane position instead of standby"
  -- A relay restart must retain the cumulative CPU boundary. Each new
  -- interval alone has a valid high rate, including the hidden reset.
  let interval := fun (start cpuStart cpuEnd : Nat) =>
    let later := pair 2 0
    { later with
      first := { later.first with clockUsec := start, cpuUsec := some cpuStart },
      last := { later.last with cpuUsec := some cpuEnd } }
  for inconsistent in [interval 4000 0 500, interval 4000 1400 2100,
      interval 3000 1600 2600, interval 2500 900 2500, interval 2500 1600 3000] do
    deliver (some inconsistent) false
  check (Relay.accepts config.meter.toPolicy (some high) (interval 2500 1200 2000) now)
    "a consistent overlap was rejected"
  check (Relay.accepts config.meter.toPolicy (some high) (interval 3000 1500 1500) now)
    "a matching boundary with zero CPU was rejected"
  let low := pair 2 0
  deliver (some low) true
  -- Same path and meter, but the intervening zero now determines the decision.
  let (newer, changed) ← checkPressure pool readHot rule worker (some (now - 2000)) 0
  check (newer == low.last.clockUsec && changed.isNone) "scaler reused a superseded high interval"
  deliver (some high) false
  deliver (some { high with lastAtMs := now }) false
  deliver (some { bad with lastAtMs := high.lastAtMs }) false
  let seen ← step seen none .cold
  check (seen == low.last.clockUsec) "lost the newer zero"
  deliver (some (pair 3 500)) true
  let seen ← step seen (some 500) .warming
  check ((← pool.observe 20) == ⟨false, none, 0⟩) "pressure opened an unready standby"
  let fresh := pair 4 501
  input.set (some fresh)
  check (← source.refresh) "new sample failed"
  let saved ← contents
  let lost ← Relay.relayOnce config do
    discard read
    throw (IO.userError "lost response")
  check (lost.isNone && saved == (← contents)) "failed read changed the file"
  deliver none false
  -- Run one serial lane across a lost provider reply. The simulated set
  -- applies before throwing. The next successful set keeps its old version.
  let writes ← IO.mkRef #[]
  let replica : Provider := { provider with
    set := fun who version desired => do
      let calls ← writes.get
      writes.set (calls.push (who, version, desired))
      if calls.size == 1 then return
      provider.set who version desired
      if calls.isEmpty then throw (IO.userError "lost replica reply") }
  let turn := Fleet.turn pool 60000 fun link target mark => do
    let some (_, reader) := sources[link.standby]? | throw (IO.userError "lost pressure reader")
    checkPressure pool reader link target (some (now - 100000)) mark
  let state : Fleet.State := ⟨⟨worker, "standby", replica, some rule⟩, none, seen⟩
  let (waiting, none, .ok .waiting) ← turn state | throw (IO.userError "missing idle interval")
  check (waiting.idle.isSome && waiting.seen == seen) "wrong initial pressure state"
  let standby ← IO.ofExcept (WorkerInstance.parse "standby-1")
  view.modify fun v => { v with serving := some standby, version := v.version ++ "+" }
  let before := (← view.get).version
  check (← view.get).desired "missing earlier warm request"
  deliver (some fresh) true
  let (failed, some 501, .error _) ← turn waiting | throw (IO.userError "missing lost reply")
  let written := before ++ "+"
  let uncertain ← view.get
  check (failed.idle.isNone && failed.seen == fresh.last.clockUsec &&
    (← writes.get) == #[(20, before, true)] && uncertain.version == written &&
    uncertain.desired && uncertain.serving == some standby &&
    (← pool.observe 20) == ⟨false, none, 0⟩) "lost write reset pressure or opened gate"
  let ignored := fun state expected => do
    check ((← readHot) == some expected) "expected a decodable pressure sample"
    let (next, none, .ok .waiting) ← turn state | throw (IO.userError "reused pressure")
    check (next.seen == fresh.last.clockUsec && (← writes.get).size == 1 &&
      (← pool.observe 20) == ⟨false, none, 0⟩) "rejected sample advanced state"
    return next
  let retried ← ignored failed fresh
  let later := pair 5 502
  -- Replace the file outside the relay to exercise the scaler's own
  -- guards. Both samples have a newer elapsed end and post-start UTC.
  let other := {later with meter := {meter with clockId := "other"}}
  IO.FS.writeFile sample other.encode.compress
  let crossed ← ignored retried other
  let expired := {later with lastAtMs := now - 90000}
  IO.FS.writeFile sample expired.encode.compress
  let stale ← ignored crossed expired
  IO.FS.writeFile sample fresh.encode.compress
  deliver (some later) true
  let (warming, some 502, .ok .warming) ← turn stale | throw (IO.userError "unchanged version opened gate")
  check (warming.seen == later.last.clockUsec && (← pool.observe 20) == ⟨false, none, 0⟩)
    "unchanged provider version admitted the standby"
  let latest := pair 6 503
  deliver (some latest) true
  let (active, some 503, .ok .activated) ← turn warming | throw (IO.userError "missing activation")
  check (active.seen == latest.last.clockUsec && (← view.get).version == written ++ "+" &&
    (← writes.get) == #[(20, before, true), (20, written, true), (20, written, true)])
    "activation did not fence the uncertain write"
  check ((← pool.observe 20) == ⟨false, some standby, 0⟩) "missing prewarm or invented a grant"
  reserve ledger 20
  deliver none false
  let (running, none, .ok .running) ← turn active | throw (IO.userError "lost hard demand")
  check (running.seen == active.seen && !(← pool.observe 19).openForLaunch &&
    (← writes.get).size == 3) "pressure changed the source gate or repeated activation"
  -- A supplied check can fail outside the file reader's own handler.
  let checked ← IO.mkRef #[]
  let unavailable : Pressure.Rule → Worker → Nat → IO (Nat × Option Nat) := fun _ target mark => do
    checked.modify (·.push (target.claimant, mark))
    throw (IO.userError "pressure unavailable")
  let coldVersion := (← view.get).version ++ "+"
  view.set ⟨coldVersion, false, none⟩
  let (charged, none, .ok .warming) ← Fleet.turn pool 60000 unavailable running
    | throw (IO.userError "pressure failure suppressed charged demand")
  check (charged.seen == latest.last.clockUsec && (← checked.get) == #[(20, charged.seen)])
    "pressure failure lost the elapsed watermark"
  check ((← view.get).desired && (← writes.get).back? == some (20, coldVersion, true))
    "charged standby did not request a replica"
  let broken := { pool with observe := fun _ => throw (IO.userError "ledger unavailable") }
  let (lost, none, .error err) ← Fleet.turn broken 60000 unavailable { charged with idle := waiting.idle }
    | throw (IO.userError "pressure failure masked a ledger failure")
  check (err.toString == "ledger unavailable" && lost.idle.isNone && lost.seen == charged.seen)
    "failed reconciliation retained idle evidence or lost the ledger error"
  check ((← ledger.held).size == 2) "lost a charge"

def main (args : List String) : IO Unit := do
  let [sqlite, dir] := args | throw (IO.userError "expected SQLITE DIRECTORY")
  IO.FS.createDir dir
  exercise sqlite dir
