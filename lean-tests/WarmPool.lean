import Hydra.Agent.NamedAuthority
import Hydra.Agent.Recovery
import Hydra.Agent.ReservationScope
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Controller.WarmPool.SQLite

/-! Real direct permissions, charges and idle gate with a simulated
replica provider. The fixture claims permissions but starts no processes. -/

open Hydra.Agent Hydra.Completion Hydra.Controller.WarmPool
open Hydra.Agent.Control (DispatchHandle)

private def require (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

private def rejected (action : IO α) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError "unexpected success")

private def grant (ledger : ReservedStore) (id : UInt64) : IO DispatchHandle := do
  let key : Key := ⟨id, 0⟩
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"job", #[⟨"cpu", 1⟩]⟩)
  ledger.reserve key
  let .grant (.recorded (.granted 0)) ← ledger.grant key 7 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing grant")
  let some dispatch ← ledger.dispatch key | throw (IO.userError "missing dispatch")
  return ⟨key, dispatch⟩

private def exercise (sqlite db : System.FilePath) (seed : Option Bool) : IO Unit := do
  let store ← ResourceReservedSQLite.openStore sqlite db "pool" #[⟨"cpu", 2⟩]
  let ledger := store.authority
  let some lineage := ledger.lineage | throw (IO.userError "missing lineage")
  discard <| Recovery.openNamedSQLite sqlite db (some lineage)
  ReservationScope.prepareSQLite sqlite db .named lineage
  let inspect := ReservationScope.observePinnedSQLite sqlite db .named lineage
  let (history, some scope) ← inspect | throw (IO.userError "missing worker scope")
  let route : NamedAuthority.Route := ⟨history, scope, 19⟩
  let openGate := SQLite.openLedger sqlite db lineage
  let pool ← openGate scope #[19]
  if let some charged := seed then
    if charged then discard (grant ledger 1)
    IO.println (Lean.Json.mkObj [("history", .str history), ("scope", .str scope)]).compress
    return
  let initial ← grant ledger 1
  let direct ← Recovery.openDirectNamedSQLite sqlite db lineage scope (some 19)
  let call := NamedAuthority.serve route inspect ledger direct route
  let demand := pool.observe 19
  require ((← demand) == ⟨true, false, 1⟩) "demand while closed"
  let .claim .refused ← call (.claim initial) | throw (IO.userError "launched while closed")
  let view ← IO.mkRef (⟨"a", false, false⟩ : View)
  let writes ← IO.mkRef (#[] : Array Bool)
  let provider : Provider := {
    observe := fun c => do
      require (c == 19) "unexpected observer"
      view.get
    set := fun c version desired => do
      let current ← view.get
      require (c == 19 && version == current.version) "stale replica mutation"
      writes.modify (·.push desired)
      view.set { current with version := version ++ "+", desired, ready := desired && current.ready } }
  let worker : Worker := ⟨19, false⟩
  let step := fun (now : Nat) (since : Option Idle) => reconcile pool provider 10 (pure now) worker since
  let (none, .warming) ← step 0 none | throw (IO.userError "startup")
  require (!(← demand).openForLaunch && (← view.get).desired) "desired mistaken for ready"
  view.modify fun v => { v with ready := true, version := v.version ++ "+" }
  let (none, .activated) ← step 1 none | throw (IO.userError "activation")
  let .claim .acquired ← call (.claim initial) | throw (IO.userError "first launch")
  let .claim .alreadyClaimed ← call (.claim initial) | throw (IO.userError "duplicate launch")
  let .resolve .committed ← call (.resolve initial .succeeded) | throw (IO.userError "outcome")
  let (none, .running) ← step 100 none | throw (IO.userError "resolved hold")
  require (!(← pool.closeIdle 19 1)) "closed despite resolved charge"
  let .release true ← call (.release initial) | throw (IO.userError "release")

  -- A whole grant can come and go between the idle read and the close.
  let (some idle, .waiting) ← step 101 none | throw (IO.userError "first sample")
  let (some almost, .waiting) ← step 110 (some idle) | throw (IO.userError "early close")
  let transient : Ledger := { pool with closeIdle := fun c generation => do
    let h ← grant ledger 2
    let .retire .unused ← call (.retire h) | throw (IO.userError "retire")
    let .release true ← call (.release h) | throw (IO.userError "drain")
    pool.closeIdle c generation }
  let (none, .raced) ← reconcile transient provider 10 (pure 111) worker (some almost)
    | throw (IO.userError "unobserved demand failed to invalidate contraction")
  require ((← demand) == ⟨false, true, 2⟩ && (← writes.get) == #[true, true]) "raced write"
  let (some reset, .waiting) ← step 120 (some almost) | throw (IO.userError "stale idle time")
  let (some next, .waiting) ← step 119 (some reset) | throw (IO.userError "regressing clock")
  require (next.start == 119) "regression carried old grace"
  let (none, .scaledDown) ← step 129 (some next) | throw (IO.userError "grace boundary")
  let (none, .cold) ← step 130 none | throw (IO.userError "cold replica")

  -- Keep a baseline warm even at zero demand. Then lose the reply to
  -- contraction. The old conditional write may still be in flight.
  let (none, .warming) ← reconcile pool provider 0 (pure 130) ⟨19, true⟩ none
    | throw (IO.userError "cold baseline")
  require ((← view.get).desired && !(← demand).openForLaunch) "baseline confirmation"
  view.modify fun v => { v with ready := true, version := v.version ++ "+" }
  let (none, .activated) ← reconcile pool provider 0 (pure 131) ⟨19, true⟩ none
    | throw (IO.userError "warm floor")

  -- Only enrollment changes. The old idle close still matches the grant count.
  require ((← demand) == ⟨false, true, 2⟩) "expected an open idle gate"
  let retiring ← openGate scope #[19, 21]
  rejected (pool.closeIdle 19 2)
  require ((← retiring.observe 19) == ⟨false, true, 2⟩) "stale scaler closed idle worker"
  let pending ← IO.mkRef (none : Option (IO Unit))
  let delayed : Provider := { provider with set := fun c version desired => do
    require (!desired && !(← retiring.observe 19).openForLaunch) "contraction without fence"
    pending.set (some (provider.set c version desired))
    throw (IO.userError "unobserved response") }
  rejected (reconcile retiring delayed 0 (pure 132) worker none)
  let some late ← pending.get | throw (IO.userError "no scale request")
  let queued ← grant ledger 3
  let .claim .refused ← call (.claim queued) | throw (IO.userError "unguarded restart")
  let restarted ← openGate scope #[19]
  let current := restarted.observe 19
  rejected demand
  rejected (retiring.observe 19)
  rejected (retiring.reopen 19)
  require ((← current) == ⟨true, false, 3⟩) "stale activation or lost demand"
  let .claim .refused ← call (.claim queued) | throw (IO.userError "stale activation enabled claim")

  -- Replacing one claimant leaves its former peer under the same scaler.
  retiring.reopen 21
  require ((← retiring.observe 21) == ⟨false, true, 0⟩ && (← retiring.closeIdle 21 0))
    "replacement disabled a disjoint worker"
  require ((← retiring.observe 21) == ⟨false, false, 0⟩) "disjoint close lost"
  let (none, .activated) ← reconcile restarted provider 10 (pure 133) worker none
    | throw (IO.userError "activation after uncertain write")
  rejected late
  require ((← view.get).desired && (← current) == ⟨true, true, 3⟩) "late contraction"
  require ((← store.winnerWhileHeld queued.key queued.dispatch) == some queued.dispatch)
    "restart changed the charged assignment"
  let legacy ← Recovery.openDirectNamedSQLite sqlite db lineage scope
  let .claim .refused ← NamedAuthority.serve route inspect ledger legacy route (.claim queued)
    | throw (IO.userError "legacy route bypassed enrollment")

  -- Another claimant takes over. The original uncertain launch still
  -- holds a slot on worker 19, even though it no longer owns the request.
  let .claim .acquired ← call (.claim queued) | throw (IO.userError "claim")
  let replacement ← Recovery.openDirectNamedSQLite sqlite db lineage scope (some 19)
  let .claim .alreadyClaimed ← NamedAuthority.serve route inspect ledger replacement route (.claim queued)
    | throw (IO.userError "replacement reused launch")
  let .grant (.recorded (.granted 1)) ← ledger.grant queued.key 8 ⟨20, some 0, queued.dispatch.descriptor⟩
    | throw (IO.userError "successor")
  let (none, .running) ← reconcile restarted provider 10 (pure 1000) worker none
    | throw (IO.userError "superseded worker drained")
  require ((← current) == ⟨true, true, 3⟩ && !(← restarted.closeIdle 19 3)) "lost superseded charge"
  rejected (openGate scope #[19, 20])
  require ((← current) == ⟨true, true, 3⟩) "failed fleet enrollment displaced scaler"
  let some successor ← ledger.dispatch queued.key | throw (IO.userError "missing replacement")
  let other := { route with claimant := 20 }
  let peer := NamedAuthority.serve other inspect ledger legacy other
  let .claim .acquired ← peer (.claim ⟨queued.key, successor⟩) | throw (IO.userError "unenrolled worker blocked")
  require ((← ledger.held).size == 2) "changed durable charges"
  let .resolve .committed ← peer (.resolve ⟨queued.key, successor⟩ .succeeded)
    | throw (IO.userError "peer decision")
  let .release true ← peer (.release ⟨queued.key, successor⟩) | throw (IO.userError "peer release")
  require ((← ledger.held).size == 1 && (← current).charged && !(← restarted.closeIdle 19 3))
    "lone superseded charge ignored"
  rejected (openGate (if history == scope then scope ++ "0" else history) #[19])

  -- A cached warm listener must still check the gate in its claim transaction.
  let fresh ← grant ledger 4
  discard <| IO.Process.run { cmd := sqlite.toString, args := #[db.toString,
    "DELETE FROM hydra_resource_worker_gate WHERE claimant='19'"] }
  rejected current
  rejected (restarted.reopen 19)
  rejected (openGate scope #[19])
  let .claim .refused ← call (.claim fresh) | throw (IO.userError "missing gate allowed launch")

def main (args : List String) : IO Unit := do
  match args with
  | [sqlite, db] => exercise sqlite db none
  | [sqlite, db, "seed"] => exercise sqlite db (some true)
  | [sqlite, db, "empty"] => exercise sqlite db (some false)
  | _ => throw (IO.userError "expected SQLITE DATABASE [seed|empty]")
