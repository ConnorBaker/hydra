import HydraCompletionPostgres.ResourceReserved
import HydraCompletionPostgresLaws.Store
import HydraTestSupport.Assertions

open Hydra.Agent.Recovery
open Hydra.Completion
open Hydra.Completion.ResourceReservation (Binding Limit)
open Hydra.TestSupport (rejectWith)
open Hydra.TestSupport (requireProp)

private def limits : Array Limit := #[⟨"memory", 7⟩, ⟨"cpu", 2⟩]
private def key : Key := ⟨42, 9⟩
private def other : Key := ⟨42, 10⟩
private def actor : ExecutionIdentity := ⟨"boundary", "original"⟩
private def result : ByteArray := ⟨#[0, 255, 1, 0]⟩

private abbrev require := @requireProp

private def reject (action : IO α) (reason : String) : IO Unit :=
  rejectWith action (·.toString.contains reason) s!"expected refusal: {reason}"

private def openManaged := ResourceReservedPostgres.Launch.openWith

private def managed (pool : ResourceReservedPostgres.Launch.Pool) :
    IO (ManagedJournal UInt64 UInt64 String) := do
  let some journal := pool.journal.managed | throw (IO.userError "missing managed journal")
  return journal

private def checkModes (tx legacy : Hydra.Sql.Postgres.Transaction) : IO Unit := do
  let plain ← ResourceReservedPostgres.openWith legacy "named" limits
  reject (openManaged legacy "named" limits) "launch mode changed"
  reject (ResourceReservedPostgres.openWith tx "named" limits) "launch mode changed"
  reject (openManaged tx "named" #[⟨"cpu", 1⟩]) "limits"
  let arity := "SELECT pronargs FROM pg_proc WHERE pronamespace = 'hydra_resource_reserved'::regnamespace
    AND proname = 'resolve_recoverable_request'"
  require ((← tx arity true) = "6" ∧ (← legacy arity true) = "5") "cross-mode schema installation"
  let binding := "SELECT encode(binding, 'hex') FROM hydra_resource_reserved.pool"
  require ((← tx binding true) ≠ (← legacy binding true)) "legacy binding alias"
  reject (tx "SELECT hydra_resource_reserved.resolve_recoverable_request(42,9,5,'0','succeeded')" false)
    "does not exist"
  let some pin := plain.authority.lineage | throw (IO.userError "missing ordinary history")
  reject (ResourceReservedPostgres.HeldPage.read tx pin "named" limits 42 42 none 8 .managed)
    "missing held page"

-- Lose an actual committed reply at the transaction boundary.
private def lose (tx : Hydra.Sql.Postgres.Transaction) : Hydra.Sql.Postgres.Transaction := fun sql ro => do
  let answer ← tx sql ro
  if answer == "acquired" || answer == "committed" then
    throw (IO.userError s!"lost {answer}")
  return answer

def main (args : List String) : IO Unit := do
  let [phase, psql, ordinary] := args | throw (IO.userError "expected phase, psql and ordinary database")
  let tx := Hydra.Sql.Postgres.transactionOn {cmd := psql}
  let legacy := Hydra.Sql.Postgres.transactionOn {cmd := psql, args := #["-d", ordinary]}
  let pool ← openManaged tx "named" limits.reverse
  let store := pool.store
  let journal ← managed pool
  let some pin := store.lineage | throw (IO.userError "missing lineage")
  let some launch := pool.journal.lineage | throw (IO.userError "missing launch lineage")
  require (pin.identity = launch.identity ∧ pin.domain = launch.domain) "split ledger"
  let page := ResourceReservedPostgres.HeldPage.read tx pin "named" limits 42 42 none 8 .managed
  let work ← IO.ofExcept (Binding.encode ⟨"job", #[⟨"memory", 5⟩, ⟨"cpu", 2⟩]⟩)
  let d : GrantRecovery.Dispatch UInt64 UInt64 String := ⟨7, 5, 0, work⟩
  let request : GrantRecovery.Request UInt64 String := ⟨5, none, work⟩
  let call : ResourceReservedPostgres.Decision.Call := ⟨key, 7, request⟩
  let decision := ResourceReservedPostgres.Decision.read tx pin "named" limits call .managed
  let checkDecision (entry : Authorized.Entry Outcome) (held : Bool) := do
    let view ← decision
    let grant : ResourceReservedPostgres.Decision.Grant := ⟨⟨call, 0, #[some 2, some 5]⟩, held⟩
    require (view = ⟨entry, some grant, some (.recorded (.granted 0)), some held⟩)
      "managed grant decision changed"
  let guarded := "slot settlement requires exact launch closure"
  checkModes tx legacy
  let plain ← ResourceReservedPostgres.openWith legacy "named" limits
  let some plainPin := plain.authority.lineage | throw (IO.userError "missing ordinary history")
  let missing := "missing named decision history or pool binding"
  reject (ResourceReservedPostgres.Decision.read tx pin "named" limits call) missing
  reject (ResourceReservedPostgres.Decision.read legacy plainPin "named" limits call .managed) missing
  require ((← ResourceReservedPostgres.Decision.read legacy plainPin "named" limits call) =
    ⟨.unknown, none, none, none⟩) "missing empty ordinary decision"
  reject (ResourceReservedPostgres.HeldPage.read tx pin "named" limits 42 42 none 8) "missing held page"
  if phase == "seed" then
    store.reserve key
    store.reserve other
    require ((← store.grant key 7 request) = .grant (.recorded (.granted 0))) "grant"
    checkDecision (.pending (some 0)) true
    reject (store.release key 0) guarded
    require ((← pool.journal.claim ⟨key, d⟩) = .refused) "unmanaged claim"
    for wrong in [{d with claimant := 6}, {d with operation := 8}, {d with assignment := 1},
                  {d with descriptor := work ++ " "}] do
      require ((← journal.claim ⟨key, wrong⟩ actor) = .refused) "wrong dispatch"
    let uncertain ← openManaged (lose tx) "named" limits
    reject ((← managed uncertain).claim ⟨key, d⟩ actor) "lost acquired"
    let some retained ← pool.readLaunchable ⟨key, d⟩ | throw (IO.userError "missing prospective permission")
    require (retained.identity = actor ∧ retained.quiescence.isNone) "wrong occurrence"
    require ((← journal.claim ⟨key, d⟩ actor) = .alreadyClaimed) "fresh claim replay"
    reject (uncertain.store.resolve key 5 0 (.succeeded result)) "lost committed"
  else
    require (phase = "recover") "unknown phase"
  require ((← pool.readLaunchable ⟨key, d⟩).isNone) "terminal launch"
  require ((← store.read key) = .terminal (.succeeded result)) "missing success bytes"
  checkDecision (.terminal 0 .succeeded) true
  require ((← pool.winnerWhileHeld (call.handle 0)) = some d) "missing held winner"
  require ((← pool.capacity) = #[⟨"cpu", 2, 2⟩, ⟨"memory", 7, 5⟩]) "lost charge"
  let ([row], _) ← page | throw (IO.userError "missing held page")
  require (row.call.key = key ∧ row.call.operation = 7 ∧ row.call.request = request ∧
    row.assignment = 0 ∧ row.charges = #[some 2, some 5]) "changed grant"
  reject (store.release key 0) guarded
  require ((← store.grant other 8 request) = .reservationRefused) "success freed capacity"
  if phase == "seed" then return
  require ((← store.resolve key 5 0 (.succeeded result)) = .alreadyCommitted) "lost replay"
  require ((← store.resolve key 5 0 (.succeeded (result.push 0))) = .conflict) "changed reference"
  require ((← store.resolve key 6 0 (.succeeded result)) = .stale) "wrong claimant"
  let some retained ← journal.read ⟨key, d⟩ | throw (IO.userError "lost claim")
  require (retained.identity = actor ∧ retained.quiescence.isNone) "lost occurrence"
  let #[row] ← journal.unsettled actor.boundary ⟨none, none⟩ | throw (IO.userError "unsettled scan")
  require (row.key = key ∧ row.dispatch = d ∧ row.occurrence = actor.occurrence) "unsettled scan"
  require (← journal.retireUnsettled ⟨key, d⟩ actor) "retirement"
  require ((← journal.claim ⟨key, d⟩ actor) = .refused) "rearmed"
  reject (store.release key 0) guarded
  require (!(← journal.recordQuiet ⟨key, d⟩ ⟨⟨"boundary", "other"⟩, "joined"⟩)) "wrong occurrence"
  reject (store.release key 0) guarded
  require (← journal.recordQuiet ⟨key, d⟩ ⟨actor, "joined"⟩) "drain"
  require (!(← journal.recordQuiet ⟨key, d⟩ ⟨actor, "changed"⟩)) "changed drain"
  require (← store.release key 0) "release"
  require (!(← store.release key 0)) "duplicate release"
  checkDecision (.terminal 0 .succeeded) false
  require ((← store.read key) = .terminal (.succeeded result)) "lost settled evidence"
  let ([], none) ← page | throw (IO.userError "settled page")
  require ((← store.grant other 8 request) = .grant (.recorded (.granted 0))) "retry"
  let unused := { d with operation := 8 }
  require ((← pool.journal.retire ⟨other, unused⟩) = .unused) "unused retirement"
  require ((← journal.claim ⟨other, unused⟩ actor) = .refused) "late launch"
  require (← store.release other 0) "unused release"
  require ((← pool.capacity) = #[⟨"cpu", 2, 0⟩, ⟨"memory", 7, 0⟩]) "residual charge"
