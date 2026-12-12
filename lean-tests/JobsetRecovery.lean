import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Web.Jobsets.Recovery

open Hydra.Controller Hydra.Web.Jobsets Hydra.Evaluator.Journal

private def busy : Scope := ("fixture", "busy")
private def waiting : Scope := ("fixture", "waiting")

private def configured (scope : Scope) : Jobset := {
  project := scope.1
  name := scope.2
  source := "source"
  selections := #[⟨["job"], "out"⟩] }

private def register (service : DurableService) (scope : Scope) (token : String) : IO DurableReceipt := do
  let .accepted receipt false ← service.register scope token false
    | throw (IO.userError s!"expected a new durable registration for {token}")
  return receipt

private def waitUntil (condition : BaseIO Bool) (timeout : Nat) : BaseIO Bool := do
  let deadline := (← IO.monoMsNow) + timeout
  repeat
    if ← condition then return true
    if (← IO.checkCanceled) || deadline ≤ (← IO.monoMsNow) then return false
    IO.sleep 10

private structure Sweep where
  refusals : Nat := 0
  accepted : Array (Scope × String × Attempt) := #[]
  released : Bool := true

private def run (sqlite database : System.FilePath) : IO Unit := do
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let durable ← openDurable #[configured busy, configured waiting] registry fun _ =>
    pure { profile := "fixture", journalSource := "retained-source".toUTF8 }
  -- A malformed fresh candidate must not leave an unreadable registration.
  let malformed ← openDurable #[configured busy] registry fun _ =>
    pure {
      profile := "fixture"
      journalSource := "retained-source".toUTF8
      operation := some ⟨Array.replicate 31 0⟩ }
  let .error _ ← (malformed.register busy "pressure-0" false).toBaseIO
    | throw (IO.userError "accepted a malformed operation token")
  unless (← durable.latest busy).isNone do
    throw (IO.userError "invalid operation consumed a registration")
  let pressure ← (List.range 4).mapM fun index => register durable busy s!"pressure-{index}"
  -- Fill the first page without asking for a fifth coordinator slot yet.
  let accounted ← (List.range 4).mapM fun index => register durable busy s!"accounted-{index}"
  let nextBusy ← register durable busy "next-pressure-page"
  let retained ← register durable waiting "wait-for-capacity"
  let recovery ← Recovery.create
  for receipt in accounted do
    unless ← recovery.schedule receipt (fun _ => pure true) do
      throw (IO.userError "could not seed previously accounted receipts")
    unless ← waitUntil (return !(← recovery.isActive receipt.attempt)) 5000 do
      throw (IO.userError "accounted receipt did not finish")
  let sweep ← Std.Mutex.new ({} : Sweep)
  let submit := fun (receipt : DurableReceipt) => do
    let before ← sweep.atomically get
    let scheduled ← recovery.schedule receipt (automatic := true) fun work => do
      if work.scope == waiting then return true
      -- The busy scope can refill all its slots on each subsequent sweep.
      -- Each wave returns an inconclusive result after the other scope defers.
      discard <| waitUntil (sweep.atomically do return (← get).refusals > before.refusals) 12000
      return false
    if scheduled then
      sweep.atomically do
        modify fun observed =>
          { observed with accepted := observed.accepted.push (receipt.scope, receipt.triggerId, receipt.attempt) }
    else if receipt.scope == waiting then
      sweep.atomically do modify fun observed => { observed with refusals := observed.refusals + 1 }
      let released ← waitUntil (pressure.allM fun run => return !(← recovery.isActive run.attempt)) 5000
      unless released do sweep.atomically do modify fun observed => { observed with released := false }
    return scheduled
  recovery.withPolling #[busy, waiting] durable submit do
    let initialPageSize := pressure.length + accounted.length
    unless ← waitUntil (sweep.atomically do return (← get).accepted.size > initialPageSize) 18000 do
      throw (IO.userError "the sweep never offered a receipt after releasing coordinator capacity")
    let observed ← sweep.atomically get
    let expected := some (retained.scope, retained.triggerId, retained.attempt)
    unless observed.released && observed.refusals == 1 && observed.accepted[initialPageSize]? == expected do
      throw (IO.userError "the busy scope reacquired capacity before the exact deferred receipt")
    let next := some (nextBusy.scope, nextBusy.triggerId, nextBusy.attempt)
    unless ← waitUntil (sweep.atomically do return (← get).accepted[initialPageSize + 1]? == next) 12000 do
      throw (IO.userError "scope rotation did not resume after the deferred receipt recovered")
  let .accepted replayed true ← durable.register waiting retained.triggerId false
    | throw (IO.userError "exact replay lost the original waiting trigger")
  unless replayed.attempt == retained.attempt &&
      replayed.binding.producer.journalSource.data == retained.binding.producer.journalSource.data do
    throw (IO.userError "recovery changed the retained attempt or source binding")
  IO.println "The exact deferred receipt recovered before the busy scope could refill its slots."

def main : List String → IO Unit
  | [sqlite, database] => run sqlite database
  | _ => throw (IO.userError "expected SQLITE DATABASE")
