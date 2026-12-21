import HydraQueueLaws.NamedEvaluationMaterialization.Successor.Reconciliation
import HydraQueue.NamedEvaluationMaterialization.Codec
import HydraQueueNix.NamedPlacement.Offer
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionPostgres.ResourceReserved

/-! Reuse two enrolled operation identities across distinct realization keys.
Run the same guarded comparisons through two independent named SQL adapters. -/

open Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open NamedEvaluationMaterialization RealizationHandoff

private def limits : Array ResourceReservation.Limit := #[⟨"a", 2⟩, ⟨"b", 2⟩]

private def rule : Rule := {
  authority := "journal", profile := "consumer", name := ["ci", "release"], output := "out"
  originStore := "local", placements := #[
    ⟨"left", "builder-a", 81, 19, "ci", "local", #[⟨"a", 1⟩]⟩,
    ⟨"right", "builder-b", 82, 20, "ci", "local", #[⟨"b", 1⟩]⟩] }

private def selected (n : UInt64) : IO SelectedIntent := do
  let report : ReportMaterialization.AcceptedReport RemoteEvaluationWork.GrantCall ByteArray String :=
    ⟨⟨n, 0⟩, ⟨⟨⟨n, 0⟩, 3, ⟨4, none, "producer"⟩⟩, "input".toUTF8, rule.authority⟩,
      2, rule.name, ⟨"/nix/store/early.drv", #[(rule.output, some "/nix/store/result")]⟩⟩
  let bytes ← IO.ofExcept (renderEvidence (NamedPlacement.encodeOffer limits) #[rule] 3 0 report rule.output)
  return report.intent (fun _ _ => bytes) rule.output

private def require (test : Bool) (why : String) : IO Unit := do
  unless test do throw (IO.userError why)

private def exercise (openPool : IO ResourceReservation.Store) (replace : Bool) : IO Unit := do
  let item ← selected (if replace then 8 else 7)
  let d ← IO.ofExcept (PlacementSet.discover rule limits item item)
  let key : Key := ⟨firstRealization + (if replace then 1 else 0), 0⟩
  let group ← IO.ofExcept (d.inputs key)
  let left := group ⟨0, by decide⟩
  let right := group ⟨1, by decide⟩
  let (winner, other) := if replace then (right, left) else (left, right)
  let call := winner.call
  let who := call.request.claimant
  let peer := other.call.request.claimant
  let store := (← openPool).authority
  store.reserve key
  let .stale ← store.resolve key who 0 .succeeded | throw (IO.userError "unassigned decision")
  let .grant (.recorded (.granted 0)) ← store.grant key call.operation call.request
    | throw (IO.userError "missing first assignment")
  let .grant (.recorded .rejected) ← store.grant key other.call.operation other.call.request
    | throw (IO.userError "two winners")
  let .stale ← store.resolve key peer 0 .succeeded | throw (IO.userError "refused worker committed")
  require ((← store.dispatch key) == some winner.initial) "wrong pending dispatch"
  let takeover := {call.request with expected := some 0}
  if replace then
    let .grant (.recorded (.granted 1)) ← store.grant key 83 takeover
      | throw (IO.userError "replacement refused")
    require ((← store.held).size == 2) "replacement lost the old charge"
  let cold := (← openPool).authority
  let .grant (.recorded (.granted 0)) ← cold.grant key call.operation call.request
    | throw (IO.userError "lost original receipt")
  let stamp := if replace then 1 else 0
  if replace then
    let .stale ← cold.resolve key who 0 .succeeded | throw (IO.userError "old assignment committed")
    let expected := {winner.initial with operation := 83, assignment := 1}
    require ((← cold.dispatch key) == some expected) "replacement displaced by replay"
  let .committed ← cold.resolve key who stamp .succeeded | throw (IO.userError "winner did not commit")
  if !replace then
    let .grant (.recorded .rejected) ← cold.grant key 83 takeover
      | throw (IO.userError "replacement crossed terminal decision")
  let replay := (← openPool).authority
  let .alreadyCommitted ← replay.resolve key who stamp .succeeded | throw (IO.userError "lost decision")
  let .conflict ← replay.resolve key who stamp .failed | throw (IO.userError "changed decision")
  let .stale ← replay.resolve key peer stamp .succeeded | throw (IO.userError "peer copied decision")
  if replace then
    let .stale ← replay.resolve key who 0 .succeeded | throw (IO.userError "old assignment copied decision")
    require (← replay.release key 1) "missing replacement hold"
  require ((← replay.dispatch key).isNone && (← replay.read key) == .terminal .succeeded &&
    (← replay.release key 0) && (← replay.held).isEmpty) "terminal state or hold changed"

def main (args : List String) : IO Unit := do
  let [psql, sqlite, database] := args | throw (IO.userError "expected psql, sqlite and database")
  let tx := Sql.Postgres.transactionOn {cmd := psql}
  for pool in [ResourceReservedSQLite.openStore sqlite database "alternatives" limits,
      ResourceReservedPostgres.openWith tx "alternatives" limits] do
    exercise pool false
    exercise pool true
  IO.println "checked both placement resolution orders on SQLite and PostgreSQL"
