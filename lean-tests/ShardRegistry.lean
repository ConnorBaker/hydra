import HydraEvaluationShards.ShardAuthority.Materialize

open Hydra.Controller Hydra.Controller.ShardAuthority Hydra.Evaluator

private def unexpected {α : Type} : IO α := throw (IO.userError "unexpected authority call")

/-- Exercise the materializer's dependence on the returned citation, without
implementing a frontier or assuming that this test double validates assignments. -/
def main : IO Unit := do
  let first ← IO.mkRef (none : Option Ledger.Report)
  let replacement ← IO.mkRef (none : Option Ledger.Report)
  let registry : Ledger.Registry := {
    ensure := fun _ => unexpected
    ensurePartition := fun _ _ => unexpected
    submit := fun _ _ _ => unexpected
    snapshot := fun _ => unexpected
    acceptReport := fun report => do
      match ← first.get with
      | none =>
        first.set (some report)
        return .recorded report
      | some saved =>
        unless report.assignment != saved.assignment && report.ordinal != saved.ordinal do
          throw (IO.userError "replacement retried the original physical citation")
        if report.fact != saved.fact then return .conflict
        if let some prior ← replacement.get then
          unless prior == report do throw (IO.userError "expected an exact physical retry")
          return .replayed saved
        replacement.set (some report)
        return .recorded saved
    reports := fun parent => do
      let some saved ← first.get | return none
      return if parent == saved.parent.id then some #[saved] else none
  }
  let calls ← IO.mkRef (#[] : Array Materialize.SelectedIntent)
  let registrations : Materialize.RegistrationRegistry := {
    ensure := fun intent => do
      calls.modify (·.push intent)
      return .registered ⟨1, 0⟩
    observe := unexpected
  }
  let attempt : Journal.Attempt := ⟨77, 3⟩
  let input : ParallelEvaluation.Input := {
    invocation := Materialize.parentId attempt
    snapshot := "source".toUTF8
    context := "context".toUTF8
    source := "src"
    executable := "iets"
  }
  let root : Ledger.Obligation := ⟨"root", "all"⟩
  let select : Materialize.Select := fun _ _ => #["out"]
  let send := fun (worker : String) (epoch ordinal : Nat) (line : String) => do
    let origin : ParallelEvaluation.Attribution :=
      ⟨input.invocation, input.snapshot, input.context, 0, ⟨7, 1⟩, worker, worker, ByteArray.empty⟩
    Materialize.accept registry registrations select attempt input root root.id
      ⟨epoch, Materialize.workerIdentity origin⟩ ⟨origin, ordinal, ← IO.ofExcept (Iets.parseLine line), line⟩
  let job := r#"{"attrPath":["job"],"drvPath":"early.drv","outputs":{"out":null}}"#
  let .ok (.accepted original) ← send "first" 1 1 job | throw (IO.userError "initial report failed")
  let .ok (.accepted next) ← send "second" 2 4 job | throw (IO.userError "replacement failed")
  let .ok (.accepted replay) ← send "second" 2 4 job | throw (IO.userError "replay failed")
  let saved ← IO.ofExcept (Materialize.intentFor attempt original.canonical "out")
  unless (← calls.get) == #[saved, saved, saved] do throw (IO.userError "replacement changed the intent")
  let .error .conflict ← send "second" 2 5 (job.replace "early" "other")
    | throw (IO.userError "conflict lost")
  unless (← calls.get).size == 3 do throw (IO.userError "conflict reached registration")
  let some #[restored] ← Materialize.reconcile registry registrations select attempt
    | throw (IO.userError "reconciliation failed")
  unless next.canonical == original.canonical && replay.canonical == original.canonical && restored.canonical == original.canonical &&
      (← calls.get) == #[saved, saved, saved, saved] do
    throw (IO.userError "registration did not retain the original intent")
