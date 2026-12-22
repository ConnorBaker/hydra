import HydraWeb.Jobsets.Remote.Scheduled

open Hydra Hydra.Completion Hydra.Controller Hydra.Evaluator Hydra.Jobset Hydra.Web.Jobsets

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def mkReceipt (auth : String) : IO DurableReceipt := do
  let job : Jobset := {
    project := "demo", name := "ci", source := "/nix/store/src"
    selections := #[⟨["ci", "job"], "out"⟩] }
  let saved ← IO.mkRef (none : Option (JobsetRunRegistry.Run ByteArray ByteArray))
  let registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray := {
    lookup := fun _ _ => saved.get
    ensure := fun _ _ req binding => do
      let run : JobsetRunRegistry.Run ByteArray ByteArray := ⟨req, binding, ⟨1001, 0⟩⟩
      saved.set (some run)
      return .accepted run
    latest := fun _ => pure none
    inventory := fun _ => pure #[] }
  let epoch ← Hydra.Web.Jobsets.freshEpoch true
  let durable ← openDurable #[job] registry fun _ => pure {
    profile := "source"
    journalSource := "source-pin".toUTF8
    authority := some auth
    operation := some (ByteArray.mk (Array.replicate 32 1))
    historyEpoch := some epoch }
  let .accepted receipt false ← durable.register ("demo", "ci") "trig-1" false
    | throw (IO.userError "failed to register fixture receipt")
  return receipt

private def mkSelectedIntent : RealizationHandoff.SelectedIntent := {
  origin := ⟨⟨1001, 0⟩, ["ci", "job"], "out"⟩
  ordinal := 0
  evidence := WorkEvidence.encode "/nix/store/a.drv" #[("out", some "/nix/store/out")] }

/-- Unit regression test for H2 offline evaluator-ledger fallback:
1. When the evaluator journal endpoint is unreachable (`found` has `.error`) and
   `settledEvaluation` confirms durable settlement on the evaluator ledger,
   `readScheduledRunAttempt` reports `evaluation.status == .succeeded`.
2. Negative counterexample: when the child realization has already succeeded
   but `settledEvaluation` returns `none` (parent evaluator ledger still
   `pending` without a terminal seal), `evaluation.status` MUST remain `.pending`. -/
def main : IO Unit := do
  let auth := (← JournalAuthority.fresh).val
  let receipt ← mkReceipt auth
  let intent := mkSelectedIntent
  let key : Key := ⟨1, 0⟩
  let grant : NamedQueue.EvaluationGrant := ⟨auth, 3, 0⟩
  let unreachable : RemoteEvaluator := {
    authority := auth, host := "127.0.0.1", port := 1, iets := none }
  let accounts ← Std.Mutex.new ({} : Std.HashMap Scope AccountingCache)
  let recovery ← Recovery.create
  let mkGateway (fallback : DurableReceipt → IO (Option EvaluationStatus)) : NamedQueue.Gateway := {
    enroll := id
    evaluation := fun _ => pure (some (grant, #[(intent, key)]))
    settledEvaluation := fallback
    progress := fun _ => pure (.terminal 0 .succeeded, none)
    results := fun _ _ => pure none }
  -- Positive case: offline evaluator after durable settlement.
  let settled ← readScheduledRunAttempt #[unreachable] 4096
    (mkGateway fun _ => pure (some ⟨.succeeded, none⟩))
    none accounts recovery none receipt
  check (settled.val.evaluation.status == .succeeded)
    s!"expected offline settled evaluation to report succeeded, got {settled.val.evaluation.message.getD ""}"
  -- Negative counterexample: child build succeeded, parent evaluator still pending.
  let pending ← readScheduledRunAttempt #[unreachable] 4096
    (mkGateway fun _ => pure none)
    none accounts recovery none receipt
  check (pending.val.evaluation.status == .pending)
    s!"expected unsealed evaluator ledger to stay pending despite succeeded child, got {pending.val.evaluation.message.getD ""}"
  IO.println "H2 offline evaluator-ledger fallback verified (settled -> succeeded, unsealed child-only -> pending)"
