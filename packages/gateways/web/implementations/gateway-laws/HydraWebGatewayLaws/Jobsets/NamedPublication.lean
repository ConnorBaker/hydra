module

public import HydraWeb.Jobsets.NamedPublication
import HydraFoundationProof.WP
import all HydraWeb.Jobsets.NamedPublication

namespace Hydra.Web.Jobsets.NamedPublication

open Hydra.Controller Hydra.Completion
local notation "World" => ST.Internal.Void IO.RealWorld

/-- A successful optional observation consults the registration and original
checkpoint in order, then requests this exact winner at the configured
receiver. Faithful protected storage and reader interpretation are separate. -/
public theorem read_confirmed {cap : Capability} {sqlite db : System.FilePath} {cfg : NamedQueue.Config}
    {lineage : LedgerLineage} {scope : String} {run : DurableReceipt} {grant : NamedQueue.EvaluationGrant}
    {intent : RealizationHandoff.SelectedIntent} {q : NamedResult.Query} {r : NamedResult.Result q}
    {deadline : Nat} {s t : World} {pub : Hydra.Jobset.Publication}
    (success : (bind cap sqlite db cfg lineage scope).read run grant intent q r deadline s =
      ⟨some pub, t⟩) :
    ∃ raw registered citation evidence a b c clock root,
      registration sqlite db run s = .ok raw a ∧
      NamedDelivery.SQLite.Registration.read sqlite db cfg.ledger lineage.identity scope cfg.resourceLimits
        run.scope.1 run.scope.2 run.triggerId run.attempt.invocation
        q.selection.name q.selection.output a = .ok (citation, evidence, registered) b ∧ (registered == raw) = true ∧
      NamedQueue.citedReport run grant.authority grant.operation grant.assignment
        { intent with evidence := (Lean.Json.mkObj [("headlessReport", evidence)]).compress.toUTF8 } =
        .ok (q.derivationPath, q.outputs) ∧
      citation.request = q.key.request ∧ citation.generation = q.key.generation ∧
      IO.monoMsNow b = ⟨clock, c⟩ ∧ 0 < deadline - clock ∧
      cap.reader (deadline - clock) {
        selection := ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
          toString run.attempt.invocation, q.selection.name, q.selection.output⟩
        attempt := run.attempt.number, citation, evidence, winner := r.handle, receiver := cap.receiver
        workerPath := some r.evidence.outputPath, registration := some raw } c = ⟨.observed root, t⟩ ∧
      root.path = r.evidence.outputPath ∧ pub = ⟨cap.receiver, true, none⟩ := by
  open Hydra.WP in
  have ok : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s =
      .ok (some pub) t := by
    change ((fun e : Except IO.Error (Option Jobset.Publication) => e.toOption.join) <$>
      (observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline).toBaseIO) s =
      ⟨some pub, t⟩ at success
    rw [BaseIO.map_eq, EIO.toBaseIO_eq] at success
    cases hobs : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s with
    | error => rw [hobs] at success; cases success
    | ok v => rw [hobs] at success; cases v <;> cases success; rfl
  unfold observe at ok
  obtain ⟨⟨⟩, _, h1, ok⟩ := OptionT.bind_some ok
  obtain ⟨_, rfl⟩ := OptionT.guard_some h1
  obtain ⟨raw, a, hread, ok⟩ := OptionT.bind_some ok
  obtain ⟨⟨citation, evidence, reg⟩, b, hmatched, ok⟩ := OptionT.bind_some ok
  obtain ⟨⟨⟩, _, hsame, ok⟩ := OptionT.bind_some ok
  obtain ⟨same, rfl⟩ := OptionT.guard_some hsame
  obtain ⟨⟨drv, outputs⟩, _, hcited, ok⟩ := OptionT.bind_some ok
  obtain ⟨⟨⟩, _, hchecked, ok⟩ := OptionT.bind_some ok
  obtain ⟨checked, rfl⟩ := OptionT.guard_some hchecked
  obtain ⟨clock, c, htick, ok⟩ := OptionT.bind_some ok
  obtain ⟨⟨⟩, _, htime, ok⟩ := OptionT.bind_some ok
  obtain ⟨timeLeft, rfl⟩ := OptionT.guard_some htime
  obtain ⟨answer, _, hgot, ok⟩ := OptionT.bind_some ok
  cases answer with
  | observed root =>
    obtain ⟨⟨⟩, _, hhpath, ok⟩ := OptionT.bind_some ok
    obtain ⟨hpath, rfl⟩ := OptionT.guard_some hhpath
    obtain ⟨hok, rfl⟩ := EIO.pure_ok ok
    cases hok
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, request⟩, generation⟩, _⟩, _⟩, _⟩ := checked
    obtain ⟨citationOk, rfl⟩ := IO.ofExcept_ok (OptionT.lift_some hcited)
    exact ⟨_, _, _, _, _, _, c, clock, root, OptionT.lift_some hread, OptionT.lift_some hmatched,
      same, citationOk, request, generation, EIO.lift_BaseIO_ok (OptionT.lift_some htick),
      Nat.pos_of_ne_zero (by simpa [bne_iff_ne] using timeLeft),
      EIO.lift_BaseIO_ok (OptionT.lift_some hgot), eq_of_beq hpath, rfl⟩
  | _ => exact (OptionT.fail_EIO_some_absurd ok).elim

end Hydra.Web.Jobsets.NamedPublication
