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
  open Hydra.WP Std.WP in
  have ok : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s =
      .ok (some pub) t := by
    change ((fun e : Except IO.Error (Option Jobset.Publication) => e.toOption.join) <$>
      (observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline).toBaseIO) s =
      ⟨some pub, t⟩ at success
    rw [BaseIO.map_eq, EIO.toBaseIO_eq] at success
    cases hobs : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s with
    | error => rw [hobs] at success; cases success
    | ok v => rw [hobs] at success; cases v <;> cases success; rfl
  apply Triple.of_OptionT_some ok
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · obtain ⟨_, hw1⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) _) s = _›
    obtain ⟨h2, hw2⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((_ == raw) = true)) _ = _›
    obtain ⟨h3, hw3⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((_ && citation.offers.contains _ = true))) _ = _›
    obtain ⟨h4, hw4⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((remaining != 0) = true)) _ = _›
    obtain ⟨h5, hw5⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((_ == r.evidence.outputPath) = true)) _ = _›
    simp only [OptionT.lift_some_iff, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at *
    obtain ⟨hcit_ok, hwcit⟩ := IO.ofExcept_ok
      ‹IO.ofExcept (NamedQueue.citedReport run grant.authority grant.operation grant.assignment _) _ = _›
    subst hw1; subst hw2; subst hwcit; subst hw3; subst hw4; subst hw5
    rcases h3 with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hcr⟩, hcg⟩, _⟩, _⟩, _⟩
    exact ⟨_, _, _, _, _, _, _, _, _, ‹registration _ _ _ _ = _›,
      ‹NamedDelivery.SQLite.Registration.read _ _ _ _ _ _ _ _ _ _ _ _ _ = _›, h2, hcit_ok,
      hcr, hcg, ‹IO.monoMsNow _ = _›, Nat.pos_of_ne_zero h4, ‹cap.reader _ _ _ = _›, h5, trivial⟩
  · exfalso; exact OptionT.fail_EIO_some_absurd ‹_›

end Hydra.Web.Jobsets.NamedPublication
