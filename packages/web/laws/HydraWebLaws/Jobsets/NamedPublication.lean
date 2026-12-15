import HydraWeb.Jobsets.NamedPublication
import HydraFoundation.EST
import Batteries.Tactic.OpenPrivate

namespace Hydra.Web.Jobsets.NamedPublication

open Hydra.Controller Hydra.Completion
open private observe registration from HydraWeb.Jobsets.NamedPublication
local notation "World" => ST.Internal.Void IO.RealWorld

/-- A successful optional observation consults the registration and original
checkpoint in order, then requests this exact winner at the configured
receiver. Faithful protected storage and reader interpretation are separate. -/
theorem read_confirmed {cap : Capability} {sqlite db : System.FilePath} {cfg : NamedQueue.Config}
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
  have ok : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s =
      .ok (some pub) t := by
    change ST.bind (EIO.toBaseIO _) (fun x => pure x.toOption.join) s = _ at success
    unfold ST.bind EIO.toBaseIO at success
    cases h : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s with
    | error => rw [h] at success; cases success
    | ok value _ => rw [h] at success; cases value <;> cases success; rfl
  have success := ok
  unfold observe at success
  split at success <;> try cases success
  obtain ⟨raw, a, read, success⟩ := Hydra.EST.bind_ok.mp success
  obtain ⟨⟨citation, evidence, reg⟩, b, matched, success⟩ := Hydra.EST.bind_ok.mp success
  dsimp only at success
  split at success <;> try cases success
  rename_i same
  obtain ⟨⟨drv, outputs⟩, _, cited, success⟩ := Hydra.EST.bind_ok.mp success
  split at success <;> try cases success
  rename_i checked
  obtain ⟨clock, c, tick, success⟩ := Hydra.EST.bind_ok.mp success
  split at success <;> try cases success
  rename_i timeLeft
  obtain ⟨answer, _, got, success⟩ := Hydra.EST.bind_ok.mp success
  cases answer <;> try cases success
  rename_i root
  dsimp only at success
  split at success <;> cases success

  have lifted {α : Type} {read : BaseIO α} {val : α} {u v : World}
      (ok : (liftM read : IO α) u = .ok val v) : read u = ⟨val, v⟩ := by
    change EST.Out.ok (read u).val (read u).state = _ at ok
    cases ok
    rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, request⟩, generation⟩, _⟩, _⟩, _⟩ := checked
  have unpack {α : Type} {x : Except String α} {v : α} {a b : World}
      (h : IO.ofExcept x a = .ok v b) : x = .ok v ∧ a = b := by
    cases x <;> cases h
    exact ⟨rfl, rfl⟩
  obtain ⟨citationOk, rfl⟩ := unpack cited
  exact ⟨_, _, _, _, _, _, c, clock, root, read, matched, same, citationOk,
    request, generation, lifted tick, Nat.pos_of_ne_zero (by simpa using timeLeft),
    lifted got, eq_of_beq (by assumption), rfl⟩

end Hydra.Web.Jobsets.NamedPublication
