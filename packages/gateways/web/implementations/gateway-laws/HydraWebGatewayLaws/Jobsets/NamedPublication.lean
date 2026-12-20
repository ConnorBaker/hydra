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
  have ok : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s =
      .ok (some pub) t := by
    open Hydra.WP Std.WP in
    have base_bind {α β : Type} {x : BaseIO α} {f : α → BaseIO β} {a : α} {b : β} {s₀ u₀ t₀ : World}
        (hx : x s₀ = .mk a u₀) (hf : f a u₀ = .mk b t₀) : (x >>= f) s₀ = .mk b t₀ := by
      generalize hk : f = k
      apply Triple.BaseIO_of
      set_option experimental.vcgen true in vcgen
      · rename_i a' u' h1 b' t' h2
        rw [hx] at h1; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h1
        rw [← hk, hf] at h2; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h2; rfl
      · rename_i a' u' h1 b' t' h2
        rw [hx] at h1; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h1
        rw [← hk, hf] at h2; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h2; rfl
    change ((fun e : Except IO.Error (Option Jobset.Publication) => e.toOption.join) <$>
      (observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline).toBaseIO) s = ⟨some pub, t⟩ at success
    have base_pure {α : Type} (a : α) (u₀ : World) : (pure a : BaseIO α) u₀ = ⟨a, u₀⟩ :=
      Triple.BaseIO_of (by set_option experimental.vcgen true in vcgen)
    rw [map_eq_pure_bind] at success
    cases hobs : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s with
    | error e u =>
      rw [base_bind (EIO.toBaseIO_eq_error.mpr hobs) (base_pure none u)] at success
      cases success
    | ok v u =>
      rw [base_bind (EIO.toBaseIO_eq_ok.mpr hobs) (base_pure v u)] at success
      cases v <;> cases success
      rfl
  have success := ok
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : World}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  have pure_ok_iff {α : Type} (a b : α) (u v : World) :
      (pure a : IO α) u = .ok b v ↔ a = b ∧ u = v := by
    constructor
    · intro h
      open Hydra.WP Std.WP in set_option experimental.vcgen true in
      apply Triple.of_ok h; vcgen <;> subst_vars <;> rfl
    · rintro ⟨rfl, rfl⟩
      open Hydra.WP Std.WP in set_option experimental.vcgen true in
      exact Triple.ok_of (by vcgen)
  have throw_ok_false {α : Type} (e : IO.Error) (b : α) (u v : World) :
      (throw e : IO α) u = .ok b v → False := by
    intro h
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok h; vcgen
  unfold observe at success
  obtain ⟨⟨⟩, _, h1, success⟩ := Hydra.WP.OptionT.bind_some success
  obtain ⟨_, rfl⟩ := Hydra.WP.OptionT.guard_some h1
  obtain ⟨raw, a, hread, success⟩ := Hydra.WP.OptionT.bind_some success
  have read := Hydra.WP.OptionT.lift_some hread
  obtain ⟨⟨citation, evidence, reg⟩, b, hmatched, success⟩ := Hydra.WP.OptionT.bind_some success
  have matched := Hydra.WP.OptionT.lift_some hmatched
  obtain ⟨⟨⟩, _, hsame, success⟩ := Hydra.WP.OptionT.bind_some success
  obtain ⟨same, rfl⟩ := Hydra.WP.OptionT.guard_some hsame
  obtain ⟨⟨drv, outputs⟩, _, hcited, success⟩ := Hydra.WP.OptionT.bind_some success
  have cited := Hydra.WP.OptionT.lift_some hcited
  obtain ⟨⟨⟩, _, hchecked, success⟩ := Hydra.WP.OptionT.bind_some success
  obtain ⟨checked, rfl⟩ := Hydra.WP.OptionT.guard_some hchecked
  obtain ⟨clock, c, htick, success⟩ := Hydra.WP.OptionT.bind_some success
  have tick := Hydra.WP.OptionT.lift_some htick
  obtain ⟨⟨⟩, _, htime, success⟩ := Hydra.WP.OptionT.bind_some success
  obtain ⟨timeLeft, rfl⟩ := Hydra.WP.OptionT.guard_some htime
  obtain ⟨answer, _, hgot, success⟩ := Hydra.WP.OptionT.bind_some success
  have got := Hydra.WP.OptionT.lift_some hgot
  have lifted {α : Type} {read : BaseIO α} {val : α} {u v : World}
      (ok : (liftM read : IO α) u = .ok val v) : read u = ⟨val, v⟩ := by
    open Hydra.WP Std.WP in
    apply Triple.of_ok ok
    refine Triple.intro fun s hs => ?_
    subst hs
    have hwp := (Spec.lift_BaseIO_EIO (ε := IO.Error) read
      (fun r w => r = val → w = v → read s = ⟨val, v⟩) (fun _ _ => True)).le_wp s
    rw [BaseIO.wp_apply_eq] at hwp
    apply hwp
    cases hx : read s with
    | mk a' v' => rintro h1 h2; simp [h1, h2]
  cases answer with
  | observed root =>
    obtain ⟨⟨⟩, _, hhpath, success⟩ := Hydra.WP.OptionT.bind_some success
    obtain ⟨hpath, rfl⟩ := Hydra.WP.OptionT.guard_some hhpath
    obtain ⟨hok, rfl⟩ := (pure_ok_iff ..).mp success
    cases hok
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, request⟩, generation⟩, _⟩, _⟩, _⟩ := checked
    have unpack {α : Type} {x : Except String α} {v : α} {a b : World}
        (h : IO.ofExcept x a = .ok v b) : x = .ok v ∧ a = b := by
      cases x with
      | error =>
        exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in
        apply Triple.of_ok h; vcgen; simp_all
      | ok val' =>
        have hok : val' = v ∧ a = b := by
          open Hydra.WP Std.WP in set_option experimental.vcgen true in
          apply Triple.of_ok h; vcgen <;> simp_all
        obtain ⟨rfl, rfl⟩ := hok
        exact ⟨rfl, rfl⟩
    obtain ⟨citationOk, rfl⟩ := unpack cited
    exact ⟨_, _, _, _, _, _, c, clock, root, read, matched, same, citationOk,
      request, generation, lifted tick, Nat.pos_of_ne_zero (by simpa [bne_iff_ne] using timeLeft),
      lifted got, eq_of_beq hpath, rfl⟩
  | _ =>
    change (OptionT.fail : OptionT IO Jobset.Publication).run _ = _ at success
    cases (pure_ok_iff ..).mp success |>.1

end Hydra.Web.Jobsets.NamedPublication
