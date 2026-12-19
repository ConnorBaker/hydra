module

public import HydraPlanning.PhaseTelemetry.Advice
public import HydraPlanningFiles.RecordingForecast
import all HydraPlanning.RecordingForecast
import all HydraMetering.PhaseRecording
import all HydraMetering.PhaseProfile
import all HydraPlanningFiles.RecordingForecast
import all HydraPlanning.PhaseTelemetry.Advice
import all HydraPlanning.PhaseTelemetry.Projection
import HydraPlacement.CommonDimensions

/-! Correspondence between a decoded history and advisory placement charges.
The policy counts citations, including duplicates, independent of file order.
It trusts attribution, timestamps and the selected measurements. A different
provider can supply a comparable domain. One execution can appear under
different citations, including citations for different workers. The checks
do not authenticate the records or establish their availability at the cut. -/

namespace Hydra.Usage.PhaseRecording

variable {s : Selection} {h k : Array Recording} {cut : Nat} {r : Recording}

/-- A unique citation in the supplied history is necessary before checking
the selected occurrence. A second candidate cannot be filtered out by age,
worker, kind or execution to restore uniqueness. -/
public theorem select_ok_iff :
    s.select h cut = .ok r ↔
    h.filter (·.profile.citation == s.profile) = #[r] ∧ s.check r cut = .ok () := by
  unfold Selection.select
  generalize h.filter _ = a
  rcases a with ⟨_ | ⟨a, _ | ⟨b, xs⟩⟩⟩
  · exact iff_of_false (by intro h; cases h) (by simp)
  · change (s.check a cut >>= fun _ => pure a) = .ok r ↔ _
    cases e : s.check a cut <;> simp [bind, Except.bind, pure, Except.pure] <;> grind
  · exact iff_of_false (by intro h; cases h) (by simp)

/-- Reordering decoded records preserves both selection and its failure reason. -/
public theorem select_perm (s : Selection) (cut : Nat) (perm : h.toList.Perm k.toList) :
    s.select h cut = s.select k cut := by
  have matched := perm.filter (fun x => x.profile.citation == s.profile)
  rw [← Array.toList_filter, ← Array.toList_filter] at matched
  unfold Selection.select
  generalize h.filter _ = a at matched ⊢
  generalize k.filter _ = b at matched ⊢
  rcases a with ⟨_ | ⟨a, _ | ⟨a', as⟩⟩⟩
  · have empty := matched.symm.eq_nil
    rw [show b = #[] from Array.toList_inj.mp empty]
  · have single : b.toList = [a] := matched.symm.eq_singleton
    rw [show b = #[a] from Array.toList_inj.mp single]
  · have n := matched.length_eq
    rcases b with ⟨_ | ⟨b, _ | ⟨b', bs⟩⟩⟩ <;> first | rfl | simp at n

end Hydra.Usage.PhaseRecording

namespace Hydra.Scheduler.RecordingForecast
open Hydra.Usage.PhaseRecording
variable {cfg : Config} {h k : Array Recording} {acq : Nat} {out : Report}

/-- At fixed acquisition time, reordering the history preserves the whole
report, including diagnostics. The configured offers retain their order. -/
public theorem project_perm (perm : h.toList.Perm k.toList) :
    project cfg h acq = project cfg k acq := by
  simp only [project, fun s cut => select_perm s cut perm]

private theorem bind_ok {α β} {x : Except String α} {f : α → Except String β} {y : β}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp_all [bind, Except.bind]

-- Keep a reversed prefix for the selection pass. The final charge pass
-- can stop when its parallel stream ends, so also check early returns.
private theorem loop_inv {α β} {xs : Array α} {z b : β}
    {f : α → β → Except String (ForInStep β)} (P : List α → β → Prop)
    (init : P [] z)
    (step : ∀ x ∈ xs, ∀ u v past, f x u = .ok v → P past u →
      match v with
      | .yield w => P (x :: past) w
      | .done w => P xs.toList.reverse w)
    (ok : forIn xs z f = .ok b) : P xs.toList.reverse b := by
  rw [← Array.forIn_toList] at ok
  suffices go : ∀ l : List α, ∀ u past, l.reverse ++ past = xs.toList.reverse →
      P past u → forIn l u f = .ok b → P xs.toList.reverse b by
    exact go _ z [] (by simp) init ok
  intro l
  induction l with
  | nil =>
    intro u past order prior ret
    cases ret
    simpa [← order] using prior
  | cons x xs ih =>
    intro u past order prior ret
    rw [List.forIn_cons] at ret
    obtain ⟨v, one, rest⟩ := bind_ok ret
    have next := step x (by
      rw [← Array.mem_toList_iff, ← List.mem_reverse, ← order]
      simp) u v past one prior
    cases v with
    | yield w => exact ih w (x :: past) (by simpa using order) next rest
    | done w => cases rest; exact next

private def Missing (rows : Array CommonDimensions.Row) :=
  ∃ row ∈ rows, ∀ i : Nat, row[i]?.join = none

private theorem missing_push {rows : Array CommonDimensions.Row} {r : CommonDimensions.Row}
    (bad : Missing rows) : Missing (rows.push r) := by
  obtain ⟨row, mem, gap⟩ := bad
  exact ⟨row, Array.mem_push.mpr (.inl mem), gap⟩

private theorem missing_keep {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {rows : Array CommonDimensions.Row} (bad : Missing rows)
    (dims : Array (CommonDimensions.Dimension α)) (workers : Array String) :
    CommonDimensions.keep workers dims rows = #[] := by
  obtain ⟨row, mem, gap⟩ := bad
  apply Array.eq_empty_iff_forall_not_mem.mpr
  intro i kept
  obtain ⟨_, _, _, _, ⟨_, all⟩, _⟩ := (CommonDimensions.mem_keep_iff ..).mp kept
  obtain ⟨n, found⟩ := all row mem
  simpa [found] using gap i

/-- One failed selection among the configured offers leaves no comparable
dimension. A returned report can retain observations and issues but carries
neither advisory resources nor charge vectors. -/
public theorem project_missing {offer : Offer} {reason : String}
    (member : offer ∈ cfg.offers) (failed : offer.selection.select h cfg.cutMs = .error reason)
    (done : project cfg h acq = .ok out) :
    out.report.resources = #[] ∧ out.report.offers = #[] := by
  unfold project at done
  obtain ⟨_, _, loop⟩ := bind_ok done
  obtain ⟨rows, filled, finish⟩ := bind_ok loop
  have bad : Missing rows.1 := by
    suffices all : offer ∈ cfg.offers.toList.reverse → Missing rows.1 from all (by simpa)
    refine loop_inv (fun past z => offer ∈ past → Missing z.1) (by simp) ?_ filled
    intro x _ u v past one prior
    dsimp only at one
    cases selected : x.selection.select h cfg.cutMs with
    | error msg =>
      rw [selected] at one
      cases one
      refine fun _ => ⟨_, Array.mem_push.mpr (.inr rfl), ?_⟩
      intro i
      simp [Array.getElem?_replicate]
      split <;> rfl
    | ok found =>
      rw [selected] at one
      obtain ⟨_, _, one⟩ := bind_ok one
      split at one <;> obtain ⟨_, _, last⟩ := bind_ok one <;> cases last
      all_goals
        refine fun present => missing_push (prior ?_)
        rcases List.mem_cons.mp present with rfl | mem
        · rw [failed] at selected; contradiction
        · exact mem
  obtain ⟨base, filledBase, final⟩ := bind_ok finish
  have empty : base.2 = #[] := by
    refine loop_inv (fun _ z => z.2 = #[]) rfl ?_ filledBase
    rintro ⟨col, i⟩ _ u v past one prior
    simp [missing_keep bad] at one
    cases one
    exact prior
  simp only [missing_keep bad] at final
  cases final
  exact ⟨empty, rfl⟩

/-- Even an arbitrary planner reply cannot change a valid incumbent when
one configured selection fails. The comparison is unavailable. -/
public theorem rejected_preserves_incumbent {offer : Offer} {reason : String}
    (member : offer ∈ cfg.offers) (failed : offer.selection.select h cfg.cutMs = .error reason)
    (done : project cfg h acq = .ok out) (snapshot : Snapshot) (incumbent : Snapshot.Plan)
    (now : Option Nat) (valid : snapshot.validate incumbent = .ok ()) :
    ∃ comparison,
      PhaseAdvice.prepare snapshot incumbent (out.report.forecast snapshot.id now) = .ok comparison ∧
      comparison.projection = none ∧
      ∀ reply, PhaseAdvice.finishObserved comparison reply = (incumbent, .unavailable) := by
  apply PhaseAdvice.prepare_empty_dimensions snapshot incumbent _ valid
  have empty := (project_missing member failed done).1
  simp [PhaseTelemetry.Report.forecast, empty]
  split <;> rfl

/-- A returned charge requires each configured selection to have a unique
validated recording matching the requested occurrence and work. Age is
checked at the planning cut, independently of any guard on forecast use. -/
public theorem charge_requires_selection {id : String} {now : Option Nat}
    {req : Snapshot.Request} {alt : Snapshot.Alternative} {charge : Array Nat}
    (done : project cfg h acq = .ok out)
    (positive : (out.report.forecast id now).charge req alt = some charge)
    {offer : Offer} (member : offer ∈ cfg.offers) :
    ∃ r : Recording, h.filter (·.profile.citation == offer.selection.profile) = #[r] ∧
      r.validate = .ok () ∧ r.profile.citation = offer.selection.profile ∧
      r.profile.execution = offer.selection.execution ∧
      r.profile.citation.worker = offer.selection.worker ∧
      r.profile.citation.key = offer.selection.workKey ∧ r.profile.kind = offer.selection.kind ∧
      r.reference = offer.selection.reference ∧ r.profile.citation.recordedAtMs ≤ cfg.cutMs ∧
      cfg.cutMs ≤ r.profile.citation.recordedAtMs + offer.selection.maxAgeMs := by
  cases found : offer.selection.select h cfg.cutMs with
  | ok r =>
    obtain ⟨one, check⟩ := select_ok_iff.mp found
    exact ⟨r, one, (Selection.check_ok_iff ..).mp check⟩
  | error reason =>
    have empty := (project_missing member found done).2
    unfold PhaseTelemetry.Report.forecast at positive
    split at positive <;> simp [empty] at positive

/-- Appending any second copy of the chosen citation makes selection
ambiguous, even if its payload or execution identity differs. -/
public theorem duplicate_rejected {s : Selection} {cut : Nat} {r : Recording}
    (chosen : s.select h cut = .ok r) (other : Recording)
    (same : other.profile.citation = s.profile) :
    s.select (h.push other) cut = .error "recording citation ambiguous" := by
  have one := (select_ok_iff.mp chosen).1
  unfold Selection.select
  rw [Array.filter_push, one, same, beq_self_eq_true, ite_eq_left rfl]
  rfl

private def Source (cfg : Config) (row : PhaseTelemetry.Charges) : Prop :=
  ∃ o ∈ cfg.offers, o.request = row.request ∧ o.alternative = row.alternative ∧
    o.selection.worker = row.machine ∧ o.selection.kind = row.kind

private theorem source_of_member (done : project cfg h acq = .ok out) :
    ∀ row ∈ out.report.offers, Source cfg row := by
  unfold project at done
  obtain ⟨_, _, loop⟩ := bind_ok done
  obtain ⟨_, _, finish⟩ := bind_ok loop
  obtain ⟨_, _, final⟩ := bind_ok finish
  dsimp only at final
  split at final
  · cases final
    simp
  · obtain ⟨_, complete, ret⟩ := bind_ok final
    cases ret
    refine loop_inv (fun _ z => ∀ row ∈ z.1, Source cfg row) (by simp) ?_ complete
    intro x present u v past one prior
    split at one
    · cases one; exact prior
    · split at one
      · cases one
        intro row mem
        rcases Array.mem_push.mp mem with kept | rfl
        · exact prior _ kept
        · exact ⟨x, present, rfl, rfl, rfl, rfl⟩
      · cases one

/-- A returned charge has a configured source with the requested job,
alternative, worker and work kind. Combine with charge_requires_selection
for its recording. The measurement and extrapolation remain advisory. -/
public theorem charge_matches_offer {id : String} {now : Option Nat}
    {req : Snapshot.Request} {alt : Snapshot.Alternative} {charge : Array Nat}
    (done : project cfg h acq = .ok out)
    (positive : (out.report.forecast id now).charge req alt = some charge) :
    ∃ o ∈ cfg.offers, o.request = req.id ∧ o.alternative = alt.id ∧
      o.selection.worker = alt.machine ∧ o.selection.kind =
        match req.kind with | .evaluation => .evaluation | .realization => .realization := by
  unfold PhaseTelemetry.Report.forecast at positive
  split at positive
  · cases positive
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at positive
  obtain ⟨row, found, _⟩ := positive
  have matchRow := Array.find?_some found
  simp only [Bool.and_eq_true, beq_iff_eq] at matchRow
  obtain ⟨o, mem, reqEq, altEq, workerEq, kindEq⟩ := source_of_member done _ (Array.mem_of_find?_eq_some found)
  have same_kind (a b : Hydra.Usage.PhaseProfile.Kind) : (a == b) = true → a = b := by
    cases a <;> cases b <;> decide
  exact ⟨o, mem, reqEq.trans matchRow.1.1.1, altEq.trans matchRow.1.1.2,
    workerEq.trans matchRow.1.2, kindEq.trans (same_kind _ _ matchRow.2)⟩

end Hydra.Scheduler.RecordingForecast
