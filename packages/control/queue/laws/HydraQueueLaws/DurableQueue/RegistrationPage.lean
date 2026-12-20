module

public import HydraQueue.DurableQueue.RegistrationPage
public import HydraAdmission.LiveAdmission
public import HydraQueue.DurableQueue.Cursor
public import HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraQueue.DurableQueue.RequestRange
public import Lean.Data.Json
public import HydraFoundationProof.WP
import all HydraQueue.DurableQueue.RegistrationPage
public import HydraAdmissionLaws.LiveAdmission

namespace Hydra.Controller.DurableQueue

open Lean (FromJson Json ToJson fromJson? toJson)
open Hydra.WP Std.WP

local notation "Work" => LiveAdmission.Work UInt64 UInt64 String

/-- An unfinished turn reads the exact saved suffix, with no fresh
high-water observation. An absent suffix cannot silently wrap. -/
public theorem RegistrationSource.retained {source : RegistrationSource} {previous retained cut work u v}
    (keep : freshCut previous retained = false)
    (ok : source.turn previous retained u = .ok (cut, work) v) :
    cut = retained ∧ source.readPage previous retained u = .ok work v ∧ work.isEmpty = false := by
  have h := keep
  simp [freshCut] at h
  unfold turn at ok
  simp only [keep, Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨_, _, init, ok⟩ := EIO.bind_ok ok
  rw [EIO.pure_eq] at init
  cases init
  simp [registrationBounds, keep, h.1, h.2] at ok
  split at ok
  · exact False.elim ((by rw [EIO.bind_throw_eq] at ok; cases ok))
  obtain ⟨_, _, read, ok⟩ := EIO.bind_ok ok
  split at ok
  · exact False.elim ((by rw [EIO.map_of_error _ (EIO.throw_eq _ _)] at ok; cases ok))
  rw [EIO.pure_eq] at ok
  cases ok
  exact ⟨rfl, read, by grind⟩

/-- A new turn reads the source's high-water mark before the page.
Legacy anchors still use the original scheduler bounds. -/
public theorem RegistrationSource.fresh {source : RegistrationSource} {previous retained cut work u v}
    (refresh : freshCut previous retained = true)
    (ok : source.turn previous retained u = .ok (cut, work) v) :
    ∃ high a, source.latest u = .ok high a ∧ high ≠ some 0 ∧ cut = high.getD 0 ∧
      (if cut == 0 then pure #[] else
        source.readPage (registrationBounds previous retained cut).1 cut) a = .ok work v := by
  unfold turn at ok
  simp only [refresh, ↓reduceIte] at ok
  obtain ⟨high, a, latest, ok⟩ := EIO.bind_ok ok
  split at ok
  · exact False.elim ((by rw [EIO.bind_throw_eq] at ok; cases ok))
  rename_i positive
  obtain ⟨_, _, returned, ok⟩ := EIO.bind_ok ok
  rw [EIO.pure_eq] at returned
  cases returned
  simp only [registrationBounds, refresh, ↓reduceIte] at ok
  split at ok
  · exact False.elim ((by rw [EIO.bind_throw_eq] at ok; cases ok))
  generalize anchor : (if (previous == retained || previous == high.getD 0) = true then 0 else previous) = low at ok
  split at ok <;> rename_i branch
  all_goals
    obtain ⟨_, _, read, ok⟩ := EIO.bind_ok ok
    split at ok
    · exact False.elim ((by rw [EIO.bind_throw_eq] at ok; cases ok))
    rw [EIO.pure_eq] at ok
    cases ok
    refine ⟨high, a, latest, by simpa using positive, rfl, ?_⟩
    simp_all only [registrationBounds, Bool.false_eq_true, ↓reduceIte]

/-- Exactly the provider rows in the retained interval survive, in their
original order. Missing or invented provider rows require separate evidence. -/
public theorem boundedRegistrations_exact {α : Type} {key : α → UInt64} {minimum maximum after through}
    {limit : Nat} {rows kept : Array α}
    (ok : boundedRegistrations key minimum maximum after through limit rows = .ok kept) :
    kept.size ≤ limit ∧ limit ≤ 256 ∧ minimum ≤ through ∧ through ≤ maximum ∧
    rows.toList.IsChain (fun a b => key a < key b) ∧
    kept = rows.filter (fun row => key row ≤ through) ∧
    ∀ row, row ∈ kept ↔ row ∈ rows ∧ minimum ≤ key row ∧ after < key row ∧ key row ≤ through := by
  unfold boundedRegistrations at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  split at ok
  · rename_i h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, maxLimit⟩, width⟩, _⟩, _⟩, low⟩, high⟩, valid⟩, ordered⟩ := h
    cases ok
    refine ⟨Nat.le_trans Array.size_filter_le width, maxLimit, low, high, ordered, rfl, ?_⟩
    intro row
    rw [Array.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨member, upper⟩
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
      have accepted := Array.all_eq_true.mp valid i hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
      exact ⟨member, accepted.1.1, accepted.2, upper⟩
    · rintro ⟨member, _, _, upper⟩
      exact ⟨member, upper⟩
  · contradiction

end Hydra.Controller.DurableQueue
