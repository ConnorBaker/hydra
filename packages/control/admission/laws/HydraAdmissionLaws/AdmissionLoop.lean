module

public import HydraAdmission.AdmissionLoop
public import HydraAdmission.PreparedGrant
public import Std.Data.HashSet.Lemmas
public import HydraFoundationProof.WP
import all HydraAdmission.AdmissionLoop
public import HydraAdmissionLaws.PreparedGrant

namespace Hydra.Controller.AdmissionLoop

open Hydra.Completion (Key ReservedStore)

open Hydra.Controller.GrantProposalJournal (Journal)

open Hydra.GrantProposal (Call)

open Hydra.WP Std.WP

variable {OperationId Claimant Descriptor Decision Read : Type}

/-- Every entry in a completed inventory sweep has an observation of its
actual recovery, even if a journal or authority call returned an error. -/
public theorem recoverPending_covers [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {journal : Journal OperationId Claimant Descriptor}
    {authority : ReservedStore OperationId Claimant Descriptor Decision Read}
    {authorize : Authorize OperationId Claimant Descriptor}
    {pending : Array (Call OperationId Claimant Descriptor)} {s observations t}
    (run : recoverPending journal authority authorize pending s = ⟨(false, observations), t⟩) :
    ∀ call ∈ pending, ∃ receipt a b,
      PreparedGrant.recoverReceipt journal authority call a = ⟨receipt, b⟩ ∧
      Observation.recovered call receipt ∈ observations := by
  unfold recoverPending at run
  rw [← Array.forIn_toList] at run
  simp only [← Array.mem_toList_iff (xs := pending)]
  generalize pending.toList = calls at *
  generalize (#[] : Array (Observation OperationId Claimant Descriptor)) = log at run
  let covered := fun c => ∃ r a b, PreparedGrant.recoverReceipt journal authority c a = ⟨r, b⟩ ∧
    Observation.recovered c r ∈ observations
  suffices (∀ event ∈ log, event ∈ observations) ∧ ∀ c ∈ calls, covered c from this.2
  induction calls generalizing s log with
  | nil =>
    simp only [List.forIn_nil, BaseIO.bind_eq, BaseIO.pure_eq] at run
    cases run
    simp
  | cons call calls ih =>
    simp only [BaseIO.bind_eq] at ih
    by_cases stop : (IO.checkCanceled s).val = true
    · simp [List.forIn_cons, BaseIO.bind_eq, BaseIO.pure_eq, stop] at run
    simp only [List.forIn_cons, BaseIO.bind_eq, stop, Bool.false_eq_true, ↓reduceIte] at run
    generalize read : PreparedGrant.recoverReceipt journal authority call (IO.checkCanceled s).state =
      receipt at run
    rcases receipt with ⟨receipt, v⟩
    have finish (next : Array (Observation OperationId Claimant Descriptor))
        (keep : ∀ event ∈ log.push (.recovered call receipt), event ∈ next)
        (rest : (∀ event ∈ next, event ∈ observations) ∧ ∀ c ∈ calls, covered c) :
        (∀ event ∈ log, event ∈ observations) ∧ ∀ c ∈ call :: calls, covered c := by
      rw [List.forall_mem_cons]
      exact ⟨fun e h => rest.1 _ (keep _ (Array.mem_push_of_mem _ h)),
        ⟨_, _, _, read, rest.1 _ (keep _ (by simp))⟩, rest.2⟩
    -- Only an empty lookup can append another observation before the tail.
    rcases receipt with _ | _ | _ | _ | ⟨(_ | (_ | _)), (_ | _)⟩
    all_goals try
      simp only [BaseIO.pure_eq] at run
      exact finish _ (fun _ h => h) (ih _ run)
    by_cases cancel : (IO.checkCanceled v).val = true
    · simp [BaseIO.bind_eq, BaseIO.pure_eq, cancel] at run
    simp only [BaseIO.bind_eq, BaseIO.pure_eq, cancel, Bool.false_eq_true, ↓reduceIte] at run
    exact finish _ (fun _ h => Array.mem_push_of_mem _ h) (ih _ run)

private theorem recorded {α : Type} {x : IO α} {a : α} {s t : World}
    (ok : x s = .ok a t) : x.toBaseIO s = ⟨.ok a, t⟩ :=
  EIO.toBaseIO_eq_ok.mpr ok

private theorem emptyInsert (key : UInt64 × UInt64) :
    (∅ : Std.HashSet (UInt64 × UInt64)).containsThenInsert key =
      (false, (∅ : Std.HashSet (UInt64 × UInt64)).insert key) :=
  Prod.ext (Std.HashSet.containsThenInsert_fst.trans Std.HashSet.contains_empty)
    Std.HashSet.containsThenInsert_snd

/-- Two singleton planning replies on an uninterrupted pass. After an
authorization error the second read excludes exactly the uncertain
generation. For a second authorization that runs the action and returns
its result, the log retains both the error and the actual preparation result.
The failed callback may have changed the world before the second read. -/
public theorem after_authorization_error
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {journal : Journal OperationId Claimant Descriptor}
    {authority : ReservedStore OperationId Claimant Descriptor Decision Read}
    {planning : IO (PlanningPass OperationId Claimant Descriptor)}
    {authorize : Authorize OperationId Claimant Descriptor}
    {pass : PlanningPass OperationId Claimant Descriptor}
    {first other : Call OperationId Claimant Descriptor}
    {cause : IO.Error}
    {s a b c d e f g h i j k u : World}
    (beginPass : IO.checkCanceled s = ⟨false, a⟩)
    (empty : journal.pending a = .ok #[] b)
    (ready : IO.checkCanceled b = ⟨false, c⟩)
    (plan : planning c = .ok pass d) (budget : 2 ≤ pass.batches)
    (start : IO.checkCanceled d = ⟨false, e⟩)
    (initial : pass.candidates 0 (fun _ => false) #[] e = .ok #[first] f)
    (tryFirst : IO.checkCanceled f = ⟨false, g⟩)
    (failed : authorize first (PreparedGrant.run journal authority first) g = .error cause h)
    (again : IO.checkCanceled h = ⟨false, i⟩)
    (fresh : pass.candidates 1 (fun key =>
        (first.key.request, first.key.generation) == (key.request, key.generation)) #[] i =
      .ok #[other] j)
    (different : (first.key.request, first.key.generation) ≠ (other.key.request, other.key.generation))
    (tryOther : IO.checkCanceled j = ⟨false, k⟩)
    (allow : ∀ action, authorize other action k = .ok (some (action u).val) (action u).state) :
    let sent := PreparedGrant.run journal authority other u
    reconcilePass journal authority planning authorize s =
      ⟨#[.authorizationFailed first cause, .submission other sent.val], sent.state⟩ := by
  have sent := allow (PreparedGrant.run journal authority other)
  have count : ([:pass.batches] : Std.Legacy.Range).size = pass.batches := by
    simp [Std.Legacy.Range.size]
  obtain ⟨n, size⟩ := Nat.exists_eq_add_of_le budget
  rw [Nat.add_comm] at size
  have miss : (authorize first (PreparedGrant.run journal authority first)).toBaseIO g =
      ⟨.error cause, h⟩ := EIO.toBaseIO_eq_error.mpr failed
  simp only [reconcilePass, BaseIO.bind_eq, beginPass, Bool.false_eq_true, ↓reduceIte,
    recorded empty, BaseIO.pure_eq, Array.foldl_empty, recoverPending, ← Array.forIn_toList,
    List.forIn_nil, Array.toList_empty, ready, recorded plan,
    Std.Legacy.Range.forIn_eq_forIn_range', count.trans size, List.range'_succ,
    List.forIn_cons, start, Std.HashSet.contains_empty, Bool.or_false, recorded initial,
    tryFirst, emptyInsert, Array.contains_empty, submit, miss, again,
    Std.HashSet.contains_insert, generation, Bool.false_or, recorded fresh, tryOther,
    beq_eq_false_iff_ne.mpr different, recorded sent]
  rfl

end Hydra.Controller.AdmissionLoop
