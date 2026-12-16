module

public import HydraAuthority.GrantProposal
public import HydraCompletionApi.Reserved
public import HydraQueue.DurableQueue.Cursor
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue.HeldRound

open Hydra.Completion

/-- The scheduler's consideration range and roster. A roster determines
which consumers share a cursor. It does not filter returned grants. -/
public inductive Role where
  /-- Evaluation requests from zero through the given maximum, by authority and claimant. -/
  | evaluation (maximum : UInt64) (roster : Array (String × String))
  /-- Realization requests in the inclusive range, by claimant. -/
  | realization (minimum maximum : UInt64) (claimants : Array UInt64)

public def Role.first : Role → UInt64
  | .evaluation .. => 0
  | .realization first .. => first

public def Role.last : Role → UInt64
  | .evaluation last _ | .realization _ last _ => last

private def Role.name : Role → String
  | .evaluation .. => "evaluation"
  | .realization .. => "realization"

/-- A wake observation for this role and ledger. The original comparison
and its assignment travel together. Dispatch still needs authorization. -/
public structure Grant (role : Role) (pin : LedgerLineage) where
  /-- The full request, operation and comparison inputs. -/
  call : Hydra.GrantProposal.Call UInt64 UInt64 String
  /-- The assignment retained by that exact comparison. -/
  assignment : Authorized.Assignment

variable {role : Role} {pin : LedgerLineage}

/-- Read one page at the saved revision. The provider owns the opaque
marker, fixed upper bound, wrap policy and compare-and-set. -/
public structure Source (role : Role) (pin : LedgerLineage) where
  /-- Observe the cursor and its revision-specific advance operation. -/
  observe : IO WindowCursor
  /-- Read from the observed marker, returning the next marker when available. -/
  read : Option String → IO (Array (Grant role pin) × Option String)

/-- Start every visit before joining. An unavailable worker does not
prevent another grant on this page from being considered. -/
public def consider (visit : Grant role pin → IO Unit) (rows : Array (Grant role pin)) : IO Bool := do
  let tasks ← rows.mapM fun row => IO.asTask (prio := .dedicated) (visit row)
  let mut failed := false
  for (row, task) in rows.zip tasks do
    if let .error cause ← IO.wait task then
      failed := true
      let key := row.call.key
      let anchor := s!"{key.request}:{key.generation}:{row.call.operation}"
      IO.eprintln s!"hydra-scheduler: held {role.name} {anchor}: {cause}"
  return failed

/-- Recheck any additional role-specific binding after all joins, before
attempting to save the marker. Report a one-shot failure after that attempt. -/
public def run (source : Source role pin) (visit : Grant role pin → IO Unit)
    (verify : IO Unit) (once : Bool) : IO Unit :=
  WindowCursor.withPage source.observe source.read fun rows finish => do
    let failed ← consider visit rows
    verify
    finish do
      if failed && once then
        throw (IO.userError s!"the {role.name} pass had unavailable observations")

private theorem io_bind_apply (x : IO α) (f : α → IO β) (s : ST.Internal.Void IO.RealWorld) :
    (x >>= f) s = match x s with
      | .ok a u => f a u
      | .error e u => .error e u := by
  have h := EST.bind_apply x f s
  cases result : x s <;> rw [result] at h <;> exact h

private theorem discard_bool (x : IO Bool) : discard x = (x >>= fun _ => pure ()) := rfl

/-- Once all visits have joined on a page with a marker, verification
precedes the revision comparison. Either error propagates. Both a winning
and a losing reply precede any one-shot error for unavailable visits. -/
public theorem run_joined (source : Source role pin) (visit : Grant role pin → IO Unit)
    (verify : IO Unit) (once : Bool) {s cursor u rows token v failed w}
    (seen : source.observe s = .ok cursor u)
    (page : source.read cursor.after u = .ok (rows, some token) v)
    (joined : consider visit rows v = .ok failed w) :
    let result := run source visit verify once s
    match verify w with
    | .error cause t => result = .error cause t
    | .ok () x =>
      match cursor.advance token x with
      | .error cause t => result = .error cause t
      | .ok _ t =>
        if failed && once then ∃ cause, result = .error cause t else result = .ok () t := by
  unfold run WindowCursor.withPage
  simp only [io_bind_apply, seen, page, joined, discard_bool]
  cases verify w with
  | error => rfl
  | ok _ x =>
    dsimp only
    cases cursor.advance token x with
    | error => rfl
    | ok won t =>
      by_cases bad : (failed && once) = true
      · simp only [bad, ↓reduceIte]
        exact ⟨_, rfl⟩
      · simp only [bad]
        rfl

/-- The actual consideration used the page at this cursor observation.
Even a lost cursor comparison requires a successful post-visit check. -/
public theorem run_ok (source : Source role pin) (visit : Grant role pin → IO Unit)
    (verify : IO Unit) (once : Bool) {s t}
    (ok : run source visit verify once s = .ok () t) :
    ∃ cursor u rows marker v failed w x,
      source.observe s = .ok cursor u ∧
      source.read cursor.after u = .ok (rows, marker) v ∧
      consider visit rows v = .ok failed w ∧ verify w = .ok () x ∧ (failed && once) = false ∧
      (match marker with
       | none => x = t
       | some token => ∃ won, cursor.advance token x = .ok won t) := by
  unfold run WindowCursor.withPage at ok
  obtain ⟨cursor, u, ho, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨⟨rows, marker⟩, v, hr, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨failed, w, hc, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨⟨⟩, x, hv, ok⟩ := EST.bind_ok.mp ok
  by_cases bad : (failed && once) = true
  · simp only [ite_eq_left bad] at ok
    cases marker with
    | none => contradiction
    | some token =>
      obtain ⟨_, _, _, ht⟩ := EST.bind_ok.mp ok
      contradiction
  refine ⟨cursor, u, rows, marker, v, failed, w, x, ho, hr, hc, hv, Bool.eq_false_iff.mpr bad, ?_⟩
  simp only [ite_eq_right bad] at ok
  cases marker with
  | none => cases ok; rfl
  | some token =>
    obtain ⟨_, _, ha, ht⟩ := EST.bind_ok.mp ok
    cases ht
    obtain ⟨won, _, h, he⟩ := EST.bind_ok.mp ha
    cases he
    exact ⟨won, h⟩

end Hydra.Controller.DurableQueue.HeldRound
