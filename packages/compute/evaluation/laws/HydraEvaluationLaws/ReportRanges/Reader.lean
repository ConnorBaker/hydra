module

public import HydraEvaluation.ReportRanges.Reader
public import HydraEvaluation.ReportRanges
import all HydraEvaluation.ReportRanges
import all HydraEvaluation.ReportRanges.Reader
import HydraFoundationProof.WP

namespace Hydra.Evaluator.ReportRanges

open Journal (ReadResult)
open Hydra.WP Std.WP

variable {ε : Type}

/-- The opaque state token threaded by Lean's IO action. -/
public abbrev World := ST.Internal.Void IO.RealWorld

/-- A successful IO transition with the indicated input and output tokens. -/
@[expose] public def Returns {α : Type} (action : IO α) (before : World) (value : α) (after : World) : Prop :=
  action before = .ok value after

/-- Successful decoded calls, most recent first. Each read starts in the
preceding call's output state and uses that prefix's exact next offset. -/
public inductive Calls (r : Request) (read : Nat → IO (Except ε Fragment)) (initial : World) :
    List Fragment → Session r → World → Prop where
  /-- The empty prefix has performed no reads. -/
  | start : Calls r read initial [] (.start r) initial
  /-- The loop read another range because the preceding prefix was incomplete. -/
  | step {prior next : Session r} {f : Fragment} {fs : List Fragment} {before after : World}
      (previous : Calls r read initial fs prior before) (more : prior.finish = none)
      (returned : Returns (read prior.bytes.size) before (.ok f) after)
      (accepted : prior.accept f = some next) :
      Calls r read initial (f :: fs) next after

variable {r : Request} {read : Nat → IO (Except ε Fragment)} {initial after : World}

/-- Forget the IO tokens while retaining exactly the decoded fragments. -/
public theorem Calls.trace {fs s} (calls : Calls r read initial fs s after) : Trace r fs s := by
  induction calls with
  | start => exact .start
  | step _ _ _ accepted ih => exact .step ih accepted

section
set_option experimental.vcgen true

public theorem returns_bind {α β : Type} {action : IO α} {rest : α → IO β} {w w' : World} {value : β}
    (ok : Returns (action >>= rest) w value w') :
    ∃ a v, Returns action w a v ∧ Returns (rest a) v value w' := by
  apply Triple.of_ok ok
  vcgen
  subst_vars
  exact ⟨_, _, by assumption, by assumption⟩

public theorem returns_pure {α : Type} {w w' : World} {value x : α}
    (ok : Returns (pure x) w value w') : x = value ∧ w = w' := by
  apply Triple.of_ok ok
  vcgen
  all_goals assumption

private theorem returns_pure_self {α : Type} {w : World} {x : α} :
    Returns (pure x) w x w := by
  unfold Returns
  apply Triple.ok_of
  vcgen

public theorem returns_throw {α : Type} {e : IO.Error} {w w' : World} {value : α}
    (err : Returns (throw e) w value w') : False := by
  apply Triple.of_ok err
  vcgen

public theorem returns_ofExcept {ε α : Type} [ToString ε] {x : Except ε α} {w w' : World}
    {value : α} (ok : Returns (IO.ofExcept x) w value w') : x = .ok value ∧ w = w' := by
  apply Triple.of_ok ok
  vcgen
  all_goals grind

public theorem io_pure_bind {α β : Type} (a : α) (f : α → IO β) : (pure a >>= f) = f a :=
  pure_bind a f

end

variable {invalid : String → ε} {fuel : Nat} {echo : Option String}
  {result : ReadResult ByteArray ByteArray ByteArray}

private theorem loop_mapError {δ : Type} (tag : Nat → ε → δ) (failure : String → δ)
    {s : Session r} {before : World}
    (ok : Returns (loop r read invalid fuel s) before (.ok (echo, result)) after) :
    Returns (loop r (fun off => do return (← read off).mapError (tag off))
      failure fuel s) before (.ok (echo, result)) after := by
  induction fuel generalizing before s with
  | zero =>
    rw [loop] at ok
    cases (returns_pure ok).1
  | succ n ih =>
    rw [loop] at ok ⊢
    obtain ⟨reply, w, returned, rest⟩ := returns_bind ok
    cases reply with
    | error => cases (returns_pure rest).1
    | ok f =>
      have tagged : Returns (do return (← read s.bytes.size).mapError (tag s.bytes.size))
          before (.ok f) w := by
        unfold Returns
        rw [EIO.bind_of_ok _ returned]
        exact returns_pure_self
      unfold Returns
      rw [EIO.bind_of_ok _ tagged]
      dsimp only at rest ⊢
      split at rest
      · cases (returns_pure rest).1
      · rename_i next accepted
        rw [accepted]
        dsimp only
        split at rest
        · rename_i page done
          rw [done]
          obtain ⟨eq, rfl⟩ := returns_pure rest
          cases eq
          exact returns_pure_self
        · rename_i more
          rw [more]
          exact ih rest

/-- Relabelling failures by their byte position preserves a successful
pull and both its IO endpoints. -/
public theorem pull_mapError {δ : Type} (tag : Nat → ε → δ) (failure : String → δ)
    (ok : Returns (pull r fuel read invalid) initial (.ok (echo, result)) after) :
    Returns (pull r fuel (fun off => do return (← read off).mapError (tag off))
      failure) initial (.ok (echo, result)) after :=
  loop_mapError tag failure ok

private theorem loop_trace {fs s before} (prior : Calls r read initial fs s before)
    (more : s.finish = none)
    (ok : Returns (loop r read invalid fuel s) before (.ok (echo, result)) after) :
    ∃ gs t page, Calls r read initial gs t after ∧ t.finish = some page ∧
      result = .page page ∧ echo = r.authority ∧ gs.length ≤ fs.length + fuel := by
  induction fuel generalizing fs s before with
  | zero =>
    rw [loop] at ok
    cases (returns_pure ok).1
  | succ n ih =>
    rw [loop] at ok
    obtain ⟨reply, w, returned, rest⟩ := returns_bind ok
    cases reply with
    | error => cases (returns_pure rest).1
    | ok f =>
      dsimp only at rest
      split at rest
      · cases (returns_pure rest).1
      · rename_i next accepted
        have calls := Calls.step prior more returned accepted
        split at rest
        · rename_i page done
          obtain ⟨eq, rfl⟩ := returns_pure rest
          cases eq
          refine ⟨_, _, page, calls, done, rfl, ?_, by simp⟩
          unfold Session.accept at accepted
          split at accepted
          · rename_i valid
            simp [Session.valid] at valid
            grind
          · contradiction
        · obtain ⟨gs, t, page, c, done, value, bound, len⟩ := ih calls (by assumption) rest
          exact ⟨gs, t, page, c, done, value, bound, by simp at len; omega⟩

/-- Every successful pull used a finite chain of actual decoded reads. The
final accepted session supplies the returned page and the requested echo.
Claims about retained bytes require the additional store hypothesis. -/
public theorem pull_trace
    (ok : Returns (pull r fuel read invalid) initial (.ok (echo, result)) after) :
    ∃ fs s page, Calls r read initial fs s after ∧ Trace r fs s ∧ s.finish = some page ∧
      result = .page page ∧ echo = r.authority ∧ fs.length ≤ fuel := by
  obtain ⟨fs, s, page, c, done, value, bound, len⟩ := loop_trace .start rfl ok
  exact ⟨fs, s, page, c, c.trace, done, value, bound, by simpa using len⟩

end Hydra.Evaluator.ReportRanges
