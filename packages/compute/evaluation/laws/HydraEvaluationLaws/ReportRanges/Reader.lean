module

public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
public import Cslib.Foundations.Control.Monad.IsMonadHom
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

/-- Effect signature for bounded range reads at a byte offset. -/
public inductive ReadOp (ε : Type) : Type → Type where
  /-- Read one fragment starting at the given byte offset. -/
  | read (offset : Nat) : ReadOp ε (Except ε Fragment)

/-- Interpret `ReadOp` using a concrete range-read callback in any monad `m`. -/
@[expose] public def ReadOp.interp {m : Type → Type _} (read : Nat → m (Except ε Fragment)) :
    {ι : Type} → ReadOp ε ι → m ι
  | _, .read offset => read offset

/-- Free-monad syntax tree of the bounded reconstruction loop. -/
@[expose] public def loopFree (r : Request) (invalid : String → ε) (fuel : Nat) (s : Session r) :
    Cslib.FreeM (ReadOp ε) (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray)) :=
  loopM r (fun offset => Cslib.FreeM.lift (ReadOp.read offset)) invalid fuel s

/-- Free-monad syntax tree of a bounded pull from byte zero. -/
@[expose] public def pullFree (r : Request) (fuel : Nat) (invalid : String → ε) :
    Cslib.FreeM (ReadOp ε) (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray)) :=
  pullM r fuel (fun offset => Cslib.FreeM.lift (ReadOp.read offset)) invalid

/-- Any monad homomorphism commutes with `loopM`. -/
public theorem map_loopM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (r : Request) (read : Nat → m (Except ε Fragment)) (invalid : String → ε)
    (fuel : Nat) (s : Session r) :
    f (loopM r read invalid fuel s) = loopM r (fun off => f (read off)) invalid fuel s := by
  induction fuel generalizing s with
  | zero => exact hf.map_pure _
  | succ n ih =>
    simp only [loopM, hf.map_bind]
    congr 1
    funext reply
    cases reply with
    | error e => exact hf.map_pure _
    | ok frag =>
      dsimp only
      split
      · exact hf.map_pure _
      · split
        · exact hf.map_pure _
        · exact ih _

/-- Any monad homomorphism commutes with `pullM`. -/
public theorem map_pullM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (r : Request) (fuel : Nat) (read : Nat → m (Except ε Fragment)) (invalid : String → ε) :
    f (pullM r fuel read invalid) = pullM r fuel (fun off => f (read off)) invalid :=
  map_loopM f hf r read invalid fuel (.start r)

/-- Interpreting `loopFree` into any lawful monad `m` agrees with `loopM`. -/
public theorem liftM_loopFree {m : Type → Type _} [Monad m] [LawfulMonad m]
    (r : Request) (read : Nat → m (Except ε Fragment)) (invalid : String → ε)
    (fuel : Nat) (s : Session r) :
    (loopFree r invalid fuel s).liftM (ReadOp.interp read) = loopM r read invalid fuel s := by
  unfold loopFree
  refine (map_loopM (fun {α} x => x.liftM (ReadOp.interp read))
    (Cslib.FreeM.isMonadHom_liftM (ReadOp.interp read))
    r (fun offset => Cslib.FreeM.lift (ReadOp.read offset)) invalid fuel s).trans ?_
  congr 1
  funext off
  exact Cslib.FreeM.liftM_lift (m := m) (ReadOp.interp read) (ReadOp.read off)

/-- Interpreting `pullFree` into any lawful monad `m` agrees with `pullM`. -/
public theorem liftM_pullFree {m : Type → Type _} [Monad m] [LawfulMonad m]
    (r : Request) (fuel : Nat) (read : Nat → m (Except ε Fragment)) (invalid : String → ε) :
    (pullFree r fuel invalid).liftM (ReadOp.interp read) = pullM r fuel read invalid :=
  liftM_loopFree r read invalid fuel (.start r)

/-- Universal property of `pullFree`: any interpreter extending `ReadOp.interp read`
evaluates `pullFree` to `pullM`. -/
public theorem pullFree_unique {m : Type → Type _} [Monad m] [LawfulMonad m]
    (r : Request) (fuel : Nat) (read : Nat → m (Except ε Fragment)) (invalid : String → ε)
    {interp : Cslib.FreeM (ReadOp ε)
      (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray)) →
      m (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray))}
    (h : Cslib.FreeM.Interprets (ReadOp.interp read) interp) :
    interp (pullFree r fuel invalid) = pullM r fuel read invalid := by
  rw [h.eq]
  exact liftM_pullFree r fuel read invalid

/-- Relational semantics of a `FreeM (ReadOp ε)` tree in `IO`, expressed as a
`Cslib.FreeM.foldFreeM` algebra over world tokens. -/
@[expose] public def ReturnsFold {α : Type} (read : Nat → IO (Except ε Fragment))
    (prog : Cslib.FreeM (ReadOp ε) α) (before : World) (value : α) (after : World) : Prop :=
  Cslib.FreeM.foldFreeM
    (β := World → α → World → Prop)
    (fun a w value w' => a = value ∧ w = w')
    (fun op k w value w' => match op with
      | .read off => ∃ reply u, Returns (read off) w reply u ∧ k reply u value w')
    prog before value after

/-- Executing a `FreeM (ReadOp ε)` tree in `IO` via `ReadOp.interp read` returns
`value` at `after` from `before` iff `ReturnsFold read prog before value after` holds. -/
public theorem returns_liftM_iff {α : Type} (read : Nat → IO (Except ε Fragment))
    (prog : Cslib.FreeM (ReadOp ε) α) (before : World) (value : α) (after : World) :
      Returns (prog.liftM (ReadOp.interp read)) before value after ↔
        ReturnsFold read prog before value after := by
  induction prog generalizing before with
  | pure a =>
    simp only [Cslib.FreeM.liftM_pure, ReturnsFold, Cslib.FreeM.foldFreeM_pure]
    constructor
    · intro h
      obtain ⟨rfl, rfl⟩ := returns_pure h
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact returns_pure_self
  | lift_bind op cont ih =>
    cases op with
    | read off =>
      rw [Cslib.FreeM.bind_eq_bind, Cslib.FreeM.liftM_lift_bind]
      simp only [ReadOp.interp, ReturnsFold]
      rw [Cslib.FreeM.foldFreeM_lift_bind']
      constructor
      · intro h
        obtain ⟨reply, u, hread, hrest⟩ := returns_bind h
        exact ⟨reply, u, hread, (ih reply u).mp hrest⟩
      · rintro ⟨reply, u, hread, hrest⟩
        have hrest' := (ih reply u).mpr hrest
        unfold Returns at hread hrest' ⊢
        rw [EIO.bind_of_ok _ hread]
        exact hrest'

private theorem loop_mapError_fold {δ : Type} (tag : Nat → ε → δ) (failure : String → δ)
    {s : Session r} {before : World}
    (ok : ReturnsFold read (loopFree r invalid fuel s) before (.ok (echo, result)) after) :
    ReturnsFold (fun off => do return (← read off).mapError (tag off))
      (loopFree r failure fuel s) before (.ok (echo, result)) after := by
  induction fuel generalizing before s with
  | zero =>
    simp [loopFree, loopM, ReturnsFold] at ok
  | succ n ih =>
    simp only [loopFree, loopM, ReturnsFold, Cslib.FreeM.foldFreeM_lift_bind'] at ok ⊢
    obtain ⟨reply, w, returned, rest⟩ := ok
    cases reply with
    | error => simp at rest
    | ok f =>
      have tagged : Returns (do return (← read s.bytes.size).mapError (tag s.bytes.size))
          before (.ok f) w := by
        unfold Returns
        rw [EIO.bind_of_ok _ returned]
        exact returns_pure_self
      refine ⟨.ok f, w, tagged, ?_⟩
      dsimp only at rest ⊢
      split at rest
      · simp at rest
      · split at rest
        · simpa only [Cslib.FreeM.foldFreeM_pure, Except.ok.injEq] using rest
        · exact ih rest

/-- Relabelling failures by their byte position preserves a successful
pull and both its IO endpoints. -/
public theorem pull_mapError {δ : Type} (tag : Nat → ε → δ) (failure : String → δ)
    (ok : Returns (pull r fuel read invalid) initial (.ok (echo, result)) after) :
    Returns (pull r fuel (fun off => do return (← read off).mapError (tag off))
      failure) initial (.ok (echo, result)) after := by
  rw [pull_eq_pullM, ← liftM_pullFree, returns_liftM_iff] at ok ⊢
  exact loop_mapError_fold tag failure ok

private theorem loop_trace_fold {fs s before} (prior : Calls r read initial fs s before)
    (more : s.finish = none)
    (ok : ReturnsFold read (loopFree r invalid fuel s) before (.ok (echo, result)) after) :
    ∃ gs t page, Calls r read initial gs t after ∧ t.finish = some page ∧
      result = .page page ∧ echo = r.authority ∧ gs.length ≤ fs.length + fuel := by
  induction fuel generalizing fs s before with
  | zero =>
    simp [loopFree, loopM, ReturnsFold] at ok
  | succ n ih =>
    simp only [loopFree, loopM, ReturnsFold, Cslib.FreeM.foldFreeM_lift_bind'] at ok
    obtain ⟨reply, w, returned, rest⟩ := ok
    cases reply with
    | error => simp at rest
    | ok f =>
      dsimp only at rest
      split at rest
      · simp at rest
      · rename_i next accepted
        have calls := Calls.step prior more returned accepted
        split at rest
        · rename_i page done
          simp only [Cslib.FreeM.foldFreeM_pure, Except.ok.injEq, Prod.mk.injEq] at rest
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := rest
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
  rw [pull_eq_pullM, ← liftM_pullFree, returns_liftM_iff] at ok
  obtain ⟨fs, s, page, c, done, value, bound, len⟩ := loop_trace_fold .start rfl ok
  exact ⟨fs, s, page, c, c.trace, done, value, bound, by simpa using len⟩

end Hydra.Evaluator.ReportRanges
