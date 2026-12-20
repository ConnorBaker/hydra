module

public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import HydraEvaluation.IetsJournal.Reader
public import HydraEvaluation.ReportRanges
public import HydraEvaluation.ReportRanges.Reader
public import HydraEvaluationLaws.Remote.PageHistory
public import HydraEvaluationLaws.Remote.Poll
public import HydraEvaluationLaws.ReportRanges.Refinement
public import HydraFoundationProof.WP
import all HydraEvaluation.IetsJournal.Reader
import all HydraEvaluation.ReportRanges
import all HydraEvaluation.ReportRanges.Reader
import all HydraEvaluationApi.Journal
import all HydraEvaluationApi.Remote
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraIngestion.Remote

/-! Bounded range reads, IO session reconstruction, journal pull, and Iets line polling. -/

namespace Hydra.Evaluator.ReportRanges

open Journal (ReadResult)
open Hydra.WP Std.WP

variable {ε : Type}

/-- The opaque state token threaded by Lean's IO action. -/
public abbrev World := Hydra.WP.World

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

public theorem returns_bind {α β : Type} {action : IO α} {rest : α → IO β} {w w' : World} {value : β}
    (ok : Returns (action >>= rest) w value w') :
    ∃ a v, Returns action w a v ∧ Returns (rest a) v value w' := EIO.bind_ok ok

public theorem returns_pure {α : Type} {w w' : World} {value x : α}
    (ok : Returns (pure x) w value w') : x = value ∧ w = w' := EIO.pure_ok ok

public theorem returns_throw {α : Type} {e : IO.Error} {w w' : World} {value : α}
    (err : Returns (throw e) w value w') : False := EIO.throw_ok_absurd err

public theorem returns_ofExcept {ε α : Type} [ToString ε] {x : Except ε α} {w w' : World}
    {value : α} (ok : Returns (IO.ofExcept x) w value w') : x = .ok value ∧ w = w' := IO.ofExcept_ok ok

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
    congr 1; funext reply
    cases reply with
    | error => exact hf.map_pure _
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
  congr 1; funext off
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
  rw [h.eq]; exact liftM_pullFree r fuel read invalid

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
    simp only [Cslib.FreeM.liftM_pure, ReturnsFold, Cslib.FreeM.foldFreeM_pure,
      Returns, EIO.pure_ok_iff]
  | lift_bind op cont ih =>
    cases op with
    | read off =>
      rw [Cslib.FreeM.bind_eq_bind, Cslib.FreeM.liftM_lift_bind]
      simp only [ReadOp.interp, ReturnsFold, Cslib.FreeM.foldFreeM_lift_bind']
      constructor
      · intro h
        obtain ⟨reply, u, hread, hrest⟩ := EIO.bind_ok h
        exact ⟨reply, u, hread, (ih reply u).mp hrest⟩
      · rintro ⟨reply, u, hread, hrest⟩
        exact (EIO.bind_of_ok _ hread).trans ((ih reply u).mpr hrest)

private theorem loop_mapError_fold {δ : Type} (tag : Nat → ε → δ) (failure : String → δ)
    {s : Session r} {before : World}
    (ok : ReturnsFold read (loopFree r invalid fuel s) before (.ok (echo, result)) after) :
    ReturnsFold (fun off => do return (← read off).mapError (tag off))
      (loopFree r failure fuel s) before (.ok (echo, result)) after := by
  induction fuel generalizing before s with
  | zero => simp [loopFree, loopM, ReturnsFold] at ok
  | succ n ih =>
    simp only [loopFree, loopM, ReturnsFold, Cslib.FreeM.foldFreeM_lift_bind'] at ok ⊢
    obtain ⟨reply, w, returned, rest⟩ := ok
    cases reply with
    | error => simp at rest
    | ok f =>
      have tagged : Returns (do return (← read s.bytes.size).mapError (tag s.bytes.size))
          before (.ok f) w := by
        unfold Returns; rw [EIO.bind_of_ok _ returned]; exact EIO.pure_eq _ _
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
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    Returns (pullM r fuel (fun off => do return (← read off).mapError (tag off))
      failure) initial (.ok (echo, result)) after := by
  rw [← liftM_pullFree, returns_liftM_iff] at ok ⊢
  exact loop_mapError_fold tag failure ok

private theorem loop_trace_fold {fs s before} (prior : Calls r read initial fs s before)
    (more : s.finish = none)
    (ok : ReturnsFold read (loopFree r invalid fuel s) before (.ok (echo, result)) after) :
    ∃ gs t page, Calls r read initial gs t after ∧ t.finish = some page ∧
      result = .page page ∧ echo = r.authority ∧ gs.length ≤ fs.length + fuel := by
  induction fuel generalizing fs s before with
  | zero => simp [loopFree, loopM, ReturnsFold] at ok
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
          · simp [Session.valid] at *; grind
          · contradiction
        · obtain ⟨gs, t, page, c, done, value, bound, len⟩ := ih calls (by assumption) rest
          exact ⟨gs, t, page, c, done, value, bound, by simp at len; omega⟩

/-- Every successful pull used a finite chain of actual decoded reads. The
final accepted session supplies the returned page and the requested echo.
Claims about retained bytes require the additional store hypothesis. -/
public theorem pull_trace
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    ∃ fs s page, Calls r read initial fs s after ∧ Trace r fs s ∧ s.finish = some page ∧
      result = .page page ∧ echo = r.authority ∧ fs.length ≤ fuel := by
  rw [← liftM_pullFree, returns_liftM_iff] at ok
  obtain ⟨fs, s, page, c, done, value, bound, len⟩ := loop_trace_fold .start rfl ok
  exact ⟨fs, s, page, c, c.trace, done, value, bound, by simpa using len⟩

/-- The actual bounded loop has the projected session, with precisely
the fragments read by the connected IO calls. -/
public theorem pull_session
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    echo = r.authority ∧ ∃ fs s page, Calls r read initial fs s after ∧
      s.finish = some page ∧ result = .page page ∧ fs.length ≤ fuel ∧ Projected r fs page := by
  obtain ⟨fs, s, page, calls, trace, done, eq, bound, size⟩ := pull_trace ok
  exact ⟨bound, fs, s, page, calls, done, eq, size, trace.projected done⟩

private theorem map_pullBlobM_go {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    {Ext α : Type} (r : Request) (exhausted : ε) (invalid : String → ε)
    (read : Nat → Ext → m (Except ε (Fragment × Ext)))
    (finish : Ext → Session r → Fragment → Except ε (Option α))
    (fuel : Nat) (state : Session r × Ext) :
    f (pullBlobM.go r exhausted invalid read finish fuel state) =
      pullBlobM.go r exhausted invalid (fun off ext => f (read off ext)) finish fuel state := by
  induction fuel generalizing state with
  | zero => exact hf.map_pure _
  | succ k ih =>
    rcases state with ⟨s, ext⟩
    simp only [pullBlobM.go.eq_2, hf.map_bind]
    congr 1; funext reply
    cases reply with
    | error => exact hf.map_pure _
    | ok =>
      dsimp only
      split
      · exact hf.map_pure _
      · split
        · exact hf.map_pure _
        · exact hf.map_pure _
        · exact ih _

/-- Any monad homomorphism commutes with `pullBlobM`. -/
public theorem map_pullBlobM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    {Ext α : Type} (r : Request) (fuel : Nat) (initialExt : Ext) (exhausted : ε)
    (invalid : String → ε) (read : Nat → Ext → m (Except ε (Fragment × Ext)))
    (finish : Ext → Session r → Fragment → Except ε (Option α)) :
    f (pullBlobM r fuel initialExt exhausted invalid read finish) =
      pullBlobM r fuel initialExt exhausted invalid (fun off ext => f (read off ext)) finish :=
  map_pullBlobM_go f hf r exhausted invalid read finish fuel (.start r, initialExt)

/-- Successful stateful range calls, most recent first. Each read starts in the
preceding call's output token and external state, at that prefix's byte offset. -/
public inductive BlobCalls {Ext : Type} (r : Request)
    (read : Nat → Ext → IO (Except ε (Fragment × Ext)))
    (initialExt : Ext) (initial : World) :
    List Fragment → Session r → Ext → World → Prop where
  /-- The empty prefix has performed no reads. -/
  | start : BlobCalls r read initialExt initial [] (.start r) initialExt initial
  /-- The loop read another range and advanced both the session and external state. -/
  | step {prior next : Session r} {f : Fragment} {fs : List Fragment}
      {prevExt nextExt : Ext} {before after : World}
      (previous : BlobCalls r read initialExt initial fs prior prevExt before)
      (returned : Returns (read prior.bytes.size prevExt) before (.ok (f, nextExt)) after)
      (accepted : prior.accept f = some next) :
      BlobCalls r read initialExt initial (f :: fs) next nextExt after

/-- Forget the IO tokens and external state while retaining the accepted trace. -/
public theorem BlobCalls.trace {Ext : Type} {r : Request}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))}
    {initialExt ext : Ext} {initial after : World} {fs : List Fragment} {s : Session r}
    (calls : BlobCalls r read initialExt initial fs s ext after) : Trace r fs s := by
  induction calls with
  | start => exact .start
  | step _ _ accepted ih => exact .step ih accepted

/-- Evidence that every step in a `BlobCalls` chain continued (`finish` returned `.ok none`). -/
public inductive BlobContinuing {Ext α : Type} {r : Request}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))}
    {initialExt : Ext} {initial : World}
    (finish : Ext → Session r → Fragment → Except ε (Option α)) :
    {fs : List Fragment} → {s : Session r} → {ext : Ext} → {after : World} →
    BlobCalls r read initialExt initial fs s ext after → Prop where
  /-- An empty prefix has no intermediate stopping checks. -/
  | start : BlobContinuing finish .start
  /-- The step continued because earlier steps continued and `finish` returned `.ok none`. -/
  | step {prior next : Session r} {f : Fragment} {fs : List Fragment}
      {prevExt nextExt : Ext} {before after : World}
      {previous : BlobCalls r read initialExt initial fs prior prevExt before}
      {returned : Returns (read prior.bytes.size prevExt) before (.ok (f, nextExt)) after}
      {accepted : prior.accept f = some next}
      (prevCont : BlobContinuing finish previous)
      (cont : finish nextExt next f = .ok none) :
      BlobContinuing finish (.step previous returned accepted)

private theorem pullBlobM_go_trace {Ext α : Type}
    {r : Request} {exhausted : ε} {invalid : String → ε}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))}
    {finish : Ext → Session r → Fragment → Except ε (Option α)}
    {initialExt ext : Ext} {initial before after : World}
    {fs : List Fragment} {s : Session r} {fuel : Nat} {value : α}
    (prior : BlobCalls r read initialExt initial fs s ext before)
    (ok : Returns (pullBlobM.go r exhausted invalid read finish fuel (s, ext))
      before (.ok value) after) :
    ∃ gs t lastExt, BlobCalls r read initialExt initial gs t lastExt after ∧ Trace r gs t ∧
      (∃ rest head, gs = head :: rest ∧ finish lastExt t head = .ok (some value)) ∧
      gs.length ≤ fs.length + fuel := by
  induction fuel generalizing fs s ext before with
  | zero => rw [pullBlobM.go.eq_1] at ok; cases (EIO.pure_ok ok).1
  | succ n ih =>
    rw [pullBlobM.go.eq_2] at ok
    obtain ⟨reply, w, hread, hrest⟩ := EIO.bind_ok ok
    cases reply with
    | error => cases (EIO.pure_ok hrest).1
    | ok pair =>
      rcases pair with ⟨f, nextExt⟩
      dsimp only at hrest
      cases hacc : s.accept f with
      | none => simp only [hacc, EIO.pure_ok_iff] at hrest; cases hrest.1
      | some next =>
        have calls := BlobCalls.step prior hread hacc
        simp only [hacc] at hrest
        cases hfin : finish nextExt next f with
        | error => simp only [hfin, EIO.pure_ok_iff] at hrest; cases hrest.1
        | ok res =>
          simp only [hfin] at hrest
          cases res with
          | some val =>
            obtain ⟨eq, rfl⟩ := EIO.pure_ok hrest
            cases eq
            exact ⟨f :: fs, next, nextExt, calls, calls.trace, ⟨fs, f, rfl, hfin⟩, by simp⟩
          | none =>
            obtain ⟨gs, t, lastExt, gc, gtrace, fin, len⟩ := ih calls hrest
            exact ⟨gs, t, lastExt, gc, gtrace, fin, by simp at len; omega⟩

/-- Every successful stateful blob pull used a finite chain of decoded reads
ending at a fragment where `finish` yielded the returned value. -/
public theorem pullBlobM_trace {Ext α : Type}
    {r : Request} {fuel : Nat} {initialExt : Ext} {exhausted : ε} {invalid : String → ε}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))}
    {finish : Ext → Session r → Fragment → Except ε (Option α)}
    {before after : World} {value : α}
    (ok : Returns (pullBlobM r fuel initialExt exhausted invalid read finish)
      before (.ok value) after) :
    ∃ fs s ext, BlobCalls r read initialExt before fs s ext after ∧ Trace r fs s ∧
      (∃ rest head, fs = head :: rest ∧ finish ext s head = .ok (some value)) ∧
      fs.length ≤ fuel := by
  obtain ⟨fs, s, ext, calls, trace, fin, len⟩ := pullBlobM_go_trace .start ok
  exact ⟨fs, s, ext, calls, trace, fin, by simpa using len⟩

private theorem BlobCalls.prefix_go {Ext α : Type}
    {r : Request} {exhausted : ε} {invalid : String → ε}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))}
    {finish : Ext → Session r → Fragment → Except ε (Option α)}
    {initialExt ext : Ext} {before mid after : World}
    {fs : List Fragment} {s : Session r}
    {calls : BlobCalls r read initialExt before fs s ext mid}
    (cont : BlobContinuing finish calls)
    {rem : Nat} {result : Except ε α}
    (rest : Returns (pullBlobM.go r exhausted invalid read finish rem (s, ext)) mid result after) :
    Returns (pullBlobM.go r exhausted invalid read finish (fs.length + rem) (.start r, initialExt))
      before result after := by
  induction cont generalizing rem with
  | start => simpa using rest
  | @step prior next f fs prevExt nextExt w0 w1 previous returned accepted _ stepCont ih =>
    have stepRun : Returns (pullBlobM.go r exhausted invalid read finish (rem + 1) (prior, prevExt))
        w0 result after := by
      unfold Returns
      rw [pullBlobM.go.eq_2, EIO.bind_of_ok _ returned]
      dsimp only
      rw [accepted]
      dsimp only
      rw [stepCont]
      exact rest
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih stepRun

/-- A failing read after a continuing `BlobCalls` prefix propagates its error
as the outcome of `pullBlobM` whenever fuel remains. -/
public theorem pullBlobM_error_step {Ext α : Type}
    {r : Request} {fuel : Nat} {initialExt ext : Ext} {exhausted : ε} {invalid : String → ε}
    {read : Nat → Ext → IO (Except ε (Fragment × Ext))}
    {finish : Ext → Session r → Fragment → Except ε (Option α)}
    {before mid after : World} {fs : List Fragment} {s : Session r} {err : ε}
    (calls : BlobCalls r read initialExt before fs s ext mid)
    (cont : BlobContinuing finish calls)
    (within : fs.length < fuel)
    (failed : Returns (read s.bytes.size ext) mid (.error err) after) :
    Returns (pullBlobM r fuel initialExt exhausted invalid read finish) before (.error err) after := by
  have tail : Returns (pullBlobM.go r exhausted invalid read finish (fuel - fs.length) (s, ext))
      mid (.error err) after := by
    rw [show fuel - fs.length = (fuel - fs.length - 1) + 1 by omega, pullBlobM.go.eq_2]
    exact (EIO.bind_of_ok _ failed).trans (EIO.pure_eq _ _)
  have full := BlobCalls.prefix_go cont tail
  rwa [show fs.length + (fuel - fs.length) = fuel by omega] at full

namespace BlobRange

/-- Elements of `xs` whose byte interval `[offsetOf x, offsetOf x + (bytesOf x).size)` covers `i`. -/
@[expose] public def covering {α : Type} (offsetOf : α → Nat) (bytesOf : α → ByteArray)
    (i : Nat) (xs : List α) : List α :=
  xs.filter fun x => decide (offsetOf x ≤ i ∧ i < offsetOf x + (bytesOf x).size)

/-- Sequential byte concatenation where each piece starts at the preceding
prefix's byte length. -/
public inductive RangeSequence {α : Type} (offsetOf : α → Nat) (bytesOf : α → ByteArray) :
    ByteArray → List α → ByteArray → Prop where
  /-- An empty list leaves the byte prefix unchanged. -/
  | nil {bytes : ByteArray} : RangeSequence offsetOf bytesOf bytes [] bytes
  /-- A chunk starting at the current prefix length extends the prefix. -/
  | cons {x : α} {xs : List α} {prior total : ByteArray}
      (atOffset : offsetOf x = prior.size)
      (rest : RangeSequence offsetOf bytesOf (prior ++ bytesOf x) xs total) :
      RangeSequence offsetOf bytesOf prior (x :: xs) total

/-- A `RangeSequence` never shrinks the byte prefix. -/
public theorem RangeSequence.lower {α : Type} {offsetOf : α → Nat} {bytesOf : α → ByteArray}
    {prior total : ByteArray} {xs : List α}
    (seq : RangeSequence offsetOf bytesOf prior xs total) : prior.size ≤ total.size := by
  induction seq with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => simp only [ByteArray.size_append] at ih; omega

/-- Bytes already present in the initial prefix are preserved across the sequence. -/
public theorem RangeSequence.stable {α : Type} {offsetOf : α → Nat} {bytesOf : α → ByteArray}
    {prior total : ByteArray} {xs : List α}
    (seq : RangeSequence offsetOf bytesOf prior xs total) {i : Nat} (hi : i < prior.size) :
    total[i]? = prior[i]? := by
  induction seq with
  | nil => rfl
  | @cons x _ prior total _ _ ih =>
    have hlt : i < (prior ++ bytesOf x).size := by simp [ByteArray.size_append]; omega
    rw [ih hlt, getElem?_pos (prior ++ bytesOf x) i hlt, getElem?_pos prior i hi,
      ByteArray.getElem_append_left hi]

/-- Appending a chunk at the end of a `RangeSequence` extends it. -/
public theorem RangeSequence.snoc {α : Type} {offsetOf : α → Nat} {bytesOf : α → ByteArray}
    {prior mid : ByteArray} {xs : List α} {x : α}
    (seq : RangeSequence offsetOf bytesOf prior xs mid) (atOffset : offsetOf x = mid.size) :
    RangeSequence offsetOf bytesOf prior (xs ++ [x]) (mid ++ bytesOf x) := by
  induction seq with
  | nil => exact .cons atOffset .nil
  | cons h _ ih => exact .cons h (ih atOffset)

private theorem RangeSequence.covering_lt {α : Type} {offsetOf : α → Nat} {bytesOf : α → ByteArray}
    {prior total : ByteArray} {xs : List α}
    (seq : RangeSequence offsetOf bytesOf prior xs total) {i : Nat} (hi : i < prior.size) :
    covering offsetOf bytesOf i xs = [] := by
  induction seq with
  | nil => rfl
  | @cons x xs prior total atOffset rest ih =>
    have hlt : i < (prior ++ bytesOf x).size := by simp [ByteArray.size_append]; omega
    have htail := ih hlt
    simp only [covering, List.filter_cons, atOffset] at htail ⊢
    rw [htail]
    split <;> [exfalso; rfl]
    rename_i h
    simp only [decide_eq_true_eq] at h
    omega

/-- Every byte added by a `RangeSequence` is covered by a unique chunk in `xs`
whose slice supplies that byte. -/
public theorem RangeSequence.byte {α : Type} {offsetOf : α → Nat} {bytesOf : α → ByteArray}
    {prior total : ByteArray} {xs : List α}
    (seq : RangeSequence offsetOf bytesOf prior xs total) {i : Nat}
    (lo : prior.size ≤ i) (hi : i < total.size) :
    ∃ x ∈ xs, covering offsetOf bytesOf i xs = [x] ∧
      offsetOf x ≤ i ∧ i < offsetOf x + (bytesOf x).size ∧
      total[i]? = (bytesOf x)[i - offsetOf x]? := by
  induction seq with
  | nil => omega
  | @cons x xs prior total atOffset rest ih =>
    by_cases hlt : i < (prior ++ bytesOf x).size
    · have hlt' : i < prior.size + (bytesOf x).size := by simpa [ByteArray.size_append] using hlt
      have hcov : covering offsetOf bytesOf i (x :: xs) = [x] := by
        have htail := rest.covering_lt hlt
        simp only [covering, List.filter_cons, atOffset] at htail ⊢
        rw [htail]
        split <;> [rfl; exfalso]
        rename_i h
        simp only [decide_eq_true_eq] at h
        omega
      refine ⟨x, by simp, hcov, by omega, by omega, ?_⟩
      rw [rest.stable hlt, getElem?_pos (prior ++ bytesOf x) i hlt,
        getElem?_pos (bytesOf x) (i - offsetOf x) (by omega),
        ByteArray.getElem_append_right lo]
      simp [atOffset]
    · obtain ⟨y, mem, hcov, hlo, hhi, eq⟩ := ih (Nat.le_of_not_lt hlt) hi
      have hlt' : ¬ (i < offsetOf x + (bytesOf x).size) := by
        simp [ByteArray.size_append] at hlt; omega
      refine ⟨y, by simp [mem], ?_, hlo, hhi, eq⟩
      simpa [covering, hlt'] using hcov

end BlobRange

/-- An accepted reducer trace forms a `RangeSequence` in chronological order. -/
public theorem Trace.rangeSequence {r : Request} {fs : List Fragment} {s : Session r}
    (trace : Trace r fs s) :
    BlobRange.RangeSequence (·.chunk.offset) (·.chunk.bytes) .empty fs.reverse s.bytes := by
  induction trace with
  | start => exact .nil
  | @step prior next f fs _ accepted ih =>
    rw [List.reverse_cons]
    have offsetEq : f.chunk.offset = prior.bytes.size := by
      unfold Session.accept at accepted
      split at accepted
      · rename_i valid
        simp only [Session.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
        exact valid.1.1.1.1.1.1.2
      · contradiction
    have bytesEq : next.bytes = prior.bytes ++ f.chunk.bytes := by
      unfold Session.accept at accepted
      split at accepted
      · cases accepted
        dsimp only
        have emptyCap (n : Nat) (b : ByteArray) : ByteArray.emptyWithCapacity n ++ b = b := by
          change ByteArray.empty ++ b = b; simp
        split <;> simp [emptyCap]
      · contradiction
    rw [bytesEq]
    exact ih.snoc offsetEq

/-- Every assembled byte in an accepted trace is uniquely covered by one fragment
in chronological order. -/
public theorem Trace.byte_coverage {r : Request} {fs : List Fragment} {s : Session r}
    (trace : Trace r fs s) {i : Nat} (hi : i < s.bytes.size) :
    ∃ f ∈ fs, BlobRange.covering (·.chunk.offset) (·.chunk.bytes) i fs.reverse = [f] ∧
      f.chunk.offset ≤ i ∧ i < f.chunk.offset + f.chunk.bytes.size ∧
      s.bytes[i]? = f.chunk.bytes[i - f.chunk.offset]? := by
  obtain ⟨f, mem, cov, hlo, hhi, eq⟩ := trace.rangeSequence.byte (Nat.zero_le i) hi
  exact ⟨f, List.mem_reverse.mp mem, cov, hlo, hhi, eq⟩

namespace History

open Hydra.AuthorityPromotion (State)
open Hydra.Protocol.EvaluationPages (Accepts Cursor)
open Hydra.Protocol.RangeSession
open Journal (BlobChunks ReadResult ReportHeader Terminal)
open Remote.PageHistory (Snapshot Applied)

variable {ε : Type}

/-- Transport premise for this position. The client and journal have
separate IO states. Each decoded success has a matching handler return
at the same offset and bound. This does not prove physical call identity
or ordering on the server. -/
@[expose] public def Delivered (r : Request) (read : Nat → IO (Except ε Fragment))
    (handler : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray)) (metadata : Nat) : Prop :=
  ∀ offset before f after, Returns (read offset) before (.ok f) after →
    ∃ u v, Returns (handler r.attempt r.ordinal offset r.limit metadata) u (.chunk f.chunk) v

/-- Each successful handler call reads a single applied snapshot. The
predicate `journal` specifies authentic snapshots of this attempt,
including outcomes. Distinct calls can observe distinct prefixes. -/
@[expose] public def Reads (r : Request)
    (handler : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray)) (metadata : Nat)
    (start : State ByteArray) (journal : Snapshot → Prop) : Prop :=
  ∀ offset u chunk v, Returns (handler r.attempt r.ordinal offset r.limit metadata) u (.chunk chunk) v →
    ∃ snap, journal snap ∧ Applied start snap ∧
      readChunk r snap.source snap.rows snap.terminal offset = some chunk

/-- A page reader and a successful range exchange agree at this exact
position. The relay requires an unmarked page, even if later fragments
were served after close. Attribution of the handler and its snapshots
is explicit. -/
@[expose] public def OpenRelay (start : State ByteArray) (journal : Snapshot → Prop)
    (authority : Option String) (raw : Journal.Reader ByteArray ByteArray ByteArray)
    (attempt : Journal.Attempt) (ordinal : Nat) (s t : World) : Prop :=
  ∃ (ε : Type) (r : Request) (read : Nat → IO (Except ε Fragment)),
    ∃ handler metadata fuel invalid initial after echo page,
    r.authority = authority ∧ r.attempt = attempt ∧ r.ordinal = ordinal ∧
    Delivered r read handler metadata ∧ Reads r handler metadata start journal ∧
    Returns (pullM r fuel read invalid) initial (.ok (echo, .page page)) after ∧
    raw.readPage attempt ordinal 1 s = .ok (.page page) t ∧ page.terminal = none

variable {r : Request} {read : Nat → IO (Except ε Fragment)}
  {handler : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray)} {metadata : Nat}
  {start : State ByteArray} {journal : Snapshot → Prop}
  {initial after : World} {fs : List Fragment} {s : Session r}

/-- Every accepted fragment has an explanation at its actual offset
using one common snapshot for that call's metadata and bytes. -/
public theorem observed_ranges (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (calls : Calls r read initial fs s after) :
    ∀ f ∈ fs, ∃ snap, journal snap ∧ Applied start snap ∧
      readChunk r snap.source snap.rows snap.terminal f.chunk.offset = some f.chunk := by
  induction calls with
  | start => simp
  | @step prior next f fs before after _ _ returned accepted ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | prev
    · obtain ⟨u, v, served⟩ := wire _ _ _ _ returned
      obtain ⟨snap, authentic, applied, chunk⟩ := store _ _ _ _ served
      exact ⟨snap, authentic, applied, by rw [(Session.checked accepted).2.2.2.1]; exact chunk⟩
    · exact ih _ prev

/-- When a completed page carries a seal, every observed range has a
sealed snapshot witness with that count and outcome. The snapshots need
not share unprotected bytes beyond the ordinal of interest. -/
public theorem observed_seal (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (calls : Calls r read initial fs s after) {page : Journal.Page ByteArray ByteArray ByteArray}
    (done : s.finish = some page) {marker : Terminal ByteArray} (seen : page.terminal = some marker) :
    ∀ f ∈ fs, ∃ snap, journal snap ∧ Applied start snap ∧ snap.terminal = some marker ∧
      SealedRange start r snap.source snap.rows marker.outcome f := by
  intro f mem
  obtain ⟨snap, authentic, applied, chunk⟩ := observed_ranges wire store calls f mem
  have sealAt := calls.trace.returned_seal done seen f mem
  have eq : snap.terminal = some marker := by simp [readChunk] at chunk; grind
  obtain ⟨finish, epoch, steps, serve⟩ := applied
  refine ⟨snap, authentic, ⟨finish, epoch, steps, serve⟩, eq, finish, epoch, steps, serve, ?_⟩
  unfold Snapshot.terminal at eq
  obtain ⟨outcome, present, rfl⟩ := Option.map_eq_some_iff.mp eq
  simpa [Snapshot.terminal, present] using chunk

variable {source report : ByteArray} {rows : List ByteArray}
  {fuel : Nat} {invalid : String → ε} {echo : Option String}
  {result : ReadResult ByteArray ByteArray ByteArray}

/-- The decoded pull returns the protected report at the original position
and the terminal observation from the snapshot serving byte zero. An open
first read stays unmarked, even when a later range observes a seal. -/
public theorem protected_pull (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report) (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    echo = r.authority ∧ ∃ snap, journal snap ∧ Applied start snap ∧
      snap.source = source ∧ rows <+: snap.rows ∧ snap.rows[r.ordinal]? = some report ∧
      result = .page ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, report⟩], snap.terminal⟩ := by
  obtain ⟨fs, s, page, calls, trace, done, value, bound, _⟩ := pull_trace ok
  have observed := observed_ranges wire store calls
  have served : ∀ f ∈ fs, Served start r f := fun f mem =>
    let ⟨_, _, ⟨finish, epoch, steps, applied⟩, chunk⟩ := observed f mem
    ⟨finish, epoch, _, _, _, _, steps, applied, chunk⟩
  obtain ⟨marker, eq, _⟩ := protected_page covered stored trace served done
  obtain ⟨later, f, rfl⟩ : ∃ later f, fs = later ++ [f] := by
    cases fs using List.reverseRecOn with
    | nil => cases trace; contradiction
    | append_singleton later f => exact ⟨later, f, rfl⟩
  obtain ⟨zero, header⟩ := trace.first_header
  obtain ⟨snap, authentic, applied, chunk⟩ := observed f (by simp)
  obtain ⟨finish, epoch, steps, snapshot⟩ := applied
  obtain ⟨more, extendsRows⟩ := covered.trans (State.served_prefix_of_steps steps snapshot)
  rw [List.cons_append] at extendsRows
  obtain ⟨sourceEq, rowsEq⟩ := List.cons.inj extendsRows
  have retained : snap.rows[r.ordinal]? = some report := by
    rw [← rowsEq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).choose, stored]
  have same : marker = snap.terminal := by
    simp [readChunk, retained, zero] at chunk
    rw [eq] at done
    simp [Session.finish, header, ← chunk] at done
    grind
  exact ⟨bound, snap, authentic, ⟨finish, epoch, steps, snapshot⟩, sourceEq.symm,
    ⟨more, rowsEq⟩, retained, by rw [value, eq, same]⟩

/-- With delivery and applied storage evidence, the same exchanges
implement the one-ordinal page of the first snapshot for a consumer
without a prior terminal marker. -/
public theorem protected_session
    (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report)
    (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    let cursor : Cursor ByteArray ByteArray := ⟨r.attempt, source, r.ordinal, none⟩
    echo = r.authority ∧ ∃ fs s page snap,
      Calls r read initial fs s after ∧ result = .page page ∧ Projected r fs page ∧
      journal snap ∧ Applied start snap ∧ snap.source = source ∧
      snap.rows[r.ordinal]? = some report ∧
      page = ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, report⟩], snap.terminal⟩ ∧
      Accepts cursor 1 page ∧ (cursor.advance page).ordinal = r.ordinal + 1 ∧
      PageExchange cursor page := by
  obtain ⟨echoEq, fs, s, page, calls, done, rfl, _, projected⟩ := pull_session ok
  obtain ⟨_, snap, auth, applied, src, _, retained, eq⟩ := protected_pull covered stored wire store ok
  have supplied : ∀ f ∈ fs, Supplies r source report f := fun f mem =>
    let ⟨_, _, ⟨finish, epoch, steps, served⟩, chunk⟩ := observed_ranges wire store calls f mem
    served_supplies covered stored ⟨finish, epoch, _, _, _, _, steps, served, chunk⟩
  obtain ⟨valid, next⟩ := calls.trace.accepts supplied done none (by simp) (by simp)
  exact ⟨echoEq, fs, s, page, snap, calls, rfl, projected, auth, applied, src, retained,
    Journal.ReadResult.page.inj eq, valid, next, page_exchange valid⟩

/-- The handler can supply this very chunk at the requested position.
The authority echo is checked separately by the caller. Handler state
tokens are local to each witness, with no server chronology asserted. -/
@[expose] public def Answered
    (handler : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray))
    (metadata : Nat) (q : Call) (x : Reply) : Prop :=
  ∃ u v, Returns (handler q.attempt q.ordinal q.offset q.limit metadata) u (.chunk x.2) v

/-- Delivery connects each decoded occurrence to a possible server
reply at its own offset. The reader supplies the stopping condition. -/
public theorem conversation (wire : Delivered r read handler metadata)
    (calls : Calls r read initial fs s after) {page : Journal.Page ByteArray ByteArray ByteArray}
    (done : s.finish = some page) :
    Conversation (Answered handler metadata) r.authority r.attempt r.ordinal r.limit (replies fs) := by
  refine ⟨calls.trace.ranges.1, calls.trace.complete done, ?_⟩
  have answers : ∀ f ∈ fs, ∃ u v, Returns
      (handler r.attempt r.ordinal f.chunk.offset r.limit metadata) u (.chunk f.chunk) v := by
    clear done
    induction calls with
    | start => simp
    | @step prior next f fs before after _ _ returned accepted ih =>
      intro g mem
      rcases List.mem_cons.mp mem with rfl | prev
      · rw [(Session.checked accepted).2.2.2.1]; exact wire _ _ _ _ returned
      · exact ih _ prev
  intro x mem
  obtain ⟨f, present, rfl⟩ := List.mem_map.mp mem
  exact answers f (List.mem_reverse.mp present)

/-- A successful bounded pull with delivery evidence supplies one
nonempty global conversation, its projected network, and the page
returned by the connected reader calls. Byte provenance and seal
authenticity still require journal evidence. -/
public theorem pull_conversation (wire : Delivered r read handler metadata)
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    echo = r.authority ∧ ∃ fs s page,
      Calls r read initial fs s after ∧ s.finish = some page ∧ result = .page page ∧
      fs.length ≤ fuel ∧ Projected r fs page ∧
      Conversation (Answered handler metadata) r.authority r.attempt r.ordinal r.limit (replies fs) ∧
      Exchanges (messages r.authority r.attempt r.ordinal r.limit (replies fs))
        (labels r.authority r.attempt r.ordinal r.limit (replies fs)) := by
  obtain ⟨bound, fs, s, page, calls, done, eq, size, projected⟩ := pull_session ok
  exact ⟨bound, fs, s, page, calls, done, eq, size, projected,
    conversation wire calls done, exchanges _ _ _ _ _⟩

section Poll

variable {reader : Journal.Reader ByteArray ByteArray ByteArray}
  {cursor : Remote.Cursor ByteArray ByteArray ByteArray} {limit : Nat}
  {before : World} {marker : Option (Terminal ByteArray)}

section
set_option experimental.vcgen true

private theorem single
    (active : cursor.outcome = none)
    (read : reader.readPage cursor.attempt cursor.next limit before =
      .ok (.page ⟨cursor.attempt, cursor.source, cursor.next,
        #[⟨cursor.next, report⟩], marker⟩) after)
    (pos : 0 < limit)
    (agree : ∀ m n, cursor.terminal = some m → marker = some n → n = m)
    (bound : ∀ m, cursor.terminal.or marker = some m → cursor.next < m.reportCount) :
    ∃ progress, Remote.poll reader cursor limit before = .ok (.ok progress) after := by
  let raw : Journal.Page ByteArray ByteArray ByteArray :=
    ⟨cursor.attempt, cursor.source, cursor.next, #[⟨cursor.next, report⟩], marker⟩
  have valid : Remote.validatePage cursor.attempt cursor.source cursor.next cursor.terminal
      raw limit = .ok (cursor.terminal.or marker) := by
    cases old : cursor.terminal <;> cases new : marker <;>
      simp [old, new, raw, Remote.validatePage, Nat.ne_of_gt pos, Nat.not_lt.mpr pos,
        bind, Except.bind, pure, Except.pure, ← Array.forIn_toList] at agree bound ⊢
    all_goals first | exact bound | (rw [agree]; simp; exact bound)
  unfold Remote.poll
  simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos), active, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte]
  have fresh : Remote.pollFresh reader cursor.attempt cursor.source cursor.next cursor.terminal
      limit before = .ok (.ok {raw with terminal := cursor.terminal.or marker}) after := by
    unfold Remote.pollFresh
    simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos), Bool.false_eq_true, ↓reduceIte]
    rw [EIO.bind_of_ok _ read]
    apply Triple.ok_of; vcgen; all_goals try grind
    dsimp only [raw] at valid; rw [valid]
    cases cursor.terminal.or marker <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [EIO.bind_of_ok _ fresh]
  refine ⟨⟨⟨cursor.attempt, cursor.source, cursor.received ++ raw.reports.map (·.report),
    cursor.terminal.or marker⟩, raw.reports⟩, ?_⟩
  apply Triple.ok_of; vcgen

end

/-- The byte-zero snapshot fits the open consumer. Byte limits and report
limits are independent. The first marker retained by the consumer wins. -/
@[expose] public def Compatible (cursor : Remote.Cursor ByteArray ByteArray ByteArray)
    (limit : Nat) (r : Request) (snap : Snapshot) : Prop :=
  0 < limit ∧ r.attempt = cursor.attempt ∧ snap.source = cursor.source ∧ r.ordinal = cursor.next ∧
  (∀ m n, cursor.terminal = some m → snap.terminal = some n → n = m) ∧
  ∀ m, cursor.terminal.or snap.terminal = some m → cursor.next < m.reportCount

private theorem extend
    (stored : rows[cursor.next]? = some report) :
    (cursor.received.push report).toList <+: rows ↔ cursor.received.toList <+: rows := by
  rw [Array.toList_push]
  constructor
  · exact (List.prefix_append _ _).trans
  · rintro ⟨tail, rfl⟩
    rw [List.getElem?_append_right (by simp [Remote.Cursor.next])] at stored
    cases tail with
    | nil => simp at stored
    | cons head rest => simp [Remote.Cursor.next] at stored; exact ⟨rest, by simp [stored]⟩

/-- Link a protected reconstruction to the actual page result supplied to
an open poll. This assumes value agreement, independently of the transport
steps that chose range fallback. The poll accepts exactly the compatible
snapshot and appends one whole report, even at byte length zero. -/
public theorem protected_poll
    (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report)
    (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (pulled : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after)
    {before done : World}
    (linked : reader.readPage cursor.attempt cursor.next limit before = .ok result done)
    (active : cursor.outcome = none) :
    echo = r.authority ∧ ∃ snap, journal snap ∧ Applied start snap ∧ snap.source = source ∧ rows <+: snap.rows ∧
      snap.rows[r.ordinal]? = some report ∧
      result = .page ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, report⟩], snap.terminal⟩ ∧
      ((∃ p, Remote.poll reader cursor limit before = .ok (.ok p) done) ↔
        Compatible cursor limit r snap) ∧
      ∀ p, Remote.poll reader cursor limit before = .ok (.ok p) done →
        p.reports = #[⟨r.ordinal, report⟩] ∧
        p.cursor.received = cursor.received.push report ∧ p.cursor.next = cursor.next + 1 ∧
        p.cursor.terminal = cursor.terminal.or snap.terminal ∧
        (p.cursor.received.toList <+: rows ↔ cursor.received.toList <+: rows) := by
  obtain ⟨identity, snap, auth, applied, binding, prefixRows, retained, rfl⟩ :=
    protected_pull covered stored wire store pulled
  refine ⟨identity, snap, auth, applied, binding, prefixRows, retained, rfl, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, run⟩
    obtain ⟨pos, raw, got, accepts, _⟩ := Remote.Poll.observed active run
    rw [linked] at got; cases got
    exact ⟨pos, accepts.sameAttempt, binding.trans accepts.sameSource, accepts.sameStart,
      accepts.sameTerminal, accepts.withinTerminal⟩
  · rintro ⟨pos, att, src, ordinal, agree, bound⟩
    rw [att, ← binding, src, ordinal] at linked
    exact single active linked pos agree bound
  · intro p run
    obtain ⟨_, raw, got, accepted, fresh, appended, advanced⟩ := Remote.Poll.observed active run
    rw [linked] at got; cases got
    have pushed : p.cursor.received = cursor.received.push report := by simpa using appended
    refine ⟨fresh, pushed, congrArg Hydra.Protocol.EvaluationPages.Cursor.ordinal advanced,
      congrArg Hydra.Protocol.EvaluationPages.Cursor.terminal advanced, ?_⟩
    have same : r.ordinal = cursor.next := accepted.sameStart
    rw [pushed]; exact extend (by rwa [← same])

end Poll

end History

end Hydra.Evaluator.ReportRanges

namespace Hydra.Evaluator.IetsJournal

open Journal
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- A complete singleton page decodes only after its entire original
line has been assembled. Check any marker independently at byte zero. -/
public theorem poll_line {attempt : Attempt} {source : ByteArray} {ordinal limit : Nat}
    {raw : Reader ByteArray ByteArray ByteArray} {line : String} {report : Iets.Report}
    {snap : Remote.PageHistory.Snapshot} {s t : World}
    (read : raw.readPage attempt ordinal limit s =
      .ok (.page ⟨attempt, source, ordinal, #[⟨ordinal, line.toUTF8⟩], snap.terminal⟩) t)
    (valid : 0 < limit) (inside : ordinal < snap.rows.length)
    (parsed : Iets.parseLine line = .ok report)
    (marker : ∀ bytes, snap.outcome = some bytes → ∃ observed,
      decodeObservedTerminal attempt source bytes = .ok observed ∧
      observed.outcome.validReportCount snap.rows.length = true) :
    let logical := snap.outcome.bind fun bytes =>
      (decodeObservedTerminal attempt source bytes).toOption.map fun observed =>
        (⟨snap.rows.length, observed.outcome⟩ : Terminal TerminalOutcome)
    Remote.pollFresh (reader raw) attempt source ordinal none limit s =
      .ok (.ok ⟨attempt, source, ordinal, #[⟨ordinal, (report, line)⟩], logical⟩) t := by
  intro logical
  have decoded : decodeReport line.toUTF8 = .ok (report, line) := by
    simp [decodeReport, String.fromUTF8?, String.toUTF8_eq_toByteArray, line.isValidUTF8,
      String.fromUTF8_eq_ofByteArray, parsed]
  have event : (reader raw).readPage attempt ordinal limit s =
      .ok (.page ⟨attempt, source, ordinal, #[⟨ordinal, (report, line)⟩], logical⟩) t := by
    have single {α β : Type} (f : α → IO β) (a : α) :
        Array.mapM f #[a] = (do return #[← f a]) := by simp [Array.mapM, Array.mapM.map]
    unfold reader readWith payloadDecoder Remote.PayloadDecoder.reader
    simp only
    rw [EIO.bind_of_ok _ read]; dsimp only
    have harr : (Array.mapM (fun entry : ReportAt ByteArray => do
        let r ← IO.ofExcept ((decodeReport entry.report).mapError fun error =>
          s!"cannot read Iets report at ordinal {entry.ordinal}: {error}")
        pure ({ ordinal := entry.ordinal, report := r } : ReportAt (Iets.Report × String)))
        #[⟨ordinal, line.toUTF8⟩] : IO _) t = .ok #[⟨ordinal, (report, line)⟩] t := by
      rw [single]; apply Triple.ok_of; vcgen; all_goals simp_all [Except.mapError]
    rw [EIO.bind_of_ok _ harr]
    dsimp only [Remote.PageHistory.Snapshot.terminal, logical]
    cases h : snap.outcome with
    | none =>
      simp only [Option.map_none, Option.mapM]
      rw [EIO.bind_of_ok _ (Triple.ok_of (by vcgen) : (pure none : IO (Option (Terminal TerminalOutcome))) t = .ok none t)]
      apply Triple.ok_of; vcgen; simp
    | some bytes =>
      obtain ⟨observed, ok, count⟩ := marker _ h
      simp only [Option.map_some, Option.mapM]
      rw [← LawfulMonad.bind_pure_comp]
      apply Triple.ok_of; vcgen; all_goals try grind
      all_goals simp_all [Except.toOption, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map, Except.mapError]
  unfold Remote.pollFresh
  simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt valid), Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ event]
  have bound : ∀ m, logical = some m → ordinal < m.reportCount := by
    simp only [logical, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    rintro m ⟨_, _, _, _, rfl⟩; exact inside
  apply Triple.ok_of; vcgen; all_goals try grind
  cases h : logical with
  | none =>
    simp [Remote.validatePage, Nat.ne_of_gt valid, Bind.bind, Except.bind, Pure.pure, Except.pure, ← Array.forIn_toList]
  | some val =>
    have hb := bound val h
    simp [Remote.validatePage, Nat.ne_of_gt valid, Nat.not_lt.mpr valid,
      Bind.bind, Except.bind, Pure.pure, Except.pure, ← Array.forIn_toList]
    rw [ite_eq_right (Nat.not_lt.mpr (by omega))]

end

end Hydra.Evaluator.IetsJournal
