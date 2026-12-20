module

public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import HydraEvaluation.ReportRanges.Reader
public import HydraEvaluation.ReportRanges
import all HydraEvaluation.ReportRanges
import all HydraEvaluation.ReportRanges.Reader
public import HydraFoundationProof.WP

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
    (ok : Returns (pullM r fuel read invalid) initial (.ok (echo, result)) after) :
    ∃ fs s page, Calls r read initial fs s after ∧ Trace r fs s ∧ s.finish = some page ∧
      result = .page page ∧ echo = r.authority ∧ fs.length ≤ fuel := by
  rw [← liftM_pullFree, returns_liftM_iff] at ok
  obtain ⟨fs, s, page, c, done, value, bound, len⟩ := loop_trace_fold .start rfl ok
  exact ⟨fs, s, page, c, c.trace, done, value, bound, by simpa using len⟩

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
    congr 1
    funext reply
    cases reply with
    | error => exact hf.map_pure _
    | ok pair =>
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
  | zero =>
    rw [pullBlobM.go.eq_1] at ok
    cases (returns_pure ok).1
  | succ n ih =>
    rw [pullBlobM.go.eq_2] at ok
    obtain ⟨reply, w, hread, hrest⟩ := returns_bind ok
    cases reply with
    | error => cases (returns_pure hrest).1
    | ok pair =>
      rcases pair with ⟨f, nextExt⟩
      dsimp only at hrest
      split at hrest
      · cases (returns_pure hrest).1
      · rename_i next accepted
        have calls := BlobCalls.step prior hread accepted
        split at hrest
        · cases (returns_pure hrest).1
        · rename_i val done
          obtain ⟨eq, rfl⟩ := returns_pure hrest
          cases eq
          exact ⟨f :: fs, next, nextExt, calls, calls.trace, ⟨fs, f, rfl, done⟩, by simp⟩
        · obtain ⟨gs, t, lastExt, gc, gtrace, fin, len⟩ := ih calls hrest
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
    have splitFuel : fuel - fs.length = (fuel - fs.length - 1) + 1 := by omega
    unfold Returns
    rw [splitFuel, pullBlobM.go.eq_2, EIO.bind_of_ok _ failed]
    exact returns_pure_self
  have full := BlobCalls.prefix_go cont tail
  have totalFuel : fs.length + (fuel - fs.length) = fuel := by omega
  rwa [totalFuel] at full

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
  | cons _ _ ih =>
    simp only [ByteArray.size_append] at ih
    omega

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
        simp [ByteArray.size_append] at hlt
        omega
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
          change ByteArray.empty ++ b = b
          simp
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

end Hydra.Evaluator.ReportRanges
