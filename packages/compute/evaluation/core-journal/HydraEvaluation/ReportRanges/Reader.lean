module

public import HydraEvaluation.ReportRanges
import all HydraEvaluation.ReportRanges

/-!
The bounded loop reads one fragment at a time. Only the current
session is carried between calls. The sequence of observations below lives
in Prop, including the IO tokens connecting adjacent reads.
-/

namespace Hydra.Evaluator.ReportRanges

open Journal (ReadResult)

variable {ε : Type}

/-- Effect-polymorphic bounded pull over a `ReportRanges.Session` plus mode state `Ext`. -/
@[expose] public def pullBlobM {m : Type → Type _} [Monad m] {Ext α : Type} (r : Request)
    (fuel : Nat) (initial : Ext) (exhausted : ε) (invalid : String → ε)
    (read : Nat → Ext → m (Except ε (Fragment × Ext)))
    (finish : Ext → Session r → Fragment → Except ε (Option α))
    (inconsistentMsg : String := "inconsistent range during reconstruction") : m (Except ε α) :=
  go fuel (.start r, initial)
where
  go : Nat → Session r × Ext → m (Except ε α)
    | 0, _ => pure (.error exhausted)
    | n + 1, (s, ext) => do
      match ← read s.bytes.size ext with
      | .error e => return .error e
      | .ok (f, nextExt) =>
        match s.accept f with
        | none => return .error (invalid inconsistentMsg)
        | some next =>
          match finish nextExt next f with
          | .error e => return .error e
          | .ok (some done) => return .ok done
          | .ok none => go n (next, nextExt)

/-- Read one ordinal from byte zero in an arbitrary monad `m`, stopping at
the first complete page or failure. -/
@[expose] public def pullM {m : Type → Type _} [Monad m] (r : Request) (fuel : Nat)
    (read : Nat → m (Except ε Fragment)) (invalid : String → ε) :
    m (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray)) :=
  pullBlobM r fuel () (invalid "incomplete report after maximum number of ranges") invalid
    (fun off _ => do return (← read off).map (·, ()))
    (fun _ next f => .ok (next.finish.map fun page => (f.echo, .page page)))
    "inconsistent report range during reconstruction"

end Hydra.Evaluator.ReportRanges
