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

/-- Effect-polymorphic bounded reconstruction loop. -/
@[expose] public def loopM {m : Type → Type _} [Monad m] (r : Request)
    (read : Nat → m (Except ε Fragment)) (invalid : String → ε) :
    Nat → Session r → m (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray))
  | 0, _ => pure (.error (invalid "incomplete report after maximum number of ranges"))
  | fuel + 1, s => do
    match ← read s.bytes.size with
    | .error e => return .error e
    | .ok f =>
      match s.accept f with
      | none => return .error (invalid "inconsistent report range during reconstruction")
      | some next =>
        match next.finish with
        | some page => return .ok (f.echo, .page page)
        | none => loopM r read invalid fuel next

/-- Read one ordinal from byte zero in an arbitrary monad `m`, stopping at
the first complete page or failure. -/
@[expose] public def pullM {m : Type → Type _} [Monad m] (r : Request) (fuel : Nat)
    (read : Nat → m (Except ε Fragment)) (invalid : String → ε) :
    m (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray)) :=
  loopM r read invalid fuel (.start r)

@[expose] public def loop (r : Request) (read : Nat → IO (Except ε Fragment)) (invalid : String → ε)
    (fuel : Nat) (s : Session r) :
    IO (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray)) :=
  loopM r read invalid fuel s

/-- Read one ordinal from byte zero, stopping at the first complete page or
failure. The adapter supplies the decoder and the bound on calls. -/
@[expose] public def pull (r : Request) (fuel : Nat) (read : Nat → IO (Except ε Fragment)) (invalid : String → ε) :
    IO (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray)) :=
  loop r read invalid fuel (.start r)

/-- `pull` agrees definitionally with `pullM` instantiated at `IO`. -/
public theorem pull_eq_pullM (r : Request) (fuel : Nat) (read : Nat → IO (Except ε Fragment))
    (invalid : String → ε) :
    pull r fuel read invalid = pullM r fuel read invalid :=
  rfl

end Hydra.Evaluator.ReportRanges
