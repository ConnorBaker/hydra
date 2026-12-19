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

private def loop (r : Request) (read : Nat → IO (Except ε Fragment)) (invalid : String → ε) :
    Nat → Session r → IO (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray))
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
        | none => loop r read invalid fuel next

/-- Read one ordinal from byte zero, stopping at the first complete page or
failure. The adapter supplies the decoder and the bound on calls. -/
public def pull (r : Request) (fuel : Nat) (read : Nat → IO (Except ε Fragment)) (invalid : String → ε) :
    IO (Except ε (Option String × ReadResult ByteArray ByteArray ByteArray)) :=
  loop r read invalid fuel (.start r)

end Hydra.Evaluator.ReportRanges
