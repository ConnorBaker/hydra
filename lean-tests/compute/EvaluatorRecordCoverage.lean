import HydraEvaluationRpcLaws.ReportRanges.Origin

/-! Repeated bytes hide reordered or duplicated replies from a payload-only
comparison. These examples concern assembly, independently of wire delivery. -/

open Hydra.Evaluator.Journal
open Hydra.Evaluator.ReportRanges
open Hydra.Evaluator.Grpc.RecordRange

private def piece (field : RecordField) (offset : Nat) (bytes : ByteArray)
    (stamp : Option RecordSeal := none) : RecordChunk :=
  ⟨⟨9, 2⟩, 0, offset, ⟨field, 0, 2, ⟨#[3]⟩⟩, stamp, bytes⟩

private def start := piece .source 0 .empty
private def marker : RecordSeal := ⟨1, 0, ⟨#[7]⟩⟩
private def left := piece .report 0 ⟨#[255]⟩
private def right := piece .report 1 ⟨#[255]⟩ (some marker)
private def late := [start, left, right]
private def report : ByteArray := ⟨#[255, 255]⟩

example : Assembled late .source .empty :=
  ⟨by change [start] ≠ []; simp, .cons rfl .nil⟩

private theorem assembled : Assembled late .report report :=
  ⟨by change [left, right] ≠ []; simp, .cons rfl (.cons rfl .nil)⟩

example : componentCalls .outcome late = [] := rfl

example : ∃ c ∈ componentCalls .report late,
    covering 1 (componentCalls .report late) = [c] ∧
    c.bytes[1 - c.offset]? = some report[1] :=
  assembled.byte 1 (by decide)

-- A sealed empty outcome still has one reply and no covered byte.
private def emptyOutcome := piece .outcome 0 .empty (some marker)
private def sealedLeft := { left with terminal := some marker }
private def closed := [{ start with terminal := some marker }, sealedLeft,
  right, emptyOutcome]

example : Assembled closed .outcome .empty :=
  ⟨by change [emptyOutcome] ≠ []; simp, .cons rfl .nil⟩

example : covering 0 (componentCalls .outcome closed) = [] := rfl

-- Even identical occurrences must remain in the filter.
example : covering 0 [left, left] = [left, left] := rfl

example : ¬ BlobRange.RangeSequence (fun c : RecordChunk => c.offset) (·.bytes) .empty [left, left] report := by
  intro run
  cases run with
  | cons _ tail =>
    cases tail with
    | cons offset _ => exact (by decide : (0 : Nat) ≠ 1) offset

-- Swapping the two equal payloads preserves both their concatenation and
-- the per-index filter. The first accepted offset still has to be zero.
example : right.bytes ++ sealedLeft.bytes = report := rfl
example : covering 0 [right, sealedLeft] = [sealedLeft] := rfl
example : covering 1 [right, sealedLeft] = [right] := rfl

example : ¬ BlobRange.RangeSequence (fun c : RecordChunk => c.offset) (·.bytes) .empty [right, sealedLeft] report := by
  intro run
  cases run with
  | cons offset _ => exact (by decide : (1 : Nat) ≠ 0) offset
