module

import HydraEvaluationSession.Protocol.RangeSession
public import HydraDocs.Diagrams.ChoreographyData

namespace HydraDocs.RangeDiagramData

open HydraDocs.ChoreographyDiagramData (Arrow)

open Hydra.Protocol.RangeSession Hydra.Protocol.RequestReply

private def rangeArrow : Event Call Reply → Except String Arrow
  | .request q => pure ("Reader", "Journal", s!"offset {q.offset}, limit {q.limit}")
  | .response (_, r) => pure ("Journal", "Reader", s!"{r.bytes.size} bytes at {r.offset}")
  | .failed _ | .cut => throw "Expected a successful range exchange"

/-- Recover the event indices from a checked local exchange. -/
private def roundArrows {q : Call} {reply : Reply} {events : List (Event Call Reply)}
    (_ : (caller q Matches).MTr .ready events (.accepted reply)) : Except String (List Arrow) :=
  events.mapM rangeArrow

private def rangeArrows {authority attempt ordinal limit replies}
    (rounds : Rounds authority attempt ordinal limit replies)
    (earlier later : List Reply) (split : replies = earlier ++ later) :
    Except String (List Arrow) :=
  match later with
  | [] => pure []
  | response :: rest => do
    let first ← roundArrows (rounds earlier response rest split)
    let tail ← rangeArrows rounds (earlier ++ [response]) rest (by simpa using split)
    return first ++ tail

private def sample (offset : Nat) (bytes : ByteArray) : Reply :=
  (none, ⟨⟨1, 0⟩, 0, offset, ⟨5, .empty⟩, none, bytes⟩)

/-- Two successful reads of one report. The arrows expose the local
caller's event trace, without assuming an implementation of the peer. -/
public def orderedRanges : Except String (List Arrow) :=
  let a := sample 0 ⟨#[1, 2, 3]⟩
  let b := sample 3 ⟨#[4, 5]⟩
  have start : Rounds none ⟨1, 0⟩ 0 3 [] := by
    intro earlier response later split
    simp at split
  have first : Rounds none ⟨1, 0⟩ 0 3 [a] := start.push (response := a) (by
    simp [Matches, a, sample, payload, Hydra.Evaluator.Journal.ReportChunk.size]
    decide)
  have both := first.push (response := b) (by
    simp [Matches, a, b, sample, payload, Hydra.Evaluator.Journal.ReportChunk.size]
    decide)
  rangeArrows both [] [a, b] rfl

end HydraDocs.RangeDiagramData
