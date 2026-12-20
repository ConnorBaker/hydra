module

public import HydraEvaluationSession.Protocol.RangeSession.Global
public import HydraEvaluationLaws.ReportRanges.Session
import all HydraEvaluation.ReportRanges
import all HydraEvaluationSession.Protocol.EvaluationPages

namespace Hydra.Evaluator.ReportRanges

open Hydra.Protocol.RangeSession
open Journal (Page)

variable {r : Request} {fs : List Fragment} {s : Session r} {page : Page ByteArray ByteArray ByteArray}

private theorem sizes (trace : Trace r fs s) :
    (fs = [] ∧ s = Session.start r) ∨
    ∃ h, s.header = some h ∧ ∀ before response after, replies fs = before ++ response :: after →
      response.2.header.size = h.size ∧ (before ≠ [] → response.2.offset < response.2.header.size) := by
  induction trace with
  | start => exact .inl ⟨rfl, rfl⟩
  | @step prior next f fs _ accepted ih =>
    right
    unfold Session.accept at accepted
    split at accepted
    · rename_i valid
      cases accepted
      refine ⟨_, rfl, ?_⟩
      intro before response after eq
      have app : replies fs ++ [(f.echo, f.chunk)] = before ++ response :: after := by
        simpa [replies] using eq
      cases after using List.reverseRecOn with
      | nil =>
        obtain ⟨rfl, pair⟩ := List.append_inj' app rfl
        cases pair
        rcases ih with ⟨rfl, rfl⟩ | ⟨h, hdr, _⟩
        · simp [Session.start, replies]
        · simp [Session.valid, hdr, Header.agrees, and_assoc] at valid
          simp [hdr]
          grind
      | append_singleton later last =>
        rw [← List.cons_append, ← List.append_assoc] at app
        have cut := List.append_inj_left' app rfl
        rcases ih with ⟨rfl, rfl⟩ | ⟨h, hdr, old⟩
        · simp [replies] at cut
        · simpa [hdr] using old _ _ _ cut
    · contradiction

/-- Completion of the reducer forces a common total, even when the
first response covers zero bytes. -/
public theorem Trace.complete (trace : Trace r fs s) (done : s.finish = some page) :
    Complete (replies fs) := by
  obtain ⟨_, first, later, split, _⟩ := trace.projected done
  refine ⟨by simp [split], ?_⟩
  rcases sizes trace with ⟨rfl, _⟩ | ⟨h, hdr, old⟩
  · simp [replies] at split
  unfold Session.finish at done
  rw [hdr] at done
  simp only at done
  split at done
  · rename_i full
    rw [trace.ranges.2, eq_of_beq full]
    exact old
  · contradiction

namespace History

open Journal (BlobChunks ReadResult ReportHeader Terminal)

variable {ε : Type} {read : Nat → IO (Except ε Fragment)}
    {handler : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray)} {metadata : Nat}
    {initial after : World} {fuel : Nat} {invalid : String → ε} {echo : Option String}
    {result : ReadResult ByteArray ByteArray ByteArray}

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
    (calls : Calls r read initial fs s after) (done : s.finish = some page) :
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
      · rw [(Session.checked accepted).2.2.2.1]
        exact wire _ _ _ _ returned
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

end History

open Hydra.Protocol.EvaluationPages (Cursor)

/-- One byte of a two-byte report can satisfy both local projections
and run the projected network to termination. The reader still needs
a second call. -/
public theorem premature :
    ∃ (r : Request) (f : Fragment) (s : Session r) (p : Page ByteArray ByteArray ByteArray),
      Trace r [f] s ∧ s.finish = none ∧
      Projected r [f] p ∧ PageExchange ⟨r.attempt, p.source, r.ordinal, none⟩ p ∧
      Exchanges (messages r.authority r.attempt r.ordinal r.limit (replies [f]))
        (labels r.authority r.attempt r.ordinal r.limit (replies [f])) ∧
      ¬ Complete (replies [f]) := by
  let q : Request := ⟨some "A", ⟨2, 3⟩, 7, 1⟩
  let x : Fragment := ⟨q.authority, ⟨q.attempt, 7, 0, ⟨2, .empty⟩, none, ⟨#[1]⟩⟩⟩
  let partialPage : Page ByteArray ByteArray ByteArray :=
    ⟨q.attempt, .empty, 7, #[⟨7, ⟨#[1]⟩⟩], none⟩
  let t : Session q := ⟨some ⟨.empty, 2, none⟩, ⟨#[1]⟩, none⟩
  have one : Trace q [x] t := .step .start (by
    simp [Session.accept, Session.start, Session.valid, q, x, t]
    constructor <;> rfl)
  refine ⟨q, x, t, partialPage, one, rfl, ⟨one.ranges.1, _, [], rfl, rfl⟩,
    page_exchange ⟨rfl, rfl, rfl, by decide, ?_, ?_, ?_, ?_⟩, exchanges _ _ _ _ _, ?_⟩
  · intro i
    have eq : i = ⟨0, by decide⟩ := Fin.ext (by
      change i.val = 0
      have hi : i.val < 1 := i.isLt
      omega)
    subst i
    rfl
  · simp
  · simp [partialPage, Cursor.advance]
  · simp [partialPage]
  · intro full
    have wrong : 2 = 1 := (full.size [] (x.echo, x.chunk) [] rfl).1
    contradiction

end Hydra.Evaluator.ReportRanges
