module

public import HydraSessions.RequestReply
public import HydraEvaluationSession.Protocol.EvaluationPages
import all HydraEvaluationSession.Protocol.EvaluationPages

/-! The reader sees one successful unary exchange per byte range.
Concatenation uses the actual returned lengths. The page consumer sees
a single request and reply for one ordinal, independent of byte limits. -/

namespace Hydra.Protocol.RangeSession

open Hydra.Evaluator.Journal (Attempt ReportChunk Page)
open EvaluationPages

/-- One request at an exact position in the logical journal. -/
public structure Call where
  /-- Logical authority when the route is qualified. -/
  authority : Option String
  /-- Producer of the retained report. -/
  attempt : Attempt
  /-- Position of the report within that attempt. -/
  ordinal : Nat
  /-- First requested byte within that report. -/
  offset : Nat
  /-- Maximum bytes to return. -/
  limit : Nat

/-- An authority echo and one reported byte range. -/
public abbrev Reply := Option String × ReportChunk ByteArray ByteArray

/-- Call-local checks. They neither bind other ranges nor identify the
contents of the authoritative journal. -/
@[expose] public def Matches (q : Call) (reply : Reply) : Prop :=
  reply.1 = q.authority ∧ reply.2.attempt = q.attempt ∧ reply.2.ordinal = q.ordinal ∧
    reply.2.offset = q.offset ∧ 0 < q.limit ∧ q.offset ≤ reply.2.header.size ∧
    reply.2.bytes.size = min q.limit (reply.2.header.size - q.offset)

/-- The bytes delivered in chronological order. -/
@[expose] public def payload (replies : List Reply) : ByteArray :=
  replies.foldl (fun prefixBytes reply => prefixBytes ++ reply.2.bytes) .empty

/-- Every split of the ordered observations locates a successful
request and reply at the byte cursor reached by the earlier replies.
This necessary projection does not enforce the
reader’s stopping rule or validate a common journal. -/
@[expose] public def Rounds (authority : Option String) (attempt : Attempt)
    (ordinal limit : Nat) (replies : List Reply) : Prop :=
  ∀ earlier response later, replies = earlier ++ response :: later →
    let q : Call := ⟨authority, attempt, ordinal, (payload earlier).size, limit⟩
    (RequestReply.caller q Matches).MTr .ready [.request q, .response response] (.accepted response)

variable {authority : Option String} {attempt : Attempt} {ordinal limit : Nat}
  {replies : List Reply} {response : Reply}

/-- A local accepted trace determines the reply's attribution and range. -/
public theorem Rounds.at_position (rounds : Rounds authority attempt ordinal limit replies)
    {earlier later : List Reply} (split : replies = earlier ++ response :: later) :
    Matches ⟨authority, attempt, ordinal, (payload earlier).size, limit⟩ response :=
  (RequestReply.accepted_trace (rounds _ _ _ split)).2

/-- Extend a chronological exchange only at the retained prefix size. -/
public theorem Rounds.push (rounds : Rounds authority attempt ordinal limit replies)
    (checked : Matches ⟨authority, attempt, ordinal, (payload replies).size, limit⟩ response) :
    Rounds authority attempt ordinal limit (replies ++ [response]) := by
  intro earlier reply later split
  cases later using List.reverseRecOn with
  | nil =>
    obtain ⟨rfl, eq⟩ := List.append_inj' split rfl
    cases eq
    exact RequestReply.response_trace checked
  | append_singleton rest last =>
    rw [← List.cons_append, ← List.append_assoc] at split
    exact rounds _ _ _ (List.append_inj_left' split rfl)

/-- The visible successful page exchange at a single ordinal, with both
the indexed message and its two projected endpoint communications. -/
@[expose] public def PageExchange (cursor : Cursor ByteArray ByteArray)
    (page : Page ByteArray ByteArray ByteArray) : Prop :=
  let request : Payload ByteArray ByteArray ByteArray := .pull cursor.attempt cursor.ordinal 1
  (∃ after, ∃ m : Message ByteArray (.awaiting cursor 1) after,
    m.response = some (.page page) ∧ after.cursor = cursor.advance page) ∧
  ∃ final, (endpointLts ByteArray ByteArray ByteArray).MTr
    ⟨endpoints cursor 1 (.page page), fun _ _ => request⟩
    [.com .consumer .journal request,
     .com .journal .consumer (.reply (.page page) : Payload ByteArray ByteArray ByteArray)] final ∧
      final.store .consumer () = .reply (.page page) ∧ ∀ role, final.net role = .nil

/-- The consumer may continue or finish according to the page count. -/
public theorem page_exchange {cursor : Cursor ByteArray ByteArray}
    {page : Page ByteArray ByteArray ByteArray} (accepted : Accepts cursor 1 page) :
    PageExchange cursor page := by
  refine ⟨?_, exchange_trace cursor 1 (.page page)⟩
  by_cases done : (cursor.advance page).Drained
  · exact ⟨_, .finish cursor 1 page accepted done, rfl, rfl⟩
  · exact ⟨_, .more cursor 1 page accepted done, rfl, rfl⟩

/-- The message index rules out exchanging even a well-shaped page
that contradicts this consumer's cursor. -/
public theorem page_exchange_iff {cursor : Cursor ByteArray ByteArray}
    {page : Page ByteArray ByteArray ByteArray} :
    PageExchange cursor page ↔ Accepts cursor 1 page := by
  constructor
  · rintro ⟨⟨_, msg, h, _⟩, _⟩
    cases msg <;> simp [Message.response] at h <;> cases h <;> assumption
  · exact page_exchange

end Hydra.Protocol.RangeSession
