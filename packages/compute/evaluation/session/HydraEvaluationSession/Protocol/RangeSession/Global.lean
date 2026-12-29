module

public import HydraEvaluationSession.Protocol.RangeSession
public import HydraSessions.Dialogue

namespace Hydra.Protocol.RangeSession

open Hydra.Evaluator.Journal (Attempt)
open Cslib.StatefulProcesses Hydra.Sessions

/-- Stop exactly at the advertised length. A noninitial request must
still have a byte to read. The empty report requires one response. -/
public structure Complete (xs : List Reply) : Prop where
  /-- Every pull observes at least offset zero. -/
  started : xs ≠ []
  /-- A common total and no further calls after reaching that total. -/
  size : ∀ before response after, xs = before ++ response :: after →
    response.2.header.size = (payload xs).size ∧ (before ≠ [] → response.2.offset < response.2.header.size)

variable {authority : Option String} {attempt : Attempt} {ordinal limit : Nat}
  {xs before after : List Reply} {response : Reply}

/-- A final response fills the remaining interval. Every earlier call
makes strict progress and leaves a nonempty interval for its successor. -/
public theorem Complete.progress (full : Complete xs)
    (checks : Rounds authority attempt ordinal limit xs)
    (split : xs = before ++ response :: after) :
    let endPos := response.2.offset + response.2.bytes.size
    (endPos = response.2.header.size ↔ after = []) ∧
    (response.2.bytes.size = 0 → before = [] ∧ after = [] ∧ response.2.header.size = 0) := by
  have total := full.size _ _ _ split
  obtain ⟨_, _, _, offset, positive, within, len⟩ := checks.at_position split
  have last : response.2.offset + response.2.bytes.size = response.2.header.size ↔ after = [] := by
    cases after with
    | nil =>
      rw [total.1, offset, split]
      simp [payload, List.foldl_append]
    | cons next rest =>
      have pos : xs = (before ++ [response]) ++ next :: rest := by simp [split]
      have lt := (full.size _ _ _ pos).2 (by simp)
      rw [(checks.at_position pos).2.2.2.1, (full.size _ _ _ pos).1, ← total.1] at lt
      have size : (payload (before ++ [response])).size =
          (payload before).size + response.2.bytes.size := by simp [payload, List.foldl_append]
      simp only [List.cons_ne_nil, iff_false]
      rw [offset]
      exact ne_of_lt (size ▸ lt : (payload before).size + response.2.bytes.size < response.2.header.size)
  refine ⟨last, fun zero => ?_⟩
  have beginAt : before = [] := by
    by_contra h
    have smaller := total.2 h
    omega
  have head : response.2.offset = 0 := by simp [offset, beginAt, payload]
  exact ⟨beginAt, last.mp (by omega), by omega⟩

/-- The finite successful transcript. Its literal choreography alone
does not check header consistency or authenticate the responding host. -/
public inductive Message where
  /-- One bounded request. -/
  | request (call : Call)
  /-- The authority echo and returned range. -/
  | reply (answer : Reply)

/-- The reader sends each request and the journal sends each answer. -/
@[expose] public def sender : Message → Dialogue.Role
  | .request _ => .client
  | .reply _ => .service

/-- Recover the call paired with a reply. The offset is independently
checked against the prefix of earlier bytes by `Rounds`. -/
@[expose] public def messages (authority : Option String) (attempt : Attempt)
    (ordinal limit : Nat) (xs : List Reply) : List Message :=
  xs.flatMap fun x =>
    [.request ⟨authority, attempt, ordinal, x.2.offset, limit⟩, .reply x]

/-- A successful range conversation couples the caller's acceptance
with an independent service relation at each call. This is a necessary
projection. It does not implement the reader's cross-call header checks. -/
public structure Conversation (service : Call → Reply → Prop)
    (authority : Option String) (attempt : Attempt) (ordinal limit : Nat)
    (xs : List Reply) : Prop where
  /-- Every call is made at the accumulated byte length. -/
  checked : Rounds authority attempt ordinal limit xs
  /-- The final response exhausts the report. -/
  complete : Complete xs
  /-- Every paired call and answer satisfies the service relation. -/
  served : ∀ x ∈ xs, service ⟨authority, attempt, ordinal, x.2.offset, limit⟩ x

/-- Canonical communications at the two projected endpoints. -/
@[expose] public def labels (authority : Option String) (attempt : Attempt)
    (ordinal limit : Nat) (xs : List Reply) : List (Cfg.TrLabel.{0} Dialogue.Role Empty) :=
  (messages authority attempt ordinal limit xs).map (Dialogue.spec sender).label

/-- Literal communications are executable, even without admissibility. -/
public theorem exchanges (authority : Option String) (attempt : Attempt)
    (ordinal limit : Nat) (xs : List Reply) :
    let ms := messages authority attempt ordinal limit xs
    (Dialogue.spec sender).Projects ms (Dialogue.exchange sender ms) :=
  (Dialogue.spec sender).projects _

variable {service : Call → Reply → Prop}

/-- Locate the actual request and reply at any cut of the transcript.
The server relation and client acceptance refer to that same request. -/
public theorem Conversation.at_cut (law : Conversation service authority attempt ordinal limit xs)
    {events : List (Cfg.TrLabel.{0} Dialogue.Role Empty)}
    {store : (Transcript.sig Dialogue.Role Message).Store}
    {final : Cfg Dialogue.Role (Transcript.sig Dialogue.Role Message) Empty Empty}
    (run : Cfg.lts.MTr
      ⟨(Dialogue.spec sender).endpoint (messages authority attempt ordinal limit xs), store⟩ events final)
    (done : ∀ role, final.net role = .nil)
    (split : xs = before ++ response :: after) :
    let q : Call := ⟨authority, attempt, ordinal, (payload before).size, limit⟩
    events =
      labels authority attempt ordinal limit before ++
        .com .client .service (.request q : Message) :: .com .service .client (.reply response : Message) ::
          labels authority attempt ordinal limit after ∧
    (RequestReply.caller q Matches).MTr .ready [.request q, .response response] (.accepted response) ∧
    service q response ∧
    (response.2.offset + response.2.bytes.size = response.2.header.size ↔ after = []) := by
  rw [(Dialogue.spec sender).completed_trace run done]
  have pos : response.2.offset = (payload before).size :=
    (law.checked.at_position split).2.2.2.1
  refine ⟨?_, law.checked _ _ _ split, ?_, (law.complete.progress law.checked split).1⟩
  · simp only [labels, messages, split, List.flatMap_append, List.flatMap_cons,
      List.map_append, List.cons_append, List.nil_append, List.map_cons, pos]
    rfl
  · exact pos ▸ law.served response (by simp [split])

private def sample (authority : Option String) : Reply :=
  (authority, ⟨⟨9, 0⟩, 0, 0, ⟨1, .empty⟩, none, ⟨#[1]⟩⟩)

private theorem admissible (a : Option String) :
    Conversation Matches a ⟨9, 0⟩ 0 1 [sample a] := by
  have empty : Rounds a ⟨9, 0⟩ 0 1 [] := by
    intro _ _ _ eq
    simp at eq
  refine ⟨empty.push (by simp [sample, Matches, payload]; rfl), ⟨by simp, ?_⟩, ?_⟩
  · intro pre x post eq
    cases pre with
    | nil =>
      simp at eq
      obtain ⟨rfl, rfl⟩ := eq
      simp [sample, payload]
      rfl
    | cons => simp at eq
  · simp [Matches, sample]
    rfl

/-- Two individually admissible scripts can exchange messages even
when paired across different authorities. Literal receives accept the
other echo. The caller's range check rejects it. -/
public theorem crossed (a b : Option String) (diff : a ≠ b)
    (store : (Transcript.sig Dialogue.Role Message).Store) :
    ∃ chunk : Hydra.Evaluator.Journal.ReportChunk ByteArray ByteArray,
      let script := fun route => messages route ⟨9, 0⟩ 0 1 [(route, chunk)]
      let mixed := fun role => match role with
        | Dialogue.Role.client => (Dialogue.spec sender).endpoint (script a) .client
        | Dialogue.Role.service => (Dialogue.spec sender).endpoint (script b) .service
      Conversation Matches a ⟨9, 0⟩ 0 1 [(a, chunk)] ∧
      Conversation Matches b ⟨9, 0⟩ 0 1 [(b, chunk)] ∧
      ¬ Rounds a ⟨9, 0⟩ 0 1 [(b, chunk)] ∧
      ∃ final, Cfg.lts.MTr ⟨mixed, store⟩
        (labels a ⟨9, 0⟩ 0 1 [(b, chunk)]) final ∧ ∀ role, final.net role = .nil := by
  refine ⟨(sample a).2, ?_⟩
  intro script mixed
  refine ⟨admissible a, admissible b, ?_, ?_⟩
  · exact fun bad =>
      diff (bad.at_position (earlier := []) (later := []) (response := sample b) rfl).1.symm
  · have confused : mixed = (Dialogue.spec sender).endpoint (messages a ⟨9, 0⟩ 0 1 [sample b]) := by
      funext role
      cases role <;> rfl
    rw [confused]
    obtain ⟨final, run, _, done⟩ := (Dialogue.spec sender).trace (messages a ⟨9, 0⟩ 0 1 [sample b]) store
    exact ⟨final, run, done⟩

end Hydra.Protocol.RangeSession
