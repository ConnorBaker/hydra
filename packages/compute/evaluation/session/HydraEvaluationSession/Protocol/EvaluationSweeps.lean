module

public import HydraEvaluationSession.Protocol.AsyncEvaluationStart
import all HydraEvaluationSession.Protocol.EvaluationStart
import all HydraEvaluationSession.Protocol.EvaluationPages

/-!
A scheduler revisits one exact grant. A still-open settlement check can lead
to a new Start session even after a confirmed begin. Independently, a report
consumer can retry the checkpoint of an unavailable read. This is a finite
observation model. A page event denotes acceptance at the checkpoint, after
any required registration. Grant checks, durable commits and the correspondence
between physical calls and these session identities remain adapter obligations.
The two observers do not establish a common order for the underlying effects.
In particular a page can arrive before the caller hears its first admission.
-/

namespace Hydra.Protocol.EvaluationSweeps

open Cslib
open Hydra.Evaluator.Journal (Attempt Page)
open EvaluationStart (Request Admission observesWith)
open EvaluationPages (Cursor Accepts)
open AsyncEvaluationStart (Envelope dispatch)

variable {Profile Binding Report Outcome : Type}

/-- The caller retains an attributed request and the exact profile it selected. -/
public structure Plan (Profile Binding : Type) where
  /-- The immutable attempt, profile, expected binding and operation token. -/
  request : Request Profile Binding
  /-- The evaluator inventory consulted by each begin. -/
  profiles : Profile → Option Binding
  /-- The profile binding selected before operation attribution. -/
  binding : Binding
  /-- The caller requires the selected profile binding. -/
  expected : request.expectedBinding = some binding
  /-- The evaluator inventory agrees with that requirement. -/
  configured : profiles request.profile = some binding
  /-- Compute the recorded source from the profile binding and operation token. -/
  journalBinding : Binding → Option ByteArray → Binding

/-- The checkpoint includes the first observed marker. The Start generation
distinguishes call zero in different sessions. Confirmation records knowledge,
so a cut before confirmation leaves open both possible journal outcomes. -/
public structure State (Binding Outcome : Type) where
  /-- The identity of the next fresh Start session. -/
  generation : Nat
  /-- Whether the caller has ever observed an admission for this request. -/
  confirmed : Bool
  /-- The next unread position and any retained terminal marker. -/
  cursor : Cursor Binding Outcome

/-- The report sweep and the settlement check need not see Start's reply. -/
public inductive Event (Profile Binding Report Outcome : Type) where
  /-- The caller received an admission in this Start session. -/
  | start (generation : Nat) (sent : Request Profile Binding) (answer : Admission)
  /-- The named Start session ended without a confirmed outcome. -/
  | startCut (generation : Nat) (sent : Request Profile Binding)
  /-- An open settlement observation. This supplies no proof of release. -/
  | pending
  /-- The journal reported an unknown attempt for this bounded pull. -/
  | unknown (limit : Nat)
  /-- The bounded pull ended without a reply. -/
  | readCut (limit : Nat)
  /-- The consumer accepted a page at its current checkpoint. -/
  | page (limit : Nat) (value : Page Binding Report Outcome)

variable {plan : Plan Profile Binding} {s t : State Binding Outcome}
  {e : Event Profile Binding Report Outcome}

/-- Apply the deployment's binding function to the retained token. No
injectivity assumption is made about that function. -/
@[expose] public def Plan.source (plan : Plan Profile Binding) : Binding :=
  plan.journalBinding plan.binding plan.request.operation

/-- The initial checkpoint or a recovered one must identify this grant's journal. -/
@[expose] public def Plan.Aligned (plan : Plan Profile Binding) (s : State Binding Outcome) : Prop :=
  s.cursor.attempt = plan.request.attempt ∧ s.cursor.source = plan.source

/-- Each Start session has its own observation pair. Retention between a
confirmation and a later begin is an explicit assumption about the journal.
A failed read closes only its local session. A later sweep reopens at the
same checkpoint, unless another accepted page has advanced it. -/
public inductive Step (plan : Plan Profile Binding) (s : State Binding Outcome) :
    Event Profile Binding Report Outcome → State Binding Outcome → Prop where
  /-- Confirm a fresh begin or replay against the retained journal binding. -/
  | start (answer : Admission) (before after : Attempt → Option Binding)
      (retained : s.confirmed = true → before plan.request.attempt = some plan.source)
      (heard : observesWith plan.journalBinding plan.profiles before after plan.request (.accepted answer)) :
      Step plan s (.start s.generation plan.request answer) { s with generation := s.generation + 1, confirmed := true }
  /-- Retire this generation without changing earlier observations. -/
  | startCut : Step plan s (.startCut s.generation plan.request) { s with generation := s.generation + 1 }
  /-- Keep both observations intact while settlement remains open. -/
  | pending : Step plan s .pending s
  /-- Keep the checkpoint when the journal does not recognize the attempt. -/
  | unknown (limit : Nat) (positive : 0 < limit) (active : ¬ s.cursor.Drained) :
      Step plan s (.unknown limit) s
  /-- A failed read leaves the next sweep at precisely the same cursor. -/
  | readCut (limit : Nat) (positive : 0 < limit) (active : ¬ s.cursor.Drained) :
      Step plan s (.readCut limit) s
  /-- Advance by exactly the accepted rows and retain the first marker. -/
  | page (limit : Nat) (value : Page Binding Report Outcome) (positive : 0 < limit)
      (active : ¬ s.cursor.Drained) (accepted : Accepts s.cursor limit value) :
      Step plan s (.page limit value) { s with cursor := s.cursor.advance value }

/-- A finite interleaving of independently scheduled sessions for this grant. -/
@[expose] public def sweeps (plan : Plan Profile Binding) :
    LTS (State Binding Outcome) (Event Profile Binding Report Outcome) := ⟨Step plan⟩

/-- Each successful Start expands into a fresh asynchronous session. Its
local call zero is scoped by the outer generation. The concrete begin
observation records the originally requested binding, including attribution. -/
public theorem fresh_start {n : Nat} {sent : Request Profile Binding} {answer : Admission}
    (step : (sweeps (Report := Report) plan).Tr s (.start n sent answer) t) :
    n = s.generation ∧ sent = plan.request ∧ t.generation = n + 1 ∧ t.cursor = s.cursor ∧
      ∃ before after : Attempt → Option Binding,
        let observed : AsyncAuthorityCall.Observation (Request Profile Binding) EvaluationStart.Reply :=
          fun call => fun request reply => call = 0 ∧
            observesWith plan.journalBinding plan.profiles before after request reply
        (dispatch.transport sent observed).MTr .ready
          [.submit 0, .confirm (Envelope.forStart sent 0 answer)] (.complete 0 answer) ∧
        after sent.attempt = some plan.source := by
  cases step with
  | start answer before after _ heard =>
    refine ⟨rfl, rfl, rfl, rfl, before, after, ?_, ?_⟩
    · exact .stepL AsyncAuthorityCall.Step.submit
        (.stepL (AsyncAuthorityCall.Step.confirm ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, heard⟩) .refl)
    · exact EvaluationStart.expected_journal_binding_recorded _ _ _ _ _ _ plan.expected heard

/-- A lost Start reply retires its own session and provides no admission.
It cannot erase a previously observed confirmation. -/
public theorem fresh_cut {n : Nat} {sent : Request Profile Binding}
    (step : (sweeps (Report := Report) plan).Tr s (.startCut n sent) t) :
    n = s.generation ∧ sent = plan.request ∧ t.generation = n + 1 ∧
      t.confirmed = s.confirmed ∧ t.cursor = s.cursor ∧
      ∀ observed, (dispatch.transport sent observed).MTr .ready [.submit 0, .cut 0] (.uncertain 0) := by
  cases step
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ =>
    .stepL AsyncAuthorityCall.Step.submit (.stepL (AsyncAuthorityCall.Step.cut 0) .refl)⟩

/-- A second successful Start under the retained history must be historical. -/
public theorem confirmed_replays {n : Nat} {sent : Request Profile Binding} {answer : Admission}
    (known : s.confirmed = true)
    (step : (sweeps (Report := Report) plan).Tr s (.start n sent answer) t) :
    answer = .existing := by
  cases step with
  | start answer before after retained heard =>
    cases answer with
    | existing => rfl
    | admitted =>
      obtain ⟨_, _, _, empty, _⟩ := heard
      have conflict : none = some plan.source := empty.symm.trans (retained known)
      contradiction

/-- One typed page session, including the exact response or transport cut. -/
@[expose] public def Pull (cursor : Cursor Binding Outcome) (limit : Nat)
    (reply : Option (Hydra.Evaluator.Journal.ReadResult Binding Report Outcome))
    (final : EvaluationPages.Phase Binding Outcome) : Prop :=
  EvaluationPages.Step Report (.ready cursor) (.awaiting cursor limit) ∧
    ∃ message : EvaluationPages.Message Report (.awaiting cursor limit) final,
      message.response = reply

/-- An unknown reply ends the current local session. Another sweep can
issue a new pull from precisely that unavailable phase's cursor. -/
public theorem unknown_session {limit : Nat}
    (step : (sweeps (Report := Report) plan).Tr s (.unknown limit) t) :
    Pull (Report := Report) s.cursor limit (some .unknown) (.unavailable t.cursor .unknown) ∧ t = s := by
  cases step with
  | unknown _ positive _ => exact ⟨⟨⟨.pull _ _ positive⟩, .unknownAttempt _ _, rfl⟩, rfl⟩

/-- A transport cut supplies no reply and leaves the same checkpoint. -/
public theorem cut_session {limit : Nat}
    (step : (sweeps (Report := Report) plan).Tr s (.readCut limit) t) :
    Pull (Report := Report) s.cursor limit none (.retry t.cursor) ∧ t = s := by
  cases step with
  | readCut _ positive _ => exact ⟨⟨⟨.pull _ _ positive⟩, .transportFailure _ _, rfl⟩, rfl⟩

/-- A fresh successful pull uses the existing page session, including its
drain condition and all of the acceptance checks. -/
public theorem page_session {limit : Nat} {value : Page Binding Report Outcome}
    (step : (sweeps plan).Tr s (.page limit value) t) :
    Pull s.cursor limit (some (.page value)) (.ready t.cursor) ∨
      Pull s.cursor limit (some (.page value)) (.ended t.cursor) := by
  cases step with
  | page _ _ positive _ accepted =>
    by_cases done : (s.cursor.advance value).Drained
    · exact .inr ⟨⟨.pull _ _ positive⟩, .finish _ _ _ accepted done, rfl⟩
    · exact .inl ⟨⟨.pull _ _ positive⟩, .more _ _ _ accepted done, rfl⟩

/-- Count only the rows of accepted pages. -/
@[expose] public def Event.rows : Event Profile Binding Report Outcome → Nat
  | .page _ value => value.reports.size
  | _ => 0

/-- Every finite interleaving keeps the grant binding, advances by exactly
the accepted row count and retains the first terminal marker. -/
public theorem checkpoint {events : List (Event Profile Binding Report Outcome)}
    (aligned : plan.Aligned s) (trace : (sweeps plan).MTr s events t) :
    plan.Aligned t ∧ t.cursor.ordinal = s.cursor.ordinal + (events.map Event.rows).sum ∧
      ∀ marker, s.cursor.terminal = some marker → t.cursor.terminal = some marker := by
  induction trace with
  | refl => exact ⟨aligned, rfl, fun _ h => h⟩
  | @stepL a event b rest c first _ ih =>
    have next : plan.Aligned b := by cases first <;> exact aligned
    obtain ⟨last, count, markers⟩ := ih next
    refine ⟨last, ?_, fun marker old => markers marker ?_⟩
    · cases first <;> simp [count, Event.rows, Cursor.advance, Nat.add_assoc]
    · cases first <;> simp [Cursor.advance, old]

/-- Neither a different binding nor a skipped starting ordinal is accepted,
even after any number of intervening Starts, unavailable reads or cuts. -/
public theorem reject_page {events : List (Event Profile Binding Report Outcome)}
    (aligned : plan.Aligned s) (trace : (sweeps plan).MTr s events t)
    {value : Page Binding Report Outcome} {limit : Nat} {next : State Binding Outcome}
    (wrong : value.source ≠ plan.source ∨ value.attempt ≠ plan.request.attempt ∨
      value.start ≠ s.cursor.ordinal + (events.map Event.rows).sum) :
    ¬ (sweeps plan).Tr t (.page limit value) next := by
  obtain ⟨⟨attempt, source⟩, count, _⟩ := checkpoint aligned trace
  intro step
  cases step with
  | page _ _ _ _ accepted =>
    rcases wrong with bad | bad | bad
    · exact bad (accepted.sameSource.trans source)
    · exact bad (accepted.sameAttempt.trans attempt)
    · exact bad (accepted.sameStart.trans count)

/-- Every later sweep retains the first confirmation and cannot reuse a
previous generation. This also holds across unavailable reads and cuts. -/
public theorem retained {events : List (Event Profile Binding Report Outcome)}
    (trace : (sweeps plan).MTr s events t) :
    s.generation ≤ t.generation ∧ (s.confirmed = true → t.confirmed = true) := by
  induction trace with
  | refl => exact ⟨Nat.le_refl _, id⟩
  | stepL first _ ih =>
    refine ⟨Nat.le_trans ?_ ih.1, fun known => ih.2 ?_⟩
    · cases first <;> simp
    · cases first <;> first | exact known | rfl

/-- A different expected binding cannot be substituted even if the proposed
Start reuses the same profile, attempt, operation and current generation. -/
public theorem reject_start {sent : Request Profile Binding} {answer : Admission} {n : Nat}
    (wrong : sent.expectedBinding ≠ some plan.binding) :
    ¬ (sweeps (Report := Report) plan).Tr s (.start n sent answer) t := by
  intro step
  exact wrong ((fresh_start step).2.1 ▸ plan.expected)

/-- After a first admission, an open settlement observation can precede
another Start. This consumes two separate sessions at the same checkpoint. -/
public theorem admitted_pending_existing (plan : Plan Profile Binding) (s : State Binding Outcome)
    (fresh : s.confirmed = false) :
    (sweeps (Report := Report) plan).MTr s
      [.start s.generation plan.request .admitted, .pending,
       .start (s.generation + 1) plan.request .existing]
      { s with generation := s.generation + 2, confirmed := true } := by
  have permitted : plan.request.permits plan.binding := by
    intro expected same
    exact Option.some.inj (plan.expected.symm.trans same)
  let journal : Attempt → Option Binding := fun _ => some plan.source
  exact .stepL (.start .admitted (fun _ => none) journal (by simp [fresh])
      ⟨plan.binding, plan.configured, permitted, rfl, rfl⟩)
    (.stepL .pending (.stepL (.start .existing journal journal (fun _ => rfl)
      ⟨plan.binding, plan.configured, permitted, rfl, rfl⟩) .refl))

/-- A new pull can accept the next page after an unknown attempt. There
is no assumption that the independent Start caller has heard a reply. -/
public theorem unknown_then_page (plan : Plan Profile Binding) (s : State Binding Outcome)
    (active : ¬ s.cursor.Drained) (first limit : Nat) (initial : 0 < first) (positive : 0 < limit)
    (value : Page Binding Report Outcome) (accepted : Accepts s.cursor limit value) :
    (sweeps plan).MTr s [.unknown first, .page limit value] { s with cursor := s.cursor.advance value } :=
  .stepL (.unknown first initial active) (.stepL (.page limit value positive active accepted) .refl)

end Hydra.Protocol.EvaluationSweeps
