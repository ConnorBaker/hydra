module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraEvaluationApi.Journal
public import HydraSessions.EndpointSteps

/-!
One consumer's pull protocol for a single evaluation attempt. A page can carry
the producer's end marker while the consumer still has reports to read. The
marker bounds the report positions and supplies the outcome. Coverage, durable
cursor advancement, and correspondence to the transport belong to separate
contracts.
-/

namespace Hydra.Protocol.EvaluationPages

open Cslib Cslib.StatefulProcesses
open Hydra.Evaluator.Journal (Attempt Page ReadResult Terminal)

variable {Source Report Outcome : Type}

/-- The consumer's next unread ordinal and the marker retained for this attempt. -/
public structure Cursor (Source Outcome : Type) where
  /-- The identified invocation and attempt. -/
  attempt : Attempt
  /-- The immutable evaluation source expected by the consumer. -/
  source : Source
  /-- The next report ordinal for this consumer. -/
  ordinal : Nat
  /-- The first terminal marker the consumer accepted. -/
  terminal : Option (Terminal Outcome)

/-- Before the first read, the consumer expects ordinal zero and has no marker. -/
public def Cursor.initial (attempt : Attempt) (source : Source) : Cursor Source Outcome :=
  ⟨attempt, source, 0, none⟩

/-- Advance past the reports in a page and retain the first marker. -/
public def Cursor.advance (cursor : Cursor Source Outcome) (page : Page Source Report Outcome) :
    Cursor Source Outcome :=
  { cursor with
    ordinal := cursor.ordinal + page.reports.size
    terminal := cursor.terminal.or page.terminal }

/-- A terminal marker and every declared report position have been accounted for. -/
public def Cursor.Drained (cursor : Cursor Source Outcome) : Prop :=
  ∃ marker, cursor.terminal = some marker ∧ cursor.ordinal = marker.reportCount

/-- Recover the exact retained count from a drained cursor. -/
public theorem Cursor.drained_iff (cursor : Cursor Source Outcome) :
    cursor.Drained ↔ ∃ marker, cursor.terminal = some marker ∧ cursor.ordinal = marker.reportCount :=
  Iff.rfl

/-- The contract for a page replying to a request at the consumer's exact cursor. -/
public structure Accepts (cursor : Cursor Source Outcome) (limit : Nat)
    (page : Page Source Report Outcome) : Prop where
  /-- The page identifies the requested attempt. -/
  sameAttempt : page.attempt = cursor.attempt
  /-- The page identifies the expected evaluation source. -/
  sameSource : page.source = cursor.source
  /-- The echoed starting ordinal agrees with the request. -/
  sameStart : page.start = cursor.ordinal
  /-- At most the requested number of reports are returned. -/
  withinLimit : page.reports.size ≤ limit
  /-- The first report starts at the cursor and the reports have consecutive ordinals. -/
  contiguous : ∀ index : Fin page.reports.size,
    (page.reports[index]).ordinal = cursor.ordinal + index.val
  /-- A repeated marker agrees with the first marker. -/
  sameTerminal : ∀ previous current, cursor.terminal = some previous →
    page.terminal = some current → current = previous
  /-- The page advances at most to the exclusive terminal count when one is known. -/
  withinTerminal : ∀ marker, (cursor.advance page).terminal = some marker →
    (cursor.advance page).ordinal ≤ marker.reportCount
  /-- A retained report at the requested cursor must appear in the page. -/
  includesUnread : ∀ marker, (cursor.advance page).terminal = some marker →
    cursor.ordinal < marker.reportCount → 0 < page.reports.size

/-- An accepted empty page with a known marker is already at its terminal count. -/
public theorem Accepts.empty_drained {cursor : Cursor Source Outcome} {limit : Nat}
    {page : Page Source Report Outcome} (accepted : Accepts cursor limit page)
    (empty : page.reports.size = 0) {marker : Terminal Outcome}
    (known : (cursor.advance page).terminal = some marker) : (cursor.advance page).Drained := by
  have noGap : marker.reportCount ≤ cursor.ordinal := Nat.le_of_not_gt fun gap => by
    have unread := accepted.includesUnread marker known gap
    simp [empty] at unread
  have within := accepted.withinTerminal marker known
  exact ⟨marker, known, Nat.le_antisymm within (by simpa [Cursor.advance, empty] using noGap)⟩

/-- A reply that tells the consumer why the requested cursor is unavailable. -/
public inductive Unavailable where
  /-- The reader does not know the attempt. -/
  | unknown
  /-- The available prefix is shorter than the requested cursor. -/
  | ahead (next : Nat)
  /-- Retention has removed the requested prefix. -/
  | expired (firstAvailable : Nat)

/-- The phases of a consumer's page session. -/
public inductive Phase (Source Outcome : Type) where
  /-- The cursor is ready for a pull. -/
  | ready (cursor : Cursor Source Outcome)
  /-- A bounded pull awaits its reply. -/
  | awaiting (cursor : Cursor Source Outcome) (limit : Nat)
  /-- Transport failure leaves the same cursor ready for a retry. -/
  | retry (cursor : Cursor Source Outcome)
  /-- The authority replied that the requested cursor is unavailable. -/
  | unavailable (cursor : Cursor Source Outcome) (reason : Unavailable)
  /-- The consumer reached the retained marker's exclusive count. -/
  | ended (cursor : Cursor Source Outcome)

/-- Every phase retains the consumer's attempt, source, and position. -/
public def Phase.cursor : Phase Source Outcome → Cursor Source Outcome
  | .ready cursor | .awaiting cursor _ | .retry cursor | .unavailable cursor _ | .ended cursor => cursor

/-- Requests, replies and failure observations indexed by their exact phases. -/
public inductive Message (Report : Type) : Phase Source Outcome → Phase Source Outcome → Type where
  /-- Start a pull at the current cursor with a positive report limit. -/
  | pull (cursor : Cursor Source Outcome) (limit : Nat) (positive : 0 < limit) :
      Message Report (.ready cursor) (.awaiting cursor limit)
  /-- Retry from the same cursor after a transport failure. -/
  | retryPull (cursor : Cursor Source Outcome) (limit : Nat) (positive : 0 < limit) :
      Message Report (.retry cursor) (.awaiting cursor limit)
  /-- Consume a page while discovery remains open or reports still need to be drained. -/
  | more (cursor : Cursor Source Outcome) (limit : Nat) (page : Page Source Report Outcome)
      (accepted : Accepts cursor limit page) (drainPending : ¬ (cursor.advance page).Drained) :
      Message Report (.awaiting cursor limit) (.ready (cursor.advance page))
  /-- Consume a page that brings the cursor exactly to the retained terminal count. -/
  | finish (cursor : Cursor Source Outcome) (limit : Nat) (page : Page Source Report Outcome)
      (accepted : Accepts cursor limit page) (drained : (cursor.advance page).Drained) :
      Message Report (.awaiting cursor limit) (.ended (cursor.advance page))
  /-- Observe a transport error and retain the request's cursor. -/
  | transportFailure (cursor : Cursor Source Outcome) (limit : Nat) :
      Message Report (.awaiting cursor limit) (.retry cursor)
  /-- Receive a reply for an unknown attempt. -/
  | unknownAttempt (cursor : Cursor Source Outcome) (limit : Nat) :
      Message Report (.awaiting cursor limit) (.unavailable cursor .unknown)
  /-- Receive the shorter available bound when the requested cursor is ahead. -/
  | offsetAhead (cursor : Cursor Source Outcome) (limit available : Nat)
      (ahead : available < cursor.ordinal) :
      Message Report (.awaiting cursor limit) (.unavailable cursor (.ahead available))
  /-- Receive the first available ordinal after the requested cursor has expired. -/
  | expired (cursor : Cursor Source Outcome) (limit firstAvailable : Nat)
      (expired : cursor.ordinal < firstAvailable) :
      Message Report (.awaiting cursor limit) (.unavailable cursor (.expired firstAvailable))

/-- A phase transition supported by a typed communication or failure observation. -/
public abbrev Step (Report : Type) (before after : Phase Source Outcome) : Prop :=
  Nonempty (Message Report before after)

/-- Reachability within one consumer's finite session. -/
public abbrev Path (Report : Type) (before after : Phase Source Outcome) : Prop :=
  Relation.ReflTransGen (Step Report) before after

/-- Consuming a page leaves the attempt and source fixed and advances the ordinal
by exactly the number of reports. The terminal marker consumes no ordinal. -/
public theorem Cursor.advance_cursor (cursor : Cursor Source Outcome)
    (page : Page Source Report Outcome) :
    (cursor.advance page).attempt = cursor.attempt ∧
    (cursor.advance page).source = cursor.source ∧
    (cursor.advance page).ordinal = cursor.ordinal + page.reports.size := ⟨rfl, rfl, rfl⟩

/-- An empty page with no retained or new marker gives the consumer the same
cursor and leaves it able to make a new pull. -/
public theorem Cursor.empty_running (cursor : Cursor Source Outcome)
    (page : Page Source Report Outcome) (retained : cursor.terminal = none)
    (empty : page.reports.size = 0) (running : page.terminal = none) :
    cursor.advance page = cursor ∧ ¬ (cursor.advance page).Drained := by
  constructor
  · cases cursor
    simp_all [advance]
  · simp [advance, Drained, retained, running]

/-- A finite path preserves source and attempt and never rewinds its consumed cursor. -/
private theorem Message.preserves_cursor {before after : Phase Source Outcome}
    (message : Message Report before after) :
    after.cursor.attempt = before.cursor.attempt ∧ after.cursor.source = before.cursor.source ∧
      before.cursor.ordinal ≤ after.cursor.ordinal := by
  cases message <;> simp [Phase.cursor, Cursor.advance]

/-- A finite path preserves source and attempt and never rewinds its consumed cursor. -/
public theorem Path.preserves_cursor {before after : Phase Source Outcome}
    (path : Path Report before after) :
    after.cursor.attempt = before.cursor.attempt ∧ after.cursor.source = before.cursor.source ∧
      before.cursor.ordinal ≤ after.cursor.ordinal := by
  induction path with
  | refl => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | tail _ step ih =>
    obtain ⟨message⟩ := step
    have progress := message.preserves_cursor
    exact ⟨progress.1.trans ih.1, progress.2.1.trans ih.2.1, ih.2.2.trans progress.2.2⟩

/-- A session that begins ready can reach an ended phase only after counting
every ordinal declared by the retained terminal marker. -/
public theorem Path.ended_drained {start cursor : Cursor Source Outcome}
    (path : Path Report (.ready start) (.ended cursor)) : cursor.Drained := by
  cases path with
  | tail _ step =>
    obtain ⟨message⟩ := step
    cases message with
    | finish _ _ _ _ drained => exact drained

/-- The end of a read from position zero retains its initial attempt and source. -/
public theorem Path.ended_original_binding {attempt : Attempt} {source : Source}
    {cursor : Cursor Source Outcome}
    (path : Path Report (.ready (.initial attempt source)) (.ended cursor)) :
    cursor.attempt = attempt ∧ cursor.source = source :=
  ⟨path.preserves_cursor.1, path.preserves_cursor.2.1⟩

/-- The two parties to a pull. -/
public inductive Role where
  /-- The report consumer. -/
  | consumer
  /-- The authority serving one evaluator's journal. -/
  | journal
  deriving DecidableEq

/-- The request arguments and the reply supplied by the journal. -/
public inductive Payload (Source Report Outcome : Type) where
  /-- Request a finite slice starting at the given ordinal of the attempt. -/
  | pull (attempt : Attempt) (start limit : Nat)
  /-- Receive the successful call's journal response. -/
  | reply (result : ReadResult Source Report Outcome)

/-- Extract the response of an awaiting phase. Transport failure supplies no reply. -/
public def Message.response {cursor : Cursor Source Outcome} {limit : Nat} {after : Phase Source Outcome} :
    Message Report (.awaiting cursor limit) after → Option (ReadResult Source Report Outcome)
  | .more _ _ page _ _ | .finish _ _ page _ _ => some (.page page)
  | .transportFailure .. => none
  | .unknownAttempt .. => some .unknown
  | .offsetAhead _ _ next _ => some (.offsetAhead next)
  | .expired _ _ firstAvailable _ => some (.expired firstAvailable)

/-- Local signature for each participant in `EvaluationPages`. -/
public abbrev localSig (Source Report Outcome : Type) : Mech.LocalSig :=
  EndpointSteps.uniformLocalSig Unit (Payload Source Report Outcome)

/-- Network signature for `EvaluationPages`. -/
public abbrev sig (Source Report Outcome : Type) : Mech.Sig Role :=
  EndpointSteps.uniformSig Role Unit (Payload Source Report Outcome)

/-- The single local state variable of each participant. -/
public abbrev cell {Source Report Outcome : Type} :
    (localSig Source Report Outcome).Var (Payload Source Report Outcome) :=
  EndpointSteps.uniformVar ()

/-- The CSLib global syntax for one request and its reply. -/
public abbrev Choreography (Source Report Outcome : Type) :=
  Languages.Mech.Choreography Role (sig Source Report Outcome) Empty Empty

/-- The successful communication branch of a page call, including an unavailable reply. -/
public def exchange (cursor : Cursor Source Outcome) (limit : Nat)
    (answer : ReadResult Source Report Outcome) : Choreography Source Report Outcome :=
  .pre (.com .consumer (.val (.pull cursor.attempt cursor.ordinal limit)) .journal cell)
    (.pre (.com .journal (.val (.reply answer)) .consumer cell) .nil)

/-- A role-local synchronous process. -/
public abbrev Endpoint (Source Report Outcome : Type) :=
  Process Role (localSig Source Report Outcome) Empty Empty

/-- Project the straight-line literal communications of the exchange. -/
public def project (role : Role) : Choreography Source Report Outcome → Option (Endpoint Source Report Outcome)
  | .nil => some .nil
  | .pre (.com sender (.val value) receiver ⟨_, rfl⟩) rest => do
    if sender = receiver then none else
      let next ← project role rest
      if role = sender then pure (.pre (.sendValue receiver (.val value)) next)
      else if role = receiver then pure (.pre (.recvValue sender cell) next)
      else pure next
  | _ => none

/-- The role programs of the pull obtained by endpoint projection. -/
public def endpoints (cursor : Cursor Source Outcome) (limit : Nat)
    (answer : ReadResult Source Report Outcome) (role : Role) : Endpoint Source Report Outcome :=
  (project role (exchange cursor limit answer)).get (by cases role <;> rfl)

/-- The synchronous network configurations for the page exchange. -/
public abbrev Configuration (Source Report Outcome : Type) :=
  Cfg Role (sig Source Report Outcome) Empty Empty

/-- Concrete communication labels for the page exchange. -/
public abbrev Label (_Source _Report _Outcome : Type) :=
  Cfg.TrLabel.{0} Role Empty

/-- The CSLib network semantics for the projected endpoints. -/
public def endpointLts (Source Report Outcome : Type) :
    LTS (Configuration Source Report Outcome) (Label Source Report Outcome) :=
  Cfg.lts

/-- The projected network delivers the exact bounded request and returned response.
Both endpoints terminate after the two synchronous communications. -/
public theorem exchange_trace (cursor : Cursor Source Outcome) (limit : Nat)
    (answer : ReadResult Source Report Outcome) :
    let request := Payload.pull (Source := Source) (Report := Report) (Outcome := Outcome)
      cursor.attempt cursor.ordinal limit
    ∃ final, (endpointLts Source Report Outcome).MTr
      ⟨endpoints cursor limit answer, fun _ _ => request⟩
      [.com .consumer .journal request, .com .journal .consumer (.reply answer : Payload Source Report Outcome)] final ∧
      final.store .consumer () = .reply answer ∧ ∀ role, final.net role = .nil := by
  let request : Payload Source Report Outcome := .pull cursor.attempt cursor.ordinal limit
  let initial : Configuration Source Report Outcome := ⟨endpoints cursor limit answer, fun _ _ => request⟩
  let requested : Configuration Source Report Outcome :=
    ⟨fun | .consumer => .pre (.recvValue .journal cell) .nil
          | .journal => .pre (.sendValue .consumer (.val (Payload.reply answer))) .nil,
      initial.store[⟨Role.journal, cell⟩ := request]⟩
  let final : Configuration Source Report Outcome :=
    ⟨fun _ => .nil, requested.store[⟨Role.consumer, cell⟩ := Payload.reply answer]⟩
  have first : (endpointLts Source Report Outcome).Tr initial (.com .consumer .journal request) requested :=
    .com (.com .pre .pre (by funext role; cases role <;> rfl)) (.val request) rfl
  have second : (endpointLts Source Report Outcome).Tr requested
      (.com .journal .consumer (.reply answer : Payload Source Report Outcome)) final :=
    .com (.com .pre .pre (by funext role; cases role <;> rfl)) (.val (Payload.reply answer)) rfl
  exact ⟨final, .stepL first (.stepL second .refl), rfl, fun _ => rfl⟩

end Hydra.Protocol.EvaluationPages
