module

public import HydraPlacementSession.Protocol.PlacementUpload
public import HydraSessions.Dialogue
public import HydraPlacementSession.Protocol.Placement.Service

/-! A successful upload as observed by the placement caller. Each step
summarizes one logical call. Result pages carry selections in reply order.
A Release records an attempt, regardless of what the server observed. -/

namespace Hydra.Protocol.Placement.Upload.Session

open Cslib
open Hydra.Scheduler (Snapshot)

/-- The caller retains its snapshot through the whole exchange. The two
lists record ordered prefixes and are logical witnesses only. -/
public inductive Phase where
  /-- The original placement request is ready. -/
  | ready
  /-- Append complete requests on the handle returned by Begin. -/
  | sending (token : String) (sent : List Snapshot.Request)
  /-- Read selections up to the count reported by Finish. -/
  | reading (token : String) (extent : Nat) (selected : List Snapshot.Selection)
  /-- The caller returned validated advice after attempting cleanup. -/
  | done (plan : Snapshot.Plan)

/-- Successful exchanges with the service, ending in a local return after
attempting cleanup. Finish binds the reply extent, including zero. -/
public inductive Message (snapshot : Snapshot) : Phase → Phase → Type where
  /-- Begin binds the returned handle to this snapshot. -/
  | begin (token : String) : Message snapshot .ready (.sending token [])
  /-- A nonempty page advances to the next prefix of the original requests. -/
  | append (token : String) (sent rows : List Snapshot.Request) (positive : 0 < rows.length)
      (ordered : sent ++ rows <+: snapshot.requests.toList) :
      Message snapshot (.sending token sent) (.sending token (sent ++ rows))
  /-- Finish requires all input and declares the result count. -/
  | finish (token : String) (extent : Nat) (bound : extent ≤ snapshot.requests.size) :
      Message snapshot (.sending token snapshot.requests.toList) (.reading token extent [])
  /-- Read advances by exactly the returned selections within that count. -/
  | read (token : String) (extent : Nat) (selected rows : List Snapshot.Selection)
      (positive : 0 < rows.length) (bound : selected.length + rows.length ≤ extent) :
      Message snapshot (.reading token extent selected) (.reading token extent (selected ++ rows))
  /-- Validate the complete plan, attempt Release, and return the advice.
  There is no Release acknowledgment premise. -/
  | release (token : String) (plan : Snapshot.Plan) (id : plan.snapshotId = snapshot.id)
      (valid : snapshot.validate plan = .ok ()) :
      Message snapshot (.reading token plan.selected.size plan.selected.toList) (.done plan)

/-- Correlated logical calls. The plan in the final event is the caller's
return value. Only the handle is supplied for cleanup. -/
public inductive Event where
  /-- Submit the common header and observe the issued handle. -/
  | begin (header : Header) (token : String)
  /-- Send the next contiguous request page and observe its acknowledgment. -/
  | append (token id : String) (offset : Nat) (rows : List Snapshot.Request)
  /-- Seal the input count and observe the declared result extent. -/
  | finish (token id : String) (count extent : Nat)
  /-- Obtain selections at the requested cursor and fixed result extent. -/
  | read (token id : String) (offset extent : Nat) (rows : List Snapshot.Selection)
  /-- Attempt cleanup and return the locally validated plan. -/
  | release (token : String) (plan : Snapshot.Plan)

variable {snapshot : Snapshot} {before after : Phase} {events : List Event}

/-- The cursor is determined by prior rows and the handle by Begin. -/
public def Message.event : Message snapshot before after → Event
  | .begin token => .begin ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩ token
  | .append token sent rows .. => .append token snapshot.id sent.length rows
  | .finish token extent _ => .finish token snapshot.id snapshot.requests.size extent
  | .read token extent selected rows .. => .read token snapshot.id selected.length extent rows
  | .release token plan .. => .release token plan

/-- The caller's local session over logical observations. -/
public def caller (snapshot : Snapshot) : LTS Phase Event :=
  ⟨fun first event last => ∃ msg : Message snapshot first last, msg.event = event⟩

/-- A gap, an empty Append or a changed handle cannot count as progress. -/
public theorem append_exact {key token id : String} {offset : Nat}
    {sent rows : List Snapshot.Request}
    (step : (caller snapshot).Tr (.sending key sent) (.append token id offset rows) after) :
    token = key ∧ id = snapshot.id ∧ offset = sent.length ∧ 0 < rows.length ∧
      sent ++ rows <+: snapshot.requests.toList ∧ after = .sending key (sent ++ rows) := by
  obtain ⟨msg, eq⟩ := step
  cases msg with
  | append _ _ _ positive ordered => cases eq; exact ⟨rfl, rfl, rfl, positive, ordered, rfl⟩
  | finish => cases eq

/-- Reads keep the correlated extent and advance strictly. In particular,
a zero extent admits no Read, even one returning an empty page. -/
public theorem read_exact {key token id : String} {count extent offset : Nat}
    {selected rows : List Snapshot.Selection}
    (step : (caller snapshot).Tr (.reading key count selected)
      (.read token id offset extent rows) after) :
    token = key ∧ id = snapshot.id ∧ offset = selected.length ∧ extent = count ∧
      0 < rows.length ∧ offset + rows.length ≤ count ∧
      after = .reading key count (selected ++ rows) := by
  obtain ⟨msg, eq⟩ := step
  cases msg with
  | read _ _ _ _ positive bound => cases eq; exact ⟨rfl, rfl, rfl, rfl, positive, bound, rfl⟩
  | release => cases eq

/-- Both page transfers refine the awaiting phase. -/
public def Phase.project (snapshot : Snapshot) : Phase → Placement.Phase snapshot
  | .ready => .ready
  | .sending .. | .reading .. => .awaiting
  | .done plan => .accepted plan

/-- Begin exposes submission of the retained request. Cleanup exposes the
locally returned advice. The intermediate page calls are hidden. -/
public def Event.project (snapshot : Snapshot) : Event → Option Placement.Event
  | .begin .. => some (.request snapshot)
  | .release _ plan => some (.response plan)
  | _ => none

/-- Hiding page administration preserves every finite caller path,
including prefixes that have yet to return a plan. -/
public theorem project (trace : (caller snapshot).MTr before events after) :
    (Placement.caller snapshot).MTr (before.project snapshot)
      (events.filterMap (Event.project snapshot)) (after.project snapshot) := by
  induction trace with
  | refl => exact .refl
  | stepL first _ ih =>
    obtain ⟨msg, rfl⟩ := first
    cases msg with
    | begin => exact .stepL RequestReply.request_step ih
    | append | finish | read => exact ih
    | release _ plan _ valid => exact .stepL (RequestReply.response_step valid) ih

/-- Complete traces preserve feasibility for the original request.
Attributing the plan to a producer needs separate evidence. -/
public theorem accepted {plan : Snapshot.Plan}
    (trace : (caller snapshot).MTr .ready events (.done plan)) :
    events.filterMap (Event.project snapshot) = [.request snapshot, .response plan] ∧
    snapshot.Valid plan :=
  Placement.accepted_in_model (project trace)

/-- Input events up to any acknowledged page boundary. -/
public def appends (token id : String) (offset : Nat) : List (List Snapshot.Request) → List Event
  | [] => []
  | rows :: rest => .append token id offset rows :: appends token id (offset + rows.length) rest

private def reads (token id : String) (extent offset : Nat) :
    List (List Snapshot.Selection) → List Event
  | [] => []
  | rows :: rest => .read token id offset extent rows :: reads token id extent (offset + rows.length) rest

/-- The logical exchanges for the two ordered partitions, including the
result extent declared independently at Finish. -/
public def history (snapshot : Snapshot) (token : String) (extent : Nat)
    (inputs : List (List Snapshot.Request)) (outputs : List (List Snapshot.Selection))
    (plan : Snapshot.Plan) : List Event :=
  .begin ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩ token ::
    (appends token snapshot.id 0 inputs ++
      .finish token snapshot.id snapshot.requests.size extent ::
        (reads token snapshot.id extent 0 outputs ++ [.release token plan]))

variable {token : String} {extent : Nat} {plan : Snapshot.Plan}

/-- Ordered input partitions accepted by the existing assembler contain
exactly the original request sequence. -/
public theorem input_order {inputs : List (List Snapshot.Request)}
    (assembled : assemble ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩
      (position inputs) = some snapshot) : inputs.flatten = snapshot.requests.toList := by
  let offered : Snapshot := ⟨snapshot.id, snapshot.resources, inputs.flatten.toArray⟩
  have eq := (assemble_exact (assemble_position offered inputs rfl)).2.2.1.trans (assemble_exact assembled).2.2.1.symm
  simpa [offered] using congrArg Array.toList eq

/-- Each nonempty page advances the caller along an ordered prefix.
The continuation can stop before Finish. -/
public theorem append_trace {prefixRows sent : List Snapshot.Request}
    {inputs : List (List Snapshot.Request)}
    (ordered : sent ++ inputs.flatten = prefixRows)
    (prefixOf : prefixRows <+: snapshot.requests.toList)
    (positive : ∀ rows ∈ inputs, 0 < rows.length)
    (tail : (caller snapshot).MTr (.sending token prefixRows) events after) :
    (caller snapshot).MTr (.sending token sent)
      (appends token snapshot.id sent.length inputs ++ events) after := by
  induction inputs generalizing sent with
  | nil => simp at ordered; subst sent; exact tail
  | cons rows rest ih =>
    have eq : sent ++ rows ++ rest.flatten = prefixRows := by simpa using ordered
    refine .stepL ⟨.append token sent rows (positive rows (by simp))
      (List.IsPrefix.trans ⟨rest.flatten, eq⟩ prefixOf), rfl⟩ ?_
    simpa using ih eq (fun part hp => positive part (by simp [hp]))

private theorem read_trace {outputs : List (List Snapshot.Selection)}
    {selected : List Snapshot.Selection}
    (ordered : selected ++ outputs.flatten = plan.selected.toList)
    (positive : ∀ rows ∈ outputs, 0 < rows.length)
    (count : plan.selected.size = extent)
    (id : plan.snapshotId = snapshot.id) (valid : snapshot.validate plan = .ok ()) :
    (caller snapshot).MTr (.reading token extent selected)
      (reads token snapshot.id extent selected.length outputs ++ [.release token plan]) (.done plan) := by
  induction outputs generalizing selected with
  | nil => simp at ordered; subst selected extent; exact .stepL ⟨.release token plan id valid, rfl⟩ .refl
  | cons rows rest ih =>
    have eq : selected ++ rows ++ rest.flatten = plan.selected.toList := by simpa using ordered
    have length := congrArg List.length eq
    simp only [List.length_append, Array.length_toList] at length
    refine .stepL ⟨.read token extent selected rows (positive rows (by simp)) (by omega), rfl⟩ ?_
    simpa using ih eq (fun part hp => positive part (by simp [hp]))

/-- Any nonempty-page partition that assembles to the request and
reconstructs the validated plan realizes the same local session. -/
public theorem history_trace {inputs : List (List Snapshot.Request)}
    {outputs : List (List Snapshot.Selection)}
    (assembled : assemble ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩
      (position inputs) = some snapshot)
    (sent : ∀ rows ∈ inputs, 0 < rows.length)
    (bound : extent ≤ snapshot.requests.size)
    (received : ∀ rows ∈ outputs, 0 < rows.length)
    (ordered : plan.selected.toList = outputs.flatten)
    (count : plan.selected.size = extent)
    (id : plan.snapshotId = snapshot.id) (valid : snapshot.validate plan = .ok ()) :
    (caller snapshot).MTr .ready (history snapshot token extent inputs outputs plan) (.done plan) := by
  refine .stepL ⟨.begin token, rfl⟩ ?_
  refine append_trace (sent := []) (prefixRows := snapshot.requests.toList)
    (by simpa using input_order assembled) (by simp) sent ?_
  refine .stepL ⟨.finish token extent bound, rfl⟩ ?_
  exact read_trace (selected := []) (by simpa using ordered.symm) received count id valid

private theorem order_at_finish {sent : List Snapshot.Request} {offset : Nat}
    {inputs : List (List Snapshot.Request)}
    (trace : (caller snapshot).MTr (.sending token sent)
      (appends token snapshot.id offset inputs ++
        .finish token snapshot.id snapshot.requests.size extent :: events) after) :
    sent ++ inputs.flatten = snapshot.requests.toList := by
  induction inputs generalizing sent offset with
  | nil => cases trace with | stepL first _ => obtain ⟨msg, eq⟩ := first; cases msg <;> cases eq; simp
  | cons rows rest ih =>
    cases trace with | stepL first later => obtain ⟨_, _, _, _, _, rfl⟩ := append_exact first; simpa using ih later

/-- A complete session must have sent the original request list in order,
independently of the wire codec and the listener's table. -/
public theorem history_order {inputs : List (List Snapshot.Request)}
    {outputs : List (List Snapshot.Selection)}
    (trace : (caller snapshot).MTr .ready
      (history snapshot token extent inputs outputs plan) (.done plan)) :
    inputs.flatten = snapshot.requests.toList := by
  cases trace with | stepL first later => obtain ⟨msg, eq⟩ := first; cases msg; cases eq; simpa using order_at_finish later

end Hydra.Protocol.Placement.Upload.Session

/-! A delivered placement upload. The service refines the caller's logical
exchanges by committing to one proposal at Finish. Every Read must come
from that same proposal. The caller's cleanup attempt gives no evidence
of receipt, so it contributes no guaranteed rendezvous. This describes a
single successful dialogue. Raw retries, retention and handle generation
identity require separate adapter evidence. -/

namespace Hydra.Protocol.Placement.Upload.Global

open Cslib
open Hydra.Scheduler (Snapshot)
open Service (Producer)

/-- What a single retained result permits the service to return. -/
public def Supplies (produces : Producer) (snapshot : Snapshot) (retained : Snapshot.Plan) :
    Session.Event → Prop
  | .finish _ _ _ extent =>
    produces snapshot retained ∧ snapshot.validate retained = .ok () ∧ retained.snapshotId = snapshot.id ∧
      retained.selected.size = extent
  | .read _ _ offset _ rows =>
    rows = (retained.selected.toList.drop offset).take rows.length
  | _ => True

/-- The server-facing session of successful exchanges restricts the shared
request and response events to one producer result. -/
public def service (produces : Producer) (snapshot : Snapshot) (retained : Snapshot.Plan) :
    LTS Session.Phase Session.Event :=
  ⟨fun before event after =>
    (Session.caller snapshot).Tr before event after ∧ Supplies produces snapshot retained event⟩

/-- Before Finish no producer observation is required. While reading, the
caller has exactly a prefix of the retained selections. -/
public def Agrees (produces : Producer) (snapshot : Snapshot) (retained : Snapshot.Plan) :
    Session.Phase → Prop
  | .ready | .sending .. => True
  | .reading _ extent rows =>
    produces snapshot retained ∧ snapshot.validate retained = .ok () ∧ retained.snapshotId = snapshot.id ∧
    retained.selected.size = extent ∧ rows = retained.selected.toList.take rows.length
  | .done plan => produces snapshot retained ∧ plan = retained

variable {produces : Producer} {snapshot : Snapshot} {retained plan : Snapshot.Plan}
  {before after : Session.Phase} {event : Session.Event} {events : List Session.Event}

private theorem forward (step : (service produces snapshot retained).Tr before event after)
    (prior : Agrees produces snapshot retained before) :
    Agrees produces snapshot retained after := by
  obtain ⟨⟨msg, rfl⟩, supply⟩ := step
  cases msg with
  | begin | append => trivial
  | finish =>
    obtain ⟨produced, valid, id, count⟩ := supply
    exact ⟨produced, valid, id, count, by simp⟩
  | read _ _ selected rows _ _ =>
    obtain ⟨produced, valid, id, count, eq⟩ := prior
    change rows = (retained.selected.toList.drop selected.length).take rows.length at supply
    exact ⟨produced, valid, id, count, by rw [List.length_append, List.take_add, ← eq, ← supply]⟩
  | release _ p name checked =>
    obtain ⟨produced, valid, id, count, eq⟩ := prior
    have rows : p.selected = retained.selected := Array.toList_inj.mp (by
      rw [Array.length_toList, ← count] at eq; rwa [← Array.length_toList, List.take_length] at eq)
    exact ⟨produced, by cases p; cases retained; exact congrArg₂ Snapshot.Plan.mk (name.trans id.symm) rows⟩

/-- Every finite path is a caller path and preserves the service guarantee. -/
public theorem project (path : (service produces snapshot retained).MTr before events after) :
    (Session.caller snapshot).MTr before events after ∧
      (Agrees produces snapshot retained before → Agrees produces snapshot retained after) := by
  induction path with
  | refl => exact ⟨.refl, id⟩
  | stepL step _ ih => exact ⟨.stepL step.1 ih.1, ih.2 ∘ forward step⟩

private theorem backward (step : (Session.caller snapshot).Tr before event after)
    (later : Agrees produces snapshot retained after) :
    Agrees produces snapshot retained before ∧ Supplies produces snapshot retained event := by
  obtain ⟨msg, rfl⟩ := step
  cases msg with
  | begin | append => exact ⟨trivial, trivial⟩
  | finish => exact ⟨trivial, later.1, later.2.1, later.2.2.1, later.2.2.2.1⟩
  | read _ _ selected rows _ _ =>
    obtain ⟨produced, valid, id, count, eq⟩ := later
    refine ⟨⟨produced, valid, id, count, ?_⟩, ?_⟩
    · simpa [List.take_append_of_le_length (Nat.le_refl selected.length), List.take_take] using
        congrArg (List.take selected.length) eq
    · change rows = (retained.selected.toList.drop selected.length).take rows.length
      simpa [List.drop_take] using congrArg (List.drop selected.length) eq
  | release _ p name checked =>
    obtain ⟨produced, rfl⟩ := later
    exact ⟨⟨produced, checked, name, rfl, by simp⟩, trivial⟩

/-- A compatible observation at the end of any prefix reconstructs the
service evidence for every preceding response. -/
public theorem lift_trace (path : (Session.caller snapshot).MTr before events after)
    (later : Agrees produces snapshot retained after) :
    (service produces snapshot retained).MTr before events after ∧
      Agrees produces snapshot retained before := by
  induction path with
  | refl => exact ⟨.refl, later⟩
  | stepL step _ ih =>
    obtain ⟨tail, good⟩ := ih later
    obtain ⟨prior, supply⟩ := backward step good
    exact ⟨.stepL ⟨step, supply⟩ tail, prior⟩

/-- The service histories are exactly caller histories whose final proposal
was produced and validated for this snapshot. -/
public theorem completed_iff :
    (∃ retained, (service produces snapshot retained).MTr .ready events (.done plan)) ↔
      (Session.caller snapshot).MTr .ready events (.done plan) ∧
        Service.Delivered produces snapshot plan := by
  constructor
  · rintro ⟨retained, path⟩
    obtain ⟨client, compatible⟩ := project path
    obtain ⟨produced, rfl⟩ := compatible trivial
    exact ⟨client, (Service.exchange_iff ..).mpr ⟨produced, (Session.accepted client).2⟩⟩
  · rintro ⟨client, delivered⟩
    exact ⟨plan, (lift_trace client ⟨((Service.exchange_iff ..).mp delivered).1, rfl⟩).1⟩

/-- Feasible combinations of individually authentic pages are excluded
if no producer result contains the combination. -/
public theorem mixed_impossible (absent : ¬ produces snapshot plan) :
    ¬ (service produces snapshot retained).MTr .ready events (.done plan) := by
  intro path
  exact absent ((Service.exchange_iff ..).mp (completed_iff.mp ⟨retained, path⟩).2).1

/-- The logical requests and responses that must reach their destinations
for the modeled exchange. -/
public inductive Value where
  /-- Open with a snapshot header. -/
  | begin (header : Header)
  /-- Upload a nonempty request page. -/
  | append (token : String) (offset : Nat) (rows : List Snapshot.Request)
  /-- Seal the declared input count. -/
  | finish (token : String) (count : Nat)
  /-- Request the next page of the retained result. -/
  | read (token : String) (offset : Nat)
  /-- Confirm a Begin, Append or Finish range. -/
  | ack (token id : String) (offset extent : Nat)
  /-- Return a nonempty ordered selection page. -/
  | page (token id : String) (offset extent : Nat) (rows : List Snapshot.Selection)

/-- Requests and their corresponding responses travel in opposite directions. -/
@[expose] public def Value.sender : Value → Dialogue.Role
  | .ack .. | .page .. => .service
  | _ => .client

/-- Split each logical exchange into two communications. The final local
return includes a cleanup attempt whose receipt is unknown. -/
@[expose] public def messages (snapshot : Snapshot) (events : List Session.Event) : List Value :=
  events.flatMap fun
    | .begin header token =>
      [.begin header, .ack token header.id 0 header.requestCount]
    | .append token id offset rows =>
      [.append token offset rows, .ack token id (offset + rows.length) snapshot.requests.size]
    | .finish token id count extent =>
      [.finish token count, .ack token id 0 extent]
    | .read token id offset extent rows =>
      [.read token offset, .page token id offset extent rows]
    | .release .. => []

/-- A literal choreography for the delivered exchanges of one path. -/
@[expose] public def exchange (snapshot : Snapshot) (events : List Session.Event) : Dialogue.Global Value :=
  Dialogue.exchange Value.sender (messages snapshot events)

/-- The same message list projects to the caller and the service.
Their synchronous trace exists from arbitrary initial stores. This
property alone does not constrain which message lists are legal. -/
public def Projects (snapshot : Snapshot) (events : List Session.Event) : Prop :=
  let script := messages snapshot events
  let programs := Dialogue.endpoint Value.sender script
  (∀ role, Dialogue.project role (exchange snapshot events) = some (programs role)) ∧
    ∀ store : Dialogue.Store Value, ∃ final,
      (Dialogue.network Value).MTr ⟨programs, store⟩ (script.map (Dialogue.label Value.sender)) final ∧
        ∀ role, final.net role = .nil

/-- Each legal service path, including one that stops before all reads,
projects to the caller path and to both synchronous endpoint programs.
Here a shorter path gives its own terminating script. A cut in a longer
script instead leaves the suffix programs given by `Dialogue.residual`. -/
public theorem exchange_trace
    (path : (service produces snapshot retained).MTr .ready events after) :
    (Session.caller snapshot).MTr .ready events after ∧
      Agrees produces snapshot retained after ∧ Projects snapshot events := by
  obtain ⟨client, aligned⟩ := project path
  exact ⟨client, aligned trivial, Dialogue.endpoint_projection _ _, Dialogue.trace _ _⟩

end Hydra.Protocol.Placement.Upload.Global
