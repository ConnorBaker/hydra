module

public import HydraSessions.Dialogue
public import HydraPlacementLaws.Protocol.PlacementUpload.Session
public import HydraPlacementSession.Protocol.Placement.Service
import all HydraPlacementLaws.Protocol.PlacementUpload.Session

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
    have rows : p.selected = retained.selected := by
      apply Array.toList_inj.mp
      rw [Array.length_toList, ← count] at eq
      rwa [← Array.length_toList, List.take_length] at eq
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
