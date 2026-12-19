module

public import HydraPlacementRpcLaws.Grpc.Upload.Allocation
import all HydraPlacement.Upload
import all HydraPlacementLaws.Protocol.PlacementUpload.Global
import all HydraPlacementRpc.Grpc.Upload.Lifetime
import all HydraPlacementRpc.Grpc.Upload.Table
import all HydraPlacementRpcLaws.Grpc.Upload.History

/-! The handler may have received another call first. An acknowledged
Append must either extend the input or match an entire stored page. -/

namespace Hydra.Scheduler.Grpc.Upload.Server

open Hydra.Protocol.Placement.Upload
  (Header Page assemble assemble_position positioned positioned_unique)
open Lifetime (Entries)
open Relation (ReflTransGen)
open hydra_scheduler_v1 (UploadAck UploadInputPage)
open Read (World)

variable {token : String} {policy : Policy} {before after : Entries}
  {offset now charged n touched : Nat} {pages : Array Page} {header : Header}
  {snapshot : Snapshot} {rows : List Snapshot.Request}

/-- Input requests on the wire, with precisely the batch encoding used by the client. -/
public def batch (token : String) (snapshot : Snapshot) (offset : Nat) (rows : List Snapshot.Request) :
    UploadInputPage := ⟨token, toString offset, Client.encode snapshot rows⟩

/-- A successful atomic edit runs its operation on the swept table. -/
public theorem commit_ok {op : Edit α} {reply : α}
    (ok : op.commit policy now before = (.ok reply, after)) :
    op.run policy now (Lifetime.sweep before now policy.idleMs) = .ok (reply, after) := by
  simp only [Edit.commit] at ok
  split at ok
  · cases ok
  · cases ok; assumption

private theorem position_ok {pos : Nat} (ok : position (toString offset) = .ok pos) :
    pos = offset := by
  unfold position at ok
  split at ok
  · split at ok
    · rename_i canonical
      cases ok
      exact Nat.repr_injective (beq_iff_eq.mp canonical)
    · cases ok
  · cases ok

private theorem stored {reply : UploadAck} {bytes : Nat}
    (ok : (Edit.append (batch token snapshot offset rows)
      bytes).commit policy now before = (.ok reply, after))
    (codec : Grpc.decodeRequestBatch header.resources (Client.encode snapshot rows) =
      .ok rows.toArray)
    (found : after[token]? = some ⟨header, touched, .receiving charged n pages⟩) :
    (⟨offset, rows⟩ : Page) ∈ pages := by
  have hit := commit_ok ok
  generalize Lifetime.sweep before now policy.idleMs = table at hit
  cases get : entry table token with
  | error => simp only [batch, Edit.run, get, bind, Except.bind] at hit; contradiction
  | ok e =>
    cases pos : position (toString offset) with
    | error => simp only [batch, Edit.run, get, pos, bind, Except.bind] at hit; contradiction
    | ok i =>
      obtain rfl := position_ok pos
      rcases e with ⟨h, t, phase⟩
      cases phase with
      | planning | finished =>
        simp only [batch, Edit.run, get, pos, bind, Except.bind] at hit; contradiction
      | receiving cost k prior =>
        cases data : Grpc.decodeRequestBatch h.resources (Client.encode snapshot rows) with
        | error =>
          simp only [batch, Edit.run, get, pos, data, Except.mapError, bind, Except.bind] at hit
          contradiction
        | ok requests =>
          simp only [batch, Edit.run, get, pos, data, Except.mapError, bind, Except.bind] at hit
          repeat' first | contradiction | split at hit
          all_goals
            cases hit
            rw [Std.HashMap.getElem?_insert_self] at found
            cases found
            rw [codec] at data
            cases data
          all_goals try simp
          rename_i replay
          obtain ⟨p, found, equal⟩ := (Option.any_eq_true _ _).mp replay
          have mem := Array.mem_of_find?_eq_some found
          simpa [of_decide_eq_true equal] using mem

variable {inputs : List (List Snapshot.Request)}

/-- Pair the successive client partitions with committed Append edits
on their exact generated messages. Other callers and retries may
interleave, including same-key appends in the same generation. -/
public def Appended (policy : Policy) (token : String) (snapshot : Snapshot) :
    Nat → Entries → List (List Snapshot.Request) → Entries → Prop
  | _, first, [], last => ReflTransGen (Edit.Change policy token) first last
  | offset, first, rows :: rest, last =>
    let wire := batch token snapshot offset rows
    ∃ prior now next reply,
      ReflTransGen (Edit.Change policy token) first prior ∧
      (Edit.append wire wire.encode.size).commit policy now prior = (.ok reply, next) ∧
      Appended policy token snapshot (offset + rows.length) next rest last

/-- The matched input operations also form one ordinary edit history. -/
public theorem Appended.changes (paired : Appended policy token snapshot offset before inputs after) :
    ReflTransGen (Edit.Change policy token) before after := by
  induction inputs generalizing before offset with
  | nil => exact paired
  | cons rows rest ih =>
    obtain ⟨_, _, _, _, prior, committed, more⟩ := paired
    exact (prior.tail (.accepted _ (commit_ok committed) (fun h => h))).trans (ih more)

private theorem Appended.present
    (paired : Appended policy token snapshot offset before inputs after)
    (codec : ∀ rows ∈ inputs, Grpc.decodeRequestBatch header.resources
      (Client.encode snapshot rows) = .ok rows.toArray)
    (found : after[token]? = some ⟨header, touched, .receiving charged n pages⟩) :
    positioned offset inputs ⊆ pages.toList := by
  induction inputs generalizing before offset with
  | nil => simp [positioned]
  | cons rows rest ih =>
    obtain ⟨_, _, _, _, _, committed, more⟩ := paired
    obtain ⟨_, _, _, _, seen, kept⟩ := Edit.history_keeps more.changes _ _ _ _ _ found
    have member := kept _ (stored committed (codec rows (by simp)) seen)
    rw [positioned, List.cons_subset]
    exact ⟨by simpa using member, ih more (fun p hp => codec p (by simp [hp]))⟩

private theorem closed {held : Entries}
    (ok : (Edit.close ⟨token, toString snapshot.requests.size⟩).commit policy now after =
      (.ok (header, .compute pages), held)) :
    ∃ t cost,
      after[token]? = some ⟨header, t, .receiving cost header.requestCount pages⟩ := by
  have accepted := commit_ok ok
  generalize tab : Lifetime.sweep after now policy.idleMs = seen at accepted
  cases get : entry seen token with
  | error => simp only [Edit.run, get, bind, Except.bind] at accepted; contradiction
  | ok e =>
    cases pos : position (toString snapshot.requests.size) with
    | error => simp only [Edit.run, get, pos, bind, Except.bind] at accepted; contradiction
    | ok extent =>
      cases permit : Lifetime.finish now extent e with
      | error => simp only [Edit.run, get, pos, permit, bind, Except.bind] at accepted; contradiction
      | ok pair =>
        rcases pair with ⟨action, updated⟩
        simp only [Edit.run, get, pos, permit, bind, Except.bind] at accepted
        cases accepted
        obtain ⟨extentEq, ⟨cost, receiving⟩, _⟩ := Lifetime.finish_compute_iff.mp permit
        rw [extentEq] at receiving
        rcases e with ⟨h, t, phase⟩
        change phase = .receiving cost h.requestCount pages at receiving
        cases receiving
        unfold entry at get
        split at get
        · cases get
          rename_i found
          rw [← tab, Lifetime.lookup_sweep] at found
          cases key : after[token]? with
          | none => simp [key] at found
          | some v =>
            simp only [key, Option.filter] at found
            split at found
            · exact ⟨_, _, found⟩
            · contradiction
        · contradiction

/-- Fixed information carried by the client's generated Begin message. -/
public def common (snapshot : Snapshot) : Header :=
  ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩

private theorem allocated_at {opened chargedAtBegin : Nat} {reply : UploadAck} {start : Entries}
    (issued : (Edit.begin token header chargedAtBegin).commit policy opened start =
      (.ok reply, before)) :
    before[token]? = some ⟨header, opened, .receiving chargedAtBegin 0 #[]⟩ := by
  have ok := commit_ok issued
  simp only [Edit.run, bind, Except.bind] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases ok
  exact Std.HashMap.getElem?_insert_self

/-- Even before any solve, the permit names exactly the submitted header
and input partition. An interleaved Append may have stored a page first. -/
public theorem Appended.assembled {opened chargedAtBegin : Nat} {reply : UploadAck}
    {start held : Entries}
    (paired : Appended policy token snapshot 0 before inputs after)
    (order : inputs.flatten = snapshot.requests.toList)
    (codec : ∀ rows ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
      (Client.encode snapshot rows) = .ok rows.toArray)
    (issued : (Edit.begin token (common snapshot) chargedAtBegin).commit policy opened start =
      (.ok reply, before))
    (permit : (Edit.close ⟨token, toString snapshot.requests.size⟩).commit policy now after =
      (.ok (header, .compute pages), held)) :
    header = common snapshot ∧
      pages.toList = Hydra.Protocol.Placement.Upload.position inputs ∧
      (∀ rows ∈ inputs, 0 < rows.length) ∧ assemble header pages.toList = some snapshot := by
  obtain ⟨_, _, found⟩ := closed (snapshot := snapshot) permit
  obtain ⟨hdr, _, parts, stored, count, positive⟩ :=
    Edit.history_aligned (allocated_at issued) paired.changes found
  have present := paired.present (by rw [hdr]; exact codec) found
  rw [stored] at present
  have size : inputs.flatten.length = parts.flatten.length := by
    simpa only [order, common, Array.length_toList, hdr] using count
  have eq := positioned_unique (inputs := inputs) (parts := parts) (n := 0) positive size present
  rw [← eq] at stored positive
  refine ⟨hdr, stored, positive, ?_⟩
  rw [hdr, stored]
  exact assemble_position snapshot inputs (by rw [order, Array.toArray_toList])

/-- The close guard alone trusts the cursor. Without a history, it can
hand off a page starting at one, which assembly then rejects. -/
public theorem untracked_gap (request : Snapshot.Request) (now : Nat) :
    let h : Header := ⟨"h", #[], 1⟩
    let input : Array Page := #[⟨1, [request]⟩]
    Lifetime.finish now 1 ⟨h, now, .receiving 1 1 input⟩ = .ok (.compute input, ⟨h, now, .planning⟩) ∧
      assemble h input.toList = none := by
  exact ⟨rfl, rfl⟩

end Hydra.Scheduler.Grpc.Upload.Server

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload
open Read (World)
open Lifetime (Entries)
open Relation (ReflTransGen)

/-- Handler computation through publication. The continuation connects
the resulting table to the ordered Read observations. -/
public def Server.Execution (policy : Policy) (planner : Server.Planner)
    (call : Read.Call) (token : String) (snapshot : Snapshot)
    (inputs : List (List Snapshot.Request)) (startRead : World) (extent : Nat)
    (first last : World) (rows : Array ByteArray)
    (continuation : Header → Entries → List Observation → Entries → Prop) : Prop :=
  ∃ start opened reply before after started header pages held next completed
    published events final,
    (Edit.begin token (common snapshot) (Client.header snapshot).encode.size).commit policy
      opened start = (.ok reply, before) ∧
    Appended policy token snapshot 0 before inputs after ∧
    (Edit.close ⟨token, toString snapshot.requests.size⟩).commit policy started after =
      (.ok (header, .compute pages), held) ∧
    solve planner policy.retainedBytes header pages first = .ok (.ok rows) last ∧
    ReflTransGen (Edit.Change policy token) held next ∧
    (Edit.publish token (.ok rows)).commit policy completed next = (.ok (.ok rows), published) ∧
    continuation header published events final ∧
    Paired call token snapshot startRead extent events

/-- Delivery evidence for the original computing Finish. The network
pairs the generated calls to these committed operations, including
the Begin header and the ordered Read copies. No precondition on the
assembled input, planner decision or truthful zero count is included. -/
public def Server.Executed (policy : Policy) (planner : Server.Planner)
    (call : Read.Call) (token : String) (snapshot : Snapshot)
    (inputs : List (List Snapshot.Request)) (startRead : World) (extent : Nat)
    (first last : World) (rows : Array ByteArray) : Prop :=
  Execution policy planner call token snapshot inputs startRead extent first last rows
    (fun _ => History policy token)

/-- From concrete paired edits, ordered partition and codec premises
derive the solver input and recover exactly the witnessed decision
if and only if Finish did not suppress a nonempty result. -/
public theorem Server.Executed.recovery_iff {policy : Policy} {planner : Server.Planner}
    {call : Read.Call} {token : String} {snapshot : Snapshot}
    {inputs : List (List Snapshot.Request)} {startRead lastRead : World} {extent : Nat}
    {first last : World} {rows : Array ByteArray} {plan : Snapshot.Plan}
    (execution : Executed policy planner call token snapshot inputs startRead extent first last rows)
    (order : inputs.flatten = snapshot.requests.toList)
    (inputCodec : ∀ part ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
      (Client.encode snapshot part) = .ok part.toArray)
    (read : Read.readPlan call token snapshot extent startRead = .ok (.ok plan) lastRead)
    (outputCodec : ∀ candidate, planner snapshot first = .ok (.ok candidate) last →
      snapshot.Valid candidate → Delivery.Codec snapshot candidate) :
    planner snapshot first = .ok (.ok plan) last ↔ (extent = 0 → rows.size = 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, issued, paired, permit, solved,
    edits, committed, history, responses⟩ := execution
  obtain ⟨_, _, _, assembled⟩ := paired.assembled order inputCodec issued permit
  exact History.recovery_iff (commit_ok permit) assembled solved edits
    (commit_ok committed) history responses read outputCodec

/-- A successful native caller supplies the ordered partitions and the
Release attempt. If those calls are paired to one handler execution and
zero is truthful, the caller and service share a projected dialogue
for exactly the decision computed on the submitted snapshot. -/
public theorem Client.run_transcript {endpoint : Endpoint} {deadline : Nat}
    {snapshot : Snapshot} {limits : Envelope.Limits} {before after : World}
    {plan : Snapshot.Plan}
    (ok : run endpoint deadline snapshot limits before = .ok (.ok plan) after) :
    ∃ token extent inputs outputs startRead lastRead,
      Calls endpoint deadline snapshot before token extent inputs outputs after ∧
      inputs.flatten = snapshot.requests.toList ∧
      Read.Trace (endpoint deadline) token snapshot 0 startRead outputs lastRead ∧
      Response.reconstruct token snapshot extent outputs = .ok plan ∧
      Cleanup endpoint deadline token lastRead after ∧
      let events := Session.history snapshot token extent inputs (outputs.map (·.rows.toList)) plan
      (Session.caller snapshot).MTr .ready events (.done plan) ∧
      ∀ policy planner first last rows,
      Server.Executed policy planner (endpoint deadline) token snapshot inputs startRead extent
        first last rows →
      (∀ part ∈ inputs, Grpc.decodeRequestBatch snapshot.resources (Client.encode snapshot part) =
        .ok part.toArray) →
      (∀ candidate, planner snapshot first = .ok (.ok candidate) last →
        snapshot.Valid candidate → Delivery.Codec snapshot candidate) →
      (extent = 0 → rows.size = 0) →
      planner snapshot first = .ok (.ok plan) last ∧
      (Global.service (fun s p => planner s first = .ok (.ok p) last) snapshot plan).MTr .ready
        events (.done plan) ∧ Global.Projects snapshot events := by
  obtain ⟨_, token, extent, startRead, lastRead, submitted, read, cleanup⟩ := run_success ok
  obtain ⟨outputs, trace, decoded⟩ := Read.readPlan_trace read
  obtain ⟨inputs, order, calls, client⟩ := submitted.ordered trace decoded cleanup
  refine ⟨_, _, _, _, _, _, calls, order, trace, decoded, cleanup, client, ?_⟩
  intro policy planner first last rows executed input output zero
  have ran := (executed.recovery_iff order input read output).mpr zero
  have service := (Global.lift_trace (produces := fun s p => planner s first = .ok (.ok p) last)
    (retained := plan) client ⟨ran, rfl⟩).1
  exact ⟨ran, service, (Global.exchange_trace service).2.2⟩

end Hydra.Scheduler.Grpc.Upload
