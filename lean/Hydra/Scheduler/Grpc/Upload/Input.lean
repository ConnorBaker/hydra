import Hydra.Scheduler.Grpc.Upload.Allocation

/-! The handler may have received another call first. An acknowledged
Append must either extend the input or match an entire stored page. -/

namespace Hydra.Scheduler.Grpc.Upload.Server

open Hydra.Protocol.Placement.Upload (Header Page assemble assemble_exact assemble_page)
open Lifetime (Entries)
open Relation (ReflTransGen)
open hydra_scheduler_v1 (UploadAck UploadInputPage)
open Read (World)

variable {token : String} {policy : Policy} {before after : Entries}
  {offset now charged n touched : Nat} {pages : Array Page} {header : Header}
  {snapshot : Snapshot} {rows : List Snapshot.Request}

/-- Input requests on the wire, with precisely the batch encoding used by the client. -/
def batch (token : String) (snapshot : Snapshot) (offset : Nat) (rows : List Snapshot.Request) :
    UploadInputPage := ⟨token, toString offset, Client.encode snapshot rows⟩

/-- A successful atomic edit runs its operation on the swept table. -/
theorem commit_ok {op : Edit α} {reply : α}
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

variable {inputs : List (List Snapshot.Request)} {actual : Snapshot}

/-- Pair the successive client partitions with committed Append edits
on their exact generated messages. Other callers and retries may
interleave, including same-key appends in the same generation. -/
def Appended (policy : Policy) (token : String) (snapshot : Snapshot) :
    Nat → Entries → List (List Snapshot.Request) → Entries → Prop
  | _, first, [], last => ReflTransGen (Edit.Change policy token) first last
  | offset, first, rows :: rest, last =>
    let wire := batch token snapshot offset rows
    ∃ prior now next reply,
      ReflTransGen (Edit.Change policy token) first prior ∧
      (Edit.append wire wire.encode.size).commit policy now prior = (.ok reply, next) ∧
      Appended policy token snapshot (offset + rows.length) next rest last

/-- The matched input operations also form one ordinary edit history. -/
theorem Appended.changes (paired : Appended policy token snapshot offset before inputs after) :
    ReflTransGen (Edit.Change policy token) before after := by
  induction inputs generalizing before offset with
  | nil => exact paired
  | cons rows rest ih =>
    obtain ⟨_, _, _, _, prior, committed, more⟩ := paired
    exact (prior.tail (.accepted _ (commit_ok committed) (fun h => h))).trans (ih more)

private theorem Appended.prefix
    (paired : Appended policy token snapshot offset before inputs after)
    (codec : ∀ rows ∈ inputs, Grpc.decodeRequestBatch header.resources
      (Client.encode snapshot rows) = .ok rows.toArray)
    (found : after[token]? = some ⟨header, touched, .receiving charged n pages⟩)
    (assembled : assemble header pages.toList = some actual) :
    inputs.flatten <+: actual.requests.toList.drop offset := by
  induction inputs generalizing before offset with
  | nil => simp
  | cons rows rest ih =>
    obtain ⟨_, _, _, _, _, committed, more⟩ := paired
    obtain ⟨_, _, _, _, seen, kept⟩ := Edit.history_keeps more.changes _ _ _ _ _ found
    have member := kept _ (stored committed (codec rows (by simp)) seen)
    have part := assemble_page assembled (by simpa using member :
      (⟨offset, rows⟩ : Page) ∈ pages.toList)
    change rows <+: actual.requests.toList.drop offset at part
    obtain ⟨suffix, joined⟩ := part
    obtain ⟨tail, eq⟩ := ih more (fun p hp => codec p (by simp [hp]))
    rw [← List.drop_drop, ← joined] at eq
    simp at eq
    exact ⟨tail, by simpa [List.append_assoc, eq] using joined⟩

private theorem closed {held : Entries}
    (ok : (Edit.close ⟨token, toString snapshot.requests.size⟩).commit policy now after =
      (.ok (header, .compute pages), held)) :
    ∃ t cost n,
      after[token]? = some ⟨header, t, .receiving cost n pages⟩ := by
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
        obtain ⟨_, ⟨cost, receiving⟩, _⟩ := Lifetime.finish_compute_iff.mp permit
        rcases e with ⟨h, t, phase⟩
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
            · exact ⟨_, _, _, found⟩
            · contradiction
        · contradiction

/-- Fixed information carried by the client's generated Begin message. -/
def common (snapshot : Snapshot) : Header :=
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

private theorem same_snapshot
    (assembled : assemble (common snapshot) pages.toList = some actual)
    (same : snapshot.requests.toList <+: actual.requests.toList) :
    actual = snapshot := by
  obtain ⟨id, resources, _, extent⟩ := assemble_exact assembled
  change actual.requests.size = snapshot.requests.size at extent
  have equal : actual.requests = snapshot.requests := by
    obtain ⟨suffix, joined⟩ := same
    have length := congrArg List.length joined
    simp [extent] at length
    subst suffix
    simpa using congrArg List.toArray joined.symm
  rcases actual with ⟨_, _, _⟩
  rcases snapshot with ⟨_, _, _⟩
  simp [common] at id resources equal
  simp [id, resources, equal]

/-- The candidate assembled by a successful solve equals the submitted
snapshot. A matched Append can have found its page already stored.
The successful Begin fixes resources as well as the echoed ID and count. -/
theorem Appended.assembled {opened chargedAtBegin : Nat} {reply : UploadAck}
    {start held : Entries} {first finalWorld : World} {planner : Planner} {result : Array ByteArray}
    (paired : Appended policy token snapshot 0 before inputs after)
    (order : inputs.flatten = snapshot.requests.toList)
    (codec : ∀ rows ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
      (Client.encode snapshot rows) = .ok rows.toArray)
    (issued : (Edit.begin token (common snapshot) chargedAtBegin).commit policy opened start =
      (.ok reply, before))
    (permit : (Edit.close ⟨token, toString snapshot.requests.size⟩).commit policy now after =
      (.ok (header, .compute pages), held))
    (solved : solve planner policy.retainedBytes header pages first = .ok (.ok result) finalWorld) :
    header = common snapshot ∧ assemble header pages.toList = some snapshot := by
  have fresh := allocated_at issued
  obtain ⟨_, _, _, found⟩ := closed (snapshot := snapshot) permit
  obtain ⟨_, _, _, _, old, _⟩ := Edit.history_keeps paired.changes _ _ _ _ _ found
  rw [fresh] at old
  have hdr : header = common snapshot := congrArg Lifetime.Entry.header (Option.some.inj old).symm
  obtain ⟨actual, _, assembled, _⟩ := solve_ok solved
  have same := Appended.prefix (header := header) (pages := pages) paired
    (by rw [hdr]; exact codec) found assembled
  rw [order, List.drop_zero] at same
  have exactInput := same_snapshot (snapshot := snapshot) (pages := pages)
    (hdr ▸ assembled) same
  exact ⟨hdr, assembled.trans (congrArg some exactInput)⟩

end Hydra.Scheduler.Grpc.Upload.Server

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload
open Read (World)
open Lifetime (Entries)
open Relation (ReflTransGen)

/-- Handler computation through publication. The continuation connects
the resulting table to the ordered Read observations. -/
def Server.Execution (policy : Policy) (planner : Server.Planner)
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
def Server.Executed (policy : Policy) (planner : Server.Planner)
    (call : Read.Call) (token : String) (snapshot : Snapshot)
    (inputs : List (List Snapshot.Request)) (startRead : World) (extent : Nat)
    (first last : World) (rows : Array ByteArray) : Prop :=
  Execution policy planner call token snapshot inputs startRead extent first last rows
    (fun _ => History policy token)

/-- From concrete paired edits, ordered partition and codec premises
derive the solver input and recover exactly the witnessed decision
if and only if Finish did not suppress a nonempty result. -/
theorem Server.Executed.recovery_iff {policy : Policy} {planner : Server.Planner}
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
  have exactInput := paired.assembled order inputCodec issued permit solved
  exact History.recovery_iff (commit_ok permit) exactInput.2 solved edits
    (commit_ok committed) history responses read outputCodec

/-- A successful native caller supplies the ordered partitions and the
Release attempt. If those calls are paired to one handler execution and
zero is truthful, the caller and service share a projected dialogue
for exactly the decision computed on the submitted snapshot. -/
theorem Client.run_transcript {endpoint : Endpoint} {deadline : Nat}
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
