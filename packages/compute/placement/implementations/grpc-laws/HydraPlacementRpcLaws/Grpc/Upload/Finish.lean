module

public import HydraPlacementRpcLaws.Grpc.Upload.Input
import all HydraPlacementLaws.Protocol.PlacementUpload.Global
import all HydraPlacementRpc.Grpc.Upload.Lifetime
import all HydraPlacementRpc.Grpc.Upload.Read
import all HydraPlacementRpc.Grpc.Upload.Table
import all HydraPlacementRpcLaws.Grpc.Upload.Correspondence
import all HydraPlacementRpcLaws.Grpc.Upload.History
import all HydraPlacementRpcLaws.Grpc.Upload.Input
import all HydraPlacementRpcLaws.Grpc.Upload.Ordered
import all HydraPlacementRpcLaws.Grpc.Upload.Provenance
import all HydraPlacementRpcLaws.Grpc.Upload.Response
import all HydraPlacementRpcLaws.Grpc.Upload.Trace
import HydraFoundationProof.WP

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_pure_refl {α : Type} (a : α) (s : Hydra.WP.World) :
    (Pure.pure a : IO α) s = .ok a s :=
  Hydra.WP.Triple.ok_of (by vcgen)

end

/-! Count evidence for the actual Finish method, whether the response
follows publication immediately or a later replay. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload
open Lifetime (Entries Outcome)
open Relation (ReflTransGen)
open hydra_scheduler_v1 (UploadAck UploadPosition)
open Read (World)

namespace Server

variable {policy : Policy} {token : String} {header : Header} {rows : Array ByteArray}
    {now completed : Nat} {initial before next final : Entries}
    {text : String} {events : List Observation} {payload : ByteArray}

/-- Both successful and failed computations are replayed exactly.
A successful close in one generation cannot switch the stored result. -/
public theorem retained_exact {h : Header} {original result : Outcome}
    (old : initial[token]? = some ⟨header, completed, .finished original⟩)
    (edits : ReflTransGen (Edit.Change policy token) initial before)
    (closed : (Edit.close ⟨token, text⟩).run policy now (Lifetime.sweep before now policy.idleMs) =
      .ok ((h, .retained result), next)) :
    h = header ∧ result = original := by
  have steps := (Edit.history_steps edits).trans
    (Lifetime.sweep_steps before token now policy.idleMs)
  rw [old] at steps
  generalize Lifetime.sweep before now policy.idleMs = table at steps closed
  cases found : table[token]? with
  | none => simp [Edit.run, entry, found, bind, Except.bind] at closed
  | some e =>
    rw [found] at steps
    obtain ⟨same, known⟩ := Lifetime.finished_stable steps
    rcases e with ⟨actual, touched, phase⟩
    change actual = header at same
    change phase = .finished original at known
    subst actual phase
    have get : entry table token = .ok ⟨header, touched, .finished original⟩ := by
      simp [entry, found]; rfl
    cases pos : position text with
    | error => simp only [Edit.run, get, pos, bind, Except.bind] at closed; contradiction
    | ok n =>
      by_cases valid : n = header.requestCount
      · simp only [Edit.run, get, pos, Lifetime.finish, valid, ite_true, bind, Except.bind] at closed
        cases closed
        exact ⟨rfl, rfl⟩
      · simp only [Edit.run, get, pos, Lifetime.finish, valid, ite_false, bind, Except.bind] at closed
        contradiction

private theorem prepend {a b : Entries}
    (edits : ReflTransGen (Edit.Change policy token) a b)
    (history : History policy token b events final) :
    History policy token a events final := by
  induction edits with
  | refl => exact history
  | tail _ step ih => exact ih (.edit step history)

/-- Match the received Finish payload to the emitted bytes from this
computation or an exact replay in the same table. Other operations
may intervene before retry and before any observed Read. -/
public def Sent (policy : Policy) (token text : String) (rows : Array ByteArray) (payload : ByteArray)
    (header : Header) (initial : Entries) (events : List Observation) (final : Entries) : Prop :=
  ∃ h result next reply,
    ((h = header ∧ result = .ok rows ∧ next = initial) ∨
      ∃ before now, ReflTransGen (Edit.Change policy token) initial before ∧
        (Edit.close ⟨token, text⟩).commit policy now before =
          (.ok (h, .retained result), next)) ∧
    finishReply ⟨token, text⟩ h result = .ok reply ∧
    payload = reply.encode ∧
    History policy token next events final

/-- A matched response encodes the original published count. The same
ordered Read evidence survives hiding the retry. -/
public theorem Sent.exact (sent : Sent policy token text rows payload header initial events final)
    (old : initial[token]? = some ⟨header, completed, .finished (.ok rows)⟩) :
    payload = (ack token header 0 rows.size).encode ∧
      History policy token initial events final := by
  obtain ⟨h, result, next, reply, branch, emitted, rfl, rest⟩ := sent
  have aligned : h = header ∧ result = .ok rows ∧ History policy token initial events final := by
    rcases branch with ⟨rfl, rfl, rfl⟩ | ⟨prior, now, edits, retry⟩
    · exact ⟨rfl, rfl, rest⟩
    · have closed := commit_ok retry
      obtain ⟨same, original⟩ := retained_exact old edits closed
      exact ⟨same, original, prepend edits (.edit (.accepted _ closed (fun h => h)) rest)⟩
  obtain ⟨rfl, rfl, history⟩ := aligned
  cases emitted
  exact ⟨rfl, history⟩

variable {snapshot : Snapshot} {planner : Planner} {inputs : List (List Snapshot.Request)}
    {first last startRead lastRead : World} {extent : Nat} {call : Read.Call} {plan : Snapshot.Plan}

/-- When Finish declares zero, there is no Read to pair. -/
public theorem paired_zero : Paired call token snapshot startRead 0 events := by
  intro prior middle trace offset bound
  exact False.elim (Nat.not_lt_zero _ bound)

/-- A computation or its replay supplied this particular Finish response. -/
public abbrev Confirmed (policy : Policy) (planner : Planner)
    (call : Read.Call) (token : String) (snapshot : Snapshot)
    (inputs : List (List Snapshot.Request)) (startRead : World) (extent : Nat)
    (first last : World) (rows : Array ByteArray) (payload : ByteArray) : Prop :=
  Execution policy planner call token snapshot inputs startRead extent first last rows
    (Sent policy token (toString snapshot.requests.size) rows payload)

private theorem empty_plan {p : Snapshot.Plan} (id : p.snapshotId = snapshot.id)
    (size : p.selected.size = 0) : p = ⟨snapshot.id, #[]⟩ := by
  rcases p with ⟨name, selected⟩
  change name = snapshot.id at id
  change selected.size = 0 at size
  have eq := Array.eq_empty_of_size_eq_zero size
  subst name selected
  rfl

/-- The exact reply and a roundtrip of its generated acknowledgment
determine the count even if the client did not read any pages. -/
public theorem Confirmed.count
    (source : Confirmed policy planner call token snapshot inputs startRead extent
      first last rows payload)
    (decoded : Client.decodeAck payload =
      .ok ⟨token, snapshot.id, toString 0, toString extent⟩)
    (order : inputs.flatten = snapshot.requests.toList)
    (input : ∀ part ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
      (Client.encode snapshot part) = .ok part.toArray)
    (roundtrip : let response := ack token (common snapshot) 0 rows.size
      Client.decodeAck response.encode = .ok response) :
    extent = rows.size ∧
    Executed policy planner call token snapshot inputs startRead extent first last rows ∧
    (extent = 0 → planner snapshot first = .ok (.ok ⟨snapshot.id, #[]⟩) last) := by
  obtain ⟨a, b, c, d, e, f, h, pages, held, middle, completed, table, events, final,
    issued, paired, permit, solved, edits, committed, sent, responses⟩ := source
  obtain ⟨sameHeader, _, _, assembledInput⟩ := paired.assembled order input issued permit
  have stored := published (commit_ok permit) edits (commit_ok committed)
  obtain ⟨wire, history⟩ := sent.exact stored
  rw [sameHeader] at wire
  dsimp only at roundtrip
  rw [wire, roundtrip] at decoded
  have count : extent = rows.size := Nat.repr_injective
    (congrArg UploadAck.total (Except.ok.inj decoded)).symm
  refine ⟨count, ⟨a, b, c, d, e, f, h, pages, held, middle, completed, table, events, final,
    issued, paired, permit, solved, edits, committed, history, responses⟩, ?_⟩
  intro zero
  obtain ⟨s, candidate, assembled, ran, valid, encoded, _⟩ := solve_ok solved
  rw [assembledInput] at assembled
  cases assembled
  have size : candidate.selected.size = 0 := by
    simpa [encoded, Delivery.encodeRows] using count.symm.trans zero
  rw [empty_plan ((snapshot.validate_iff candidate).mp valid).2.1 size] at ran
  exact ran

/-- With no rows the count alone establishes the decision. Selection
decoding is required only for nonempty results. -/
public theorem Confirmed.recovered
    (source : Confirmed policy planner call token snapshot inputs startRead extent
      first last rows payload)
    (decoded : Client.decodeAck payload =
      .ok ⟨token, snapshot.id, toString 0, toString extent⟩)
    (order : inputs.flatten = snapshot.requests.toList)
    (input : ∀ part ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
      (Client.encode snapshot part) = .ok part.toArray)
    (roundtrip : let response := ack token (common snapshot) 0 rows.size
      Client.decodeAck response.encode = .ok response)
    (read : Read.readPlan call token snapshot extent startRead = .ok (.ok plan) lastRead)
    (output : 0 < extent → ∀ candidate, planner snapshot first = .ok (.ok candidate) last →
      snapshot.Valid candidate → Delivery.Codec snapshot candidate) :
    extent = rows.size ∧ planner snapshot first = .ok (.ok plan) last := by
  obtain ⟨count, execution, empty⟩ := source.count decoded order input roundtrip
  refine ⟨count, ?_⟩
  by_cases zero : extent = 0
  · obtain ⟨_, _, accepted⟩ := Read.readPlan_trace read
    obtain ⟨_, _, size, id, _⟩ := Response.reconstruct_exact accepted
    rw [empty_plan id (size.trans zero)]
    exact empty zero
  exact (execution.recovery_iff order input read (output (Nat.pos_of_ne_zero zero))).mpr
    (fun h => (zero h).elim)

/-- Method attribution cannot be recovered from the acknowledgment.
Even a Release of a nonempty finished result returns exactly the
acknowledgment of an empty Finish. Substitution suppresses every Read. -/
public theorem release_alias {table : Entries} {stamp : Nat}
    (present : (Lifetime.sweep table now policy.idleMs)[token]? =
      some ⟨header, stamp, .finished (.ok rows)⟩)
    (positive : 0 < rows.size) (id : snapshot.id = header.id)
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ()) :
    (Edit.release token).commit policy now table =
      (.ok (ack token header 0 0), (Lifetime.sweep table now policy.idleMs).erase token) ∧
    finishReply ⟨token, toString snapshot.requests.size⟩ header (.ok #[]) =
      .ok (ack token header 0 0) ∧
    Client.finishExtent (ack token header 0 0) token snapshot = .ok 0 ∧
    (∀ call world, Read.readPlan call token snapshot 0 world =
      .ok (.ok ⟨snapshot.id, #[]⟩) world) ∧ rows.size ≠ 0 := by
  refine ⟨?_, rfl, ?_, ?_, Nat.ne_of_gt positive⟩
  · simp [Edit.commit, Edit.run, entry, present, Lifetime.release, bind,
      Except.bind, pure, Except.pure]
  · simp [Client.finishExtent, ack, Client.check, Response.checkAck, id, Except.mapError]
  · intro request world
    change (Pure.pure ((Response.complete snapshot 0 #[]).mapError PlanError.invalidReply) : IO _) world = _
    simp only [Response.complete, valid, Except.mapError]
    exact io_pure_refl _ _

end Server

namespace Client

/-- The caller's exact Finish invocation sits between Append and Read.
An empty result has no Read and needs no selection codec assumption.
Pairing the returned bytes to a Finish in this generation and trusting
the generated acknowledgment roundtrip discharges the count premise. -/
public theorem run_confirmed {endpoint : Endpoint} {deadline : Nat}
    {snapshot : Snapshot} {limits : Envelope.Limits} {before after : World}
    {plan : Snapshot.Plan}
    (ok : run endpoint deadline snapshot limits before = .ok (.ok plan) after) :
    let call := endpoint deadline
    ∃ token extent inputs outputs opened sealed startRead lastRead payload,
      Acknowledged call "Begin" (header snapshot).encode before
        ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened ∧
      Appends call token snapshot 0 opened inputs sealed ∧
      call "Finish" (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed =
        .ok (.ok payload) startRead ∧
      decodeAck payload = .ok ⟨token, snapshot.id, toString 0, toString extent⟩ ∧
      Read.Trace call token snapshot 0 startRead outputs lastRead ∧
      Response.reconstruct token snapshot extent outputs = .ok plan ∧
      (extent = 0 ↔ outputs = []) ∧
      Cleanup endpoint deadline token lastRead after ∧
      let events := Session.history snapshot token extent inputs (outputs.map (·.rows.toList)) plan
      (Session.caller snapshot).MTr .ready events (.done plan) ∧
      ∀ policy planner first last rows,
      Server.Confirmed policy planner call token snapshot inputs startRead extent
        first last rows payload →
      (∀ part ∈ inputs, Grpc.decodeRequestBatch snapshot.resources (Client.encode snapshot part) =
        .ok part.toArray) →
      (let response := Server.ack token (Server.common snapshot) 0 rows.size
       decodeAck response.encode = .ok response) →
      (0 < extent → ∀ candidate, planner snapshot first = .ok (.ok candidate) last →
        snapshot.Valid candidate → Delivery.Codec snapshot candidate) →
      extent = rows.size ∧ planner snapshot first = .ok (.ok plan) last ∧
      (Global.service (fun s p => planner s first = .ok (.ok p) last) snapshot plan).MTr .ready
        events (.done plan) ∧ Global.Projects snapshot events := by
  obtain ⟨_, token, extent, startRead, lastRead, submitted, read, cleanup⟩ := run_success ok
  obtain ⟨_, bound, opened, sealed, inputs, beginCall, appends, assembled,
    payload, received, decoded⟩ := submitted
  obtain ⟨outputs, trace, accepted⟩ := Read.readPlan_trace read
  obtain ⟨aligned, ordered, count, id, valid⟩ := Response.reconstruct_exact accepted
  have empty : extent = 0 ↔ outputs = [] := by
    constructor
    · intro zero
      have budget := aligned.within_budget
      exact List.length_eq_zero_iff.mp (by omega)
    · intro nil
      subst outputs
      exact Eq.symm (show 0 = extent from aligned)
  have client := Session.history_trace (token := token) assembled appends.positive bound
    (reads_positive aligned) (by simpa only [List.flatMap_def] using ordered) count id valid
  refine ⟨token, extent, inputs, outputs, opened, sealed, startRead, lastRead, payload,
    beginCall, appends, received, decoded, trace, accepted, empty, cleanup, client, ?_⟩
  intro policy planner first last rows executed input codec output
  obtain ⟨size, ran⟩ := executed.recovered decoded (Session.input_order assembled)
    input codec read output
  have service := (Global.lift_trace (produces := fun s p => planner s first = .ok (.ok p) last)
    (retained := plan) client ⟨ran, rfl⟩).1
  exact ⟨size, ran, service, (Global.exchange_trace service).2.2⟩

end Client
end Hydra.Scheduler.Grpc.Upload
