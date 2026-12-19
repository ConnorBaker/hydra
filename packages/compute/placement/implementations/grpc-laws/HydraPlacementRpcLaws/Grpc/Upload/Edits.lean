module

public import HydraPlacementRpc.Grpc.Upload
public import HydraPlacementRpcLaws.Grpc.Routes
public import HydraPlacementRpcLaws.Grpc.Upload.Input
public import HydraPlacementRpcLaws.Grpc.Upload.Ordered
public import HydraPlacementRpcLaws.Grpc.Upload.Receipts
public import HydraPlacementRpcLaws.Grpc.Upload.Trace
import all HydraPlacementRpc.Grpc.Upload
import all HydraPlacementRpcLaws.Grpc.Routes
import all HydraPlacementRpcLaws.Grpc.Upload.History
import all HydraPlacementRpcLaws.Grpc.Upload.Input
import all HydraPlacementRpcLaws.Grpc.Upload.Receipts
import HydraFoundationProof.WP
import HydraFoundationProof.Mutex

/-! Follow successful Append and Release invocations to the mutex allocated
at registration. Pairing an invocation with the caller’s request and reply
requires separate evidence. A successful client exchange need not have
delivered Release. -/

namespace Hydra.Scheduler.Grpc.Upload

open hydra_scheduler_v1 (UploadAck UploadInputPage UploadId)
open Envelope (Limits)
open Read (World Call)
open Lifetime (Entries)
open Relation (ReflTransGen)
open Hydra.Transport.Grpc (oneRequest)
open Hydra.Scheduler.Grpc.Routes (method_ok)

variable {server : _root_.Grpc.Server} {policy : Policy} {limits : Limits}
  {planner : Server.Planner} {u v a b : World} {payload : ByteArray}
  {messages : Array ByteArray} {status : _root_.Grpc.Status}
  {table : Registration}

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Hydra.WP.World} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals assumption

private theorem eio_throw_ne_ok {ε α : Type} {e : ε} {a : α} {s t : Hydra.WP.World}
    (h : (throw e : EIO ε α) s = .ok a t) : False := by
  apply Hydra.WP.Triple.of_ok h
  vcgen

end

/-- One native Append success names the decoded page, the actual request
length supplied to the edit and the reply produced by that edit. -/
public theorem Server.append_receipt
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Append" messages payload status a b)
    (good : status.code = .ok) :
    ∃ table : Registration, ∃ input wire reply now next,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[input] ∧
      (checkFields input #[text, text, nested] *> UploadInputPage.decode input) = .ok wire ∧
      (Edit.append wire input.size).Applied table policy reply a b now next ∧
      payload = UploadAck.encode reply := by
  unfold register at registered
  dsimp only at registered
  split at registered
  · obtain ⟨table, _, created, rest⟩ := io_bind_ok.mp registered
    obtain ⟨hr, rfl⟩ := eio_pure_ok rest
    cases hr
    obtain ⟨handle, found, run⟩ := ran
    let state : State := State.mk policy table planner
    change some (_root_.Grpc.MethodHandler.clientStream (oneRequest (handleMethod limits
      #[text, text, nested] UploadInputPage.decode (append state) UploadAck.encode))) = _ at found
    cases found
    obtain ⟨input, wire, reply, single, decoded, ok, rfl⟩ := method_ok run good
    obtain ⟨now, next, committed⟩ := applied (op := .append wire input.size) ok
    exact ⟨table, input, wire, reply, now, next, created, single, decoded, committed, rfl⟩
  · obtain ⟨_, _, thrown, _⟩ := io_bind_ok.mp registered
    exact (eio_throw_ne_ok thrown).elim

namespace Server

variable {call : Call} {token : String} {snapshot : Snapshot}
  {inputs : List (List Snapshot.Request)} {offset : Nat}
  {start finish : World} {initial final : Entries}

private def timestamp (table : Registration) (a : World) :=
  IO.monoMsNow (table.mutex.lock a).state

private noncomputable def previous (table : Registration) (a : World) :=
  ((Hydra.WP.Mutex.ref table.toMutex).get : BaseIO _) (timestamp table a).state

/-- Correlate each client payload with one invocation on the same bytes.
Only edits within the generation may fill the gaps before, between and
after those invocations. The next gap starts at the table produced by
the exact edit, without assuming that the edit succeeded. -/
public def AppendDelivery (server : _root_.Grpc.Server) (table : Registration)
    (policy : Policy) (call : Call) (token : String) (snapshot : Snapshot) :
    Nat → World → List (List Snapshot.Request) → Entries → Entries → Prop
  | _, _, [], first, last => ReflTransGen (Edit.Change policy token) first last
  | offset, start, rows :: rest, first, last =>
    let wire := batch token snapshot offset rows
    (checkFields wire.encode #[text, text, nested] *> UploadInputPage.decode wire.encode) = .ok wire ∧
    ∀ payload middle, call "Append" wire.encode start = .ok (.ok payload) middle →
      ∃ status a b,
        Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Append" #[wire.encode]
          payload status a b ∧ status.code = .ok ∧
        ReflTransGen (Edit.Change policy token) first (previous table a).val ∧
        AppendDelivery server table policy call token snapshot (offset + rows.length) middle rest
          ((Edit.append wire wire.encode.size).commit policy
            (timestamp table a).val (previous table a).val).2 last

/-- Acknowledged caller partitions induce committed Append edits under exact
pairing and outer page decoding. Decoding the nested requests is a separate
premise of the assembly law. Replays may match an earlier page. -/
public theorem AppendDelivery.appended
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (allocated : (liftM (m := BaseIO) Registration.new :
      IO Registration) u = .ok table v)
    (calls : Client.Appends call token snapshot offset start inputs finish)
    (delivery : AppendDelivery server table policy call token snapshot offset start inputs initial final) :
    Appended policy token snapshot offset initial inputs final := by
  induction calls generalizing initial with
  | nil => exact delivery
  | @cons i prior middle after rows tail positive accepted rest ih =>
    obtain ⟨payload, returned, decoded⟩ := accepted
    obtain ⟨status, a, b, ran, good, gap, more⟩ := delivery.2 payload middle returned
    obtain ⟨actual, input, wire, reply, now, next, created, sent, parsed, applied, _⟩ :=
      append_receipt registered ran good
    rw [allocated] at created
    cases created
    have same : (batch token snapshot i rows).encode = input := by simpa using sent
    subst input
    rw [delivery.1] at parsed
    cases parsed
    obtain ⟨time, commit, _⟩ := applied
    subst now
    refine ⟨_, _, next, reply, gap, commit, ih ?_⟩
    erw [commit] at more
    exact more

end Server

/-- A successful Release removes the decoded token at its commit, even if
the reply is lost. The table alone does not ensure nonreuse. -/
public theorem Server.release_receipt
    (registered : register (nativeServer planner limits) policy limits planner u = .ok server v)
    (ran : Routes.Ran server "/hydra.scheduler.v1.SnapshotUpload/Release" messages payload status a b)
    (good : status.code = .ok) :
    ∃ table : Registration, ∃ input wire reply now next,
      (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v ∧
      messages = #[input] ∧
      (checkFields input #[text] *> UploadId.decode input) = .ok wire ∧
      (Edit.release wire.upload_id).Applied table policy reply a b now next ∧
      payload = UploadAck.encode reply ∧ next[wire.upload_id]? = none := by
  unfold register at registered
  dsimp only at registered
  split at registered
  · obtain ⟨table, _, created, rest⟩ := io_bind_ok.mp registered
    obtain ⟨hr, rfl⟩ := eio_pure_ok rest
    cases hr
    obtain ⟨handle, found, run⟩ := ran
    let state : State := State.mk policy table planner
    change some (_root_.Grpc.MethodHandler.clientStream (oneRequest (handleMethod limits
      #[text] UploadId.decode (fun request _ => release state request) UploadAck.encode))) = _ at found
    cases found
    obtain ⟨input, wire, reply, single, decoded, ok, rfl⟩ := method_ok run good
    obtain ⟨now, next, committed⟩ := applied (op := .release wire.upload_id) ok
    have deleted := Server.commit_ok committed.2.1
    have gone := Server.History.after_release deleted .done
    exact ⟨table, input, wire, reply, now, next, created, single, decoded, committed, rfl, gone.1⟩
  · obtain ⟨_, _, thrown, _⟩ := io_bind_ok.mp registered
    exact (eio_throw_ne_ok thrown).elim

end Hydra.Scheduler.Grpc.Upload
