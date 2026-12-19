module

public import HydraPlacementLaws.Protocol.PlacementUpload.Session
public import HydraPlacementRpcLaws.Grpc.Upload.Trace
import all HydraPlacementLaws.Protocol.PlacementUpload.Session
import all HydraPlacementRpc.Grpc.Upload.Client
import all HydraPlacementRpcLaws.Grpc.Upload.Response
import all HydraPlacementRpcLaws.Grpc.Upload.Trace
import HydraFoundationProof.WP

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals assumption

end

/-! Link the native client's request and result partitions to the successful
caller session. The premises say nothing about delivery to the planner
or the outcome of best-effort cleanup. -/

namespace Hydra.Scheduler.Grpc.Upload.Client

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload
open hydra_scheduler_v1 (UploadPosition)
open Read (World Call)

variable {call : Call} {token : String} {snapshot : Snapshot} {extent offset : Nat}
  {before after : World} {plan : Snapshot.Plan}

/-- Every acknowledged input partition advances by at least one request. -/
public theorem Appends.positive {inputs : List (List Snapshot.Request)}
    (calls : Appends call token snapshot offset before inputs after) :
    ∀ rows ∈ inputs, 0 < rows.length := by
  induction calls with
  | nil => simp
  | cons positive _ _ ih => simpa using And.intro positive ih

/-- Every accepted result page advances by at least one selection. -/
public theorem reads_positive {pages : List Response.Page}
    (aligned : Response.Contiguous token snapshot.id extent offset pages) :
    ∀ rows ∈ pages.map (·.rows.toList), 0 < rows.length := by
  induction pages generalizing offset with
  | nil => simp
  | cons page tail ih =>
    obtain ⟨_, positive, rest⟩ := aligned
    simp only [List.map_cons, List.forall_mem_cons, Array.length_toList]
    exact ⟨positive, ih rest⟩

/-- Consecutive unary calls for these same input and output partitions,
including the clock and Release invocation after result reconstruction. -/
public def Calls (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot)
    (before : World) (token : String) (extent : Nat) (inputs : List (List Snapshot.Request))
    (pages : List Response.Page) (after : World) : Prop :=
  let call := endpoint deadline
  ∃ opened sealed startRead last,
    Acknowledged call "Begin" (header snapshot).encode before
      ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened ∧
    Appends call token snapshot 0 opened inputs sealed ∧
    Acknowledged call "Finish"
      (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed
      ⟨token, snapshot.id, toString 0, toString extent⟩ startRead ∧
    Read.Trace call token snapshot 0 startRead pages last ∧
    Cleanup endpoint deadline token last after

/-- Fix one accepted submission and its Read and cleanup boundaries.
Expose the exact ordered input partition alongside its caller session. -/
public theorem Submitted.ordered {endpoint : Endpoint} {deadline : Nat} {startRead last : World}
    {pages : List Response.Page}
    (submitted : Submitted (endpoint deadline) snapshot before token extent startRead)
    (reads : Read.Trace (endpoint deadline) token snapshot 0 startRead pages last)
    (decoded : Response.reconstruct token snapshot extent pages = .ok plan)
    (cleanup : Cleanup endpoint deadline token last after) :
    ∃ inputs, inputs.flatten = snapshot.requests.toList ∧
      Calls endpoint deadline snapshot before token extent inputs pages after ∧
      (Session.caller snapshot).MTr .ready
        (Session.history snapshot token extent inputs (pages.map (·.rows.toList)) plan)
        (.done plan) := by
  obtain ⟨_, bound, opened, sealed, inputs, started, appends, assembled, closed⟩ := submitted
  obtain ⟨aligned, ordered, count, id, valid⟩ := Response.reconstruct_exact decoded
  exact ⟨inputs, Session.input_order assembled,
    ⟨opened, sealed, startRead, last, started, appends, closed, reads, cleanup⟩,
    Session.history_trace assembled appends.positive bound (reads_positive aligned)
      (by simpa only [List.flatMap_def] using ordered) count id valid⟩

/-- Fix one accepted submission and its Read and cleanup boundaries.
The same input and response partitions yield the caller session. -/
public theorem Submitted.session {endpoint : Endpoint} {deadline : Nat} {startRead last : World}
    {pages : List Response.Page}
    (submitted : Submitted (endpoint deadline) snapshot before token extent startRead)
    (reads : Read.Trace (endpoint deadline) token snapshot 0 startRead pages last)
    (decoded : Response.reconstruct token snapshot extent pages = .ok plan)
    (cleanup : Cleanup endpoint deadline token last after) :
    ∃ inputs, Calls endpoint deadline snapshot before token extent inputs pages after ∧
      (Session.caller snapshot).MTr .ready
        (Session.history snapshot token extent inputs (pages.map (·.rows.toList)) plan)
        (.done plan) := by
  obtain ⟨inputs, _, calls, trace⟩ := submitted.ordered reads decoded cleanup
  exact ⟨inputs, calls, trace⟩

/-- One successful native invocation realizes the upload session on its
actual ordered request and result pages. Even an empty declaration has a
Finish and a cleanup attempt. Same-generation producer attribution remains
conditional on the separate delivery premises of `Client.delivered`. -/
public theorem planBefore_session {host : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Envelope.Limits}
    (ok : planBefore host address deadline snapshot limits before = .ok (.ok plan) after) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore host address d limits service
    ∃ token extent inputs pages,
      Calls peer deadline snapshot before token extent inputs pages after ∧
      Response.reconstruct token snapshot extent pages = .ok plan ∧
      (Session.caller snapshot).MTr .ready
        (Session.history snapshot token extent inputs (pages.map (·.rows.toList)) plan)
        (.done plan) := by
  obtain ⟨_, token, extent, startRead, last, pages, submitted, reads, decoded, cleanup⟩ :=
    planBefore_trace ok
  obtain ⟨inputs, calls, trace⟩ := submitted.session reads decoded cleanup
  exact ⟨token, extent, inputs, pages, calls, decoded, trace⟩

/-- Recover the invocation returning the error, even when it rejected
its own input. The interruption retains its place in the full call chain. -/
public theorem Interruption.failedCall {endpoint : Endpoint} {deadline : Nat} {err : PlanError}
    (stopped : Interruption endpoint deadline snapshot err before after) :
    ∃ method bytes first last, endpoint deadline method bytes first = .ok (.error err) last := by
  cases stopped with
  | beginCall failed => exact ⟨_, _, _, _, failed⟩
  | opened received body cleanup =>
    cases body with
    | finish _ _ failed => exact ⟨_, _, _, _, failed⟩
    | append failed =>
      generalize snapshot.requests.toList = rows at failed
      generalize (0 : Nat) = start at failed
      clear received cleanup
      induction failed with
      | failed _ failed => exact ⟨_, _, _, _, failed⟩
      | next _ _ _ ih => exact ih
    | read _ _ closed _ failed =>
      clear closed
      generalize (#[] : Response.Rows) = selected at failed
      clear received cleanup
      induction failed with
      | failed _ failed => exact ⟨_, _, _, _, failed⟩
      | next _ _ _ _ ih => exact ih

/-- For validated input a returned request error comes from the Finish
preflight, the unary adapter's size check or a packing refusal.
In the last case the successful session stops at the actual acknowledged
prefix. Cleanup is an attempt, outside that prefix. -/
public theorem planBefore_invalidRequest {host : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Envelope.Limits} {cause : String}
    (valid : snapshot.validate ⟨snapshot.id, #[]⟩ = .ok ())
    (failed : planBefore host address deadline snapshot limits before =
      .ok (.error (.invalidRequest cause)) after) :
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore host address d limits service
    (cause = "placement upload Finish exceeds the request limit" ∧ before = after ∧
      limits.requestBytes < finishBytes snapshot.requests.size) ∨
    (cause = "scheduler request is too large" ∧
      Interruption peer deadline snapshot (.invalidRequest cause) before after ∧
      ∃ method bytes world, peer deadline method bytes world =
        .ok (.error (.invalidRequest cause)) world ∧ limits.requestBytes < bytes.size) ∨
    (cause = "one complete placement request exceeds the upload page envelope" ∧
      ∃ (opened : Opened snapshot) (mid last : World) (pages : List (List Snapshot.Request))
          (row : Snapshot.Request) (tail : List Snapshot.Request),
        let token := opened.wire.upload_id
        Acknowledged (peer deadline) "Begin" (header snapshot).encode before opened.wire mid ∧
        Appends (peer deadline) token snapshot 0 mid pages last ∧
        snapshot.requests.toList = pages.flatten ++ row :: tail ∧
        limits.requestBytes < overhead token pages.flatten.length +
          Grpc.fieldBytes 3 (Grpc.encodeRequestEntry snapshot.resources row).size ∧
        (Session.caller snapshot).MTr .ready
          (.begin ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩ token ::
            Session.appends token snapshot.id 0 pages)
          (.sending token pages.flatten) ∧
        Cleanup peer deadline token last after) := by
  unfold planBefore at failed
  split at failed
  · simp only [finishRefusal, valid] at failed
    obtain ⟨hf, rfl⟩ := eio_pure_ok failed
    cases hf
    exact .inl ⟨rfl, rfl, by assumption⟩
  right
  rcases run_callError (.invalidRequest cause) valid failed with stopped | refused
  · obtain ⟨method, bytes, first, last, failure⟩ := stopped.failedCall
    obtain ⟨large, message, rfl⟩ := Unary.unaryPayloadBefore_invalidRequest failure
    exact .inl ⟨message, stopped, method, bytes, first, failure, large⟩
  · obtain ⟨opened, mid, last, received, ⟨eq, pages, row, tail, calls, ordered, large⟩,
      cleanup⟩ := refused
    refine .inr ⟨PlanError.invalidRequest.inj eq, opened, mid, last, pages, row, tail,
      received, calls, ordered, by simpa using large, ?_, cleanup⟩
    refine .stepL ⟨.begin opened.wire.upload_id, rfl⟩ ?_
    simpa using Session.append_trace (snapshot := snapshot) (token := opened.wire.upload_id)
      (inputs := pages) (sent := []) (prefixRows := pages.flatten) (events := []) (by simp)
      ⟨row :: tail, ordered.symm⟩ calls.positive .refl

end Hydra.Scheduler.Grpc.Upload.Client
