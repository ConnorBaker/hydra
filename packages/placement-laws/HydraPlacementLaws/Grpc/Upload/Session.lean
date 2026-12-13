import HydraPlacementLaws.Protocol.PlacementUpload.Session
import HydraPlacementLaws.Grpc.Upload.Trace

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
theorem Appends.positive {inputs : List (List Snapshot.Request)}
    (calls : Appends call token snapshot offset before inputs after) :
    ∀ rows ∈ inputs, 0 < rows.length := by
  induction calls with
  | nil => simp
  | cons positive _ _ ih => simpa using And.intro positive ih

/-- Every accepted result page advances by at least one selection. -/
theorem reads_positive {pages : List Response.Page}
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
def Calls (endpoint : Endpoint) (deadline : Nat) (snapshot : Snapshot)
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
theorem Submitted.ordered {endpoint : Endpoint} {deadline : Nat} {startRead last : World}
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
theorem Submitted.session {endpoint : Endpoint} {deadline : Nat} {startRead last : World}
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
theorem planBefore_session {host : String} {address : Std.Net.SocketAddressV4}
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

end Hydra.Scheduler.Grpc.Upload.Client
