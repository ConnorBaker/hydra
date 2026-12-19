module

public import HydraPlacementRpc.Grpc.Upload.Server

/-! Pure operations performed between the idle sweep and the end of the locked edit. -/

@[expose] public section

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol.Placement.Upload (Header Page)
open hydra_scheduler_v1 (UploadInputPage UploadPosition UploadAck)
open Lifetime (Close Entries Outcome)
open Server (entry failedPrecondition position ack)
open _root_.Grpc (Status)

/-- An in-memory upload endpoint's retained-state policy. Byte accounting
charges serialized input messages and retained encoded selections. -/
structure Policy where
  /-- Maximum active uploads, including a solver still running after a cut. -/
  active : Nat := 8
  /-- Maximum charged byte total per upload. -/
  retainedBytes : Nat
  /-- Idle states can expire once this many monotonic milliseconds pass. -/
  idleMs : Nat := 60000

/-- Operations serialized by the upload mutex. A planner runs between
the close and publish operations, without holding the mutex. -/
inductive Edit : Type → Type where
  /-- Allocate a receiving entry after the header and token are prepared. -/
  | begin (token : String) (header : Header) (bytes : Nat) : Edit UploadAck
  /-- Check and append a request page or refresh an exact replay. -/
  | append (wire : UploadInputPage) (bytes : Nat) : Edit UploadAck
  /-- Take a computation permit or return the stored outcome. -/
  | close (wire : UploadPosition) : Edit (Header × Close)
  /-- Commit a solver outcome after the computation outside the mutex. -/
  | publish (token : String) (result : Outcome) : Edit Outcome
  /-- Copy a retained result and refresh its idle time. -/
  | read (wire : UploadPosition) : Edit Server.View
  /-- Erase an entry unless its computation is still in progress. -/
  | release (token : String) : Edit UploadAck

/-- Execute one operation on the table remaining after expiry. -/
def Edit.run (policy : Policy) (op : Edit α) (now : Nat) (entries : Entries) :
    Except Status (α × Entries) :=
  match op with
  | .begin token header bytes => do
    if entries.size ≥ policy.active || bytes > policy.retainedBytes then
      throw (.resourceExhausted "placement upload retention limit")
    if entries.contains token then throw (.internal "placement upload identity collision")
    return (ack token header 0 header.requestCount, entries.insert token ⟨header, now, .receiving bytes 0 #[]⟩)
  | .append wire bytes => do
    let upload ← entry entries wire.upload_id
    let offset ← position wire.offset
    let .receiving charged next pages := upload.phase
      | throw (failedPrecondition "placement upload is sealed")
    let requests ← (Grpc.decodeRequestBatch upload.header.resources wire.requests).mapError fun cause =>
      .invalidArgument cause
    if requests.isEmpty then throw (.invalidArgument "placement upload page cannot be empty")
    let page : Page := ⟨offset, requests.toList⟩
    let endAt := offset + requests.size
    let response := ack wire.upload_id upload.header endAt upload.header.requestCount
    if offset < next then
      unless (pages.find? (·.offset == offset)).any (fun prior => decide (prior = page)) do
        throw (failedPrecondition "placement upload replay changed an accepted page")
      return (response, entries.insert wire.upload_id { upload with touched := now })
    unless offset == next && endAt ≤ upload.header.requestCount do
      throw (failedPrecondition "placement upload page is outside its contiguous extent")
    if charged + bytes > policy.retainedBytes then
      throw (.resourceExhausted "placement upload retention limit")
    let phase := .receiving (charged + bytes) endAt (pages.push page)
    return (response, entries.insert wire.upload_id { upload with phase, touched := now })
  | .close wire => do
    let upload ← entry entries wire.upload_id
    let (action, updated) ← Lifetime.finish now (← position wire.position) upload
    return ((upload.header, action), entries.insert wire.upload_id updated)
  | .publish token result => do
    let upload ← entry entries token
    let finished ← Lifetime.complete now upload result
    return (result, entries.insert token finished)
  | .read wire => Server.lookup wire now entries
  | .release token => do
    let upload ← entry entries token
    Lifetime.release upload
    return (ack token upload.header 0 0, entries.erase token)

end Hydra.Scheduler.Grpc.Upload
