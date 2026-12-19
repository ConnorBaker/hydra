module

public import HydraPlacement.Snapshot
public import HydraPlacementRpc.Grpc.UploadGenerated

/-! The client consumes decoded pages without retaining a second copy of the
trace. Successful reconstruction certifies an advisory placement. Recovering
a particular solver result additionally requires the server to report one
stable result faithfully, including its extent. -/

@[expose] public section

namespace Hydra.Scheduler.Grpc.Upload.Response

open hydra_scheduler_v1 (UploadAck)

/-- Ordered decoded selections. -/
abbrev Rows := Array Snapshot.Selection

/-- Range acknowledgment and successful decoding of a single Read response. -/
structure Page where
  /-- The four wire strings, before checking canonical decimal positions. -/
  range : UploadAck
  /-- In the order returned by the batch decoder. -/
  rows : Rows

/-- Check the exact handle, snapshot and canonical decimal range. -/
def checkAck (wire : UploadAck) (token snapshot : String) (offset total : Nat) : Except String Unit :=
  if wire.upload_id == token && wire.snapshot_id == snapshot &&
      wire.position == toString offset && wire.total == toString total then .ok ()
  else .error "placement upload acknowledgment changed its token, snapshot, or range"

/-- Consume one contiguous result page. Defer decoding until its header passes. -/
def push (token : String) (snapshot : Snapshot) (extent : Nat) (selected : Rows)
    (range : UploadAck) (decode : Unit → Except String Rows) : Except String Rows := do
  checkAck range token snapshot.id selected.size extent
  let rows ← decode ()
  if rows.size > 0 ∧ selected.size + rows.size ≤ extent then return selected ++ rows
  else throw "placement result has an empty page or exceeds its declared range"

/-- Accept only the exact extent and check constraints spanning multiple responses. -/
def complete (snapshot : Snapshot) (extent : Nat) (selected : Rows) : Except String Snapshot.Plan :=
  if selected.size = extent then
    let plan : Snapshot.Plan := ⟨snapshot.id, selected⟩
    match snapshot.validate plan with
    | .ok () => .ok plan
    | .error cause => .error cause
  else .error "placement result stopped before its exact extent"

/-- Continue a trace from an existing selection prefix. The live client
starts at the empty prefix and carries only this accumulator. -/
def reconstructFrom (token : String) (snapshot : Snapshot) (extent : Nat) (selected : Rows) :
    List Page → Except String Snapshot.Plan
  | [] => complete snapshot extent selected
  | page :: tail =>
    match push token snapshot extent selected page.range (fun _ => .ok page.rows) with
    | .error cause => .error cause
    | .ok next => reconstructFrom token snapshot extent next tail

/-- Interpret a finite trace of decoded reads starting at offset zero. -/
def reconstruct (token : String) (snapshot : Snapshot) (extent : Nat) (pages : List Page) :=
  reconstructFrom token snapshot extent #[] pages


end Hydra.Scheduler.Grpc.Upload.Response
