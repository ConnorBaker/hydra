module

public import HydraPlacementRpc.Grpc.Upload.Delivery

/-! Stages of the native handler. Solving and encoding run outside the
table lock. Read copies the retained rows and refreshes the handle under
the lock before trying to pack any of them. -/

@[expose] public section

namespace Hydra.Scheduler.Grpc.Upload.Server

open Hydra.Protocol.Placement.Upload (Header Page assemble)
open hydra_scheduler_v1 (UploadPosition UploadAck UploadOutputPage)
open Lifetime (Entry Entries)
open _root_.Grpc (Status)

/-- Planner invoked by this listener. -/
abbrev Planner := Snapshot → IO (Except Status Snapshot.Plan)

def entry (entries : Entries) (id : String) : Except Status Entry := do
  let some upload := entries[id]?
    | throw ⟨.notFound, "unknown or expired placement upload", none⟩
  return upload

def failedPrecondition (message : String) : Status :=
  ⟨.failedPrecondition, message, none⟩

def position (value : String) : Except Status Nat := do
  let some number := value.toNat? | throw (.invalidArgument "invalid upload position or extent")
  unless toString number == value do throw (.invalidArgument "upload positions require canonical decimal")
  return number

def ack (id : String) (header : Header) (atPosition total : Nat) : UploadAck :=
  ⟨id, header.id, toString atPosition, toString total⟩

/-- Assemble and validate the complete input before invoking the planner.
Retain only a validated result within the encoded selection budget. -/
def solve (planner : Planner) (budget : Nat) (header : Header) (pages : Array Page) :
    IO (Except Status (Array ByteArray)) := do
  let some snapshot := assemble header pages.toList
    | return .error (failedPrecondition "placement upload closed before its exact extent")
  if let .error cause := Snapshot.validate snapshot ⟨snapshot.id, #[]⟩ then
    return .error (.invalidArgument cause)
  let result ← (planner snapshot).toBaseIO
  return do
    let status ← result.mapError fun cause => .internal cause.toString
    let plan ← status
    (Snapshot.validate snapshot plan).mapError fun cause => .internal cause
    let rows := Delivery.encodeRows plan
    if rows.foldl (fun size row => size + row.size) 0 > budget then
      throw (.resourceExhausted "placement upload result retention limit")
    return rows

/-- One Read observation copied while holding the table lock. -/
abbrev View := Header × Array ByteArray × Nat

/-- The linearization point of a Read after the common idle sweep. -/
def lookup (wire : UploadPosition) (now : Nat) (entries : Entries) :
    Except Status (View × Entries) := do
  let upload ← entry entries wire.upload_id
  let offset ← position wire.position
  let .finished result := upload.phase | throw (failedPrecondition "placement upload has no sealed plan")
  let rows ← result
  unless offset ≤ rows.size do throw (.outOfRange "placement selection offset is outside the plan")
  return ((upload.header, rows, offset), entries.insert wire.upload_id { upload with touched := now })

/-- After lookup the response no longer depends on the live table. -/
def render (token : String) (limit : Nat) (view : View) :
    Except Status (UploadAck × UploadOutputPage) := do
  let (header, rows, offset) := view
  let range := ack token header offset rows.size
  let encoded := range.encode
  let overhead := (UploadOutputPage.encode ⟨encoded, ByteArray.empty⟩).size
  let selected := Delivery.pack rows offset overhead limit
  if offset < rows.size && selected.isEmpty then
    throw (.resourceExhausted "one placement selection exceeds the reply envelope")
  return (range, ⟨encoded, selected⟩)

end Hydra.Scheduler.Grpc.Upload.Server
