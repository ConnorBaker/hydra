module

public import HydraPlacement.Upload
public import Grpc.Status
public import Std.Data.ExtTreeMap

/-!
The in-memory upload handler serializes edits, but runs the planner outside
its lock. The following operations apply to one entry after the idle sweep.
A later Begin can allocate another handle for the very same snapshot.
-/

public section

namespace Hydra.Scheduler.Grpc.Upload.Lifetime

open Hydra.Protocol.Placement.Upload (Header Page)
open _root_.Grpc (Status)

/-- Exactly the outcome retained by the handler, including solver failures. -/
abbrev Outcome := Except Status (Array ByteArray)

/-- State of one upload. Planning owns the sole right to return a result. -/
inductive Phase where
  | receiving (bytes next : Nat) (pages : Array Page)
  | planning
  | finished (result : Outcome)

/-- The header and time of the most recent successful edit of this handle. -/
structure Entry where
  header : Header
  touched : Nat
  phase : Phase

/-- Finish either hands the pages to one computation or replays its outcome. -/
inductive Close where
  | compute (pages : Array Page)
  | retained (result : Outcome)

def failedPrecondition (message : String) : Status :=
  ⟨.failedPrecondition, message, none⟩

/-- The filter applied to all entries before every edit, including failed edits. -/
def retain (now idle : Nat) (upload : Entry) : Bool :=
  match upload.phase with
  | .planning => true
  | _ => now - upload.touched < idle

/-- Live handles of one in-memory endpoint. -/
abbrev Entries := Std.ExtTreeMap String Entry

/-- The server commits this filter even when the following operation fails. -/
def sweep (entries : Entries) (now idle : Nat) : Entries :=
  entries.filter fun _ row => retain now idle row


/-- Close at the declared extent. Assembly and validation precede any solver call. -/
def finish (now extent : Nat) (upload : Entry) : Except Status (Close × Entry) :=
  if extent = upload.header.requestCount then
    match upload.phase with
    | .planning => .error (.unavailable "placement upload is still planning")
    | .finished result => .ok (.retained result, { upload with touched := now })
    | .receiving _ next pages =>
      if next = upload.header.requestCount then
        .ok (.compute pages, { upload with phase := .planning, touched := now })
      else .error (failedPrecondition "placement upload closed before its exact extent")
  else .error (failedPrecondition "placement upload close changed its declared extent")

/-- A returning computation starts the retention interval at this edit. -/
def complete (now : Nat) (upload : Entry) (result : Outcome) : Except Status Entry :=
  match upload.phase with
  | .planning => .ok { upload with phase := .finished result, touched := now }
  | _ => .error (failedPrecondition "placement upload is not planning")

/-- Gate explicit deletion. The planner may still be active after a lost reply. -/
def release (upload : Entry) : Except Status Unit :=
  match upload.phase with
  | .planning => .error (failedPrecondition "placement upload is still planning")
  | _ => .ok ()


end Hydra.Scheduler.Grpc.Upload.Lifetime
