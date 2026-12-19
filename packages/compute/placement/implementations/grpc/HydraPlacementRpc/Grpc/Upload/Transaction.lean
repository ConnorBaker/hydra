module

public import HydraPlacementRpc.Grpc.Upload.Table
public import HydraFoundation.Hex
public import Std.Sync.Mutex

/-! Random generation precedes the lock. Expiry, refusal or successful
mutation all take effect before response encoding and delivery. -/

@[expose] public section

namespace Hydra.Scheduler.Grpc.Upload

open Lifetime (Entries)
open _root_.Grpc (Status)

/-- State private to a registration. Reservation order is independent
of acquisition of the table lock. Nothing is held during entropy IO. -/
structure Registration extends Std.Mutex Entries where
  /-- The next generation, or permanent exhaustion. -/
  generations : Std.Mutex (Option UInt64)

/-- A new registration starts a new history, even at the same address. -/
def Registration.new : BaseIO Registration := do
  return ⟨← Std.Mutex.new {}, ← Std.Mutex.new (some 0)⟩

/-- Advance once without wrapping the last generation back to zero. -/
def successor (n : UInt64) : Option UInt64 :=
  if n.toNat + 1 < UInt64.size then some (n + 1) else none

/-- Take a generation once. Refusals and abandoned calls can leave gaps. -/
def Registration.reserve (table : Registration) : BaseIO (Option UInt64) :=
  table.generations.atomically do
    let cursor ← get
    set (cursor.bind successor)
    return cursor

namespace Server

/-- Fixed-width little-endian prefix. -/
def prefixBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => n.toUInt8 :: prefixBytes k (n / 256)

/-- Eight generation bytes followed by the independent random suffix. -/
def handleBytes (generation : UInt64) (suffix : ByteArray) : ByteArray :=
  ⟨(prefixBytes 8 generation.toNat ++ suffix.data.toList).toArray⟩

/-- Reserve before issuing bytes. Never reuse a generation after release,
expiry, a refused allocation or loss of a reply. -/
def issue (table : Registration) : IO (Except Status ByteArray) := do
  let some generation ← table.reserve
    | return .error (.resourceExhausted "placement upload generations exhausted")
  let suffix ← IO.getRandomBytes 24
  unless suffix.size == 24 do return .error (.internal "short placement upload identity")
  return .ok (handleBytes generation suffix)

/-- The client continues to see an opaque lowercase hexadecimal handle. -/
def draw (table : Registration) : IO (Except Status String) := do
  return (← issue table).map Hydra.Hex.encode

end Server

/-- Both success and failure retain the idle sweep. -/
def Edit.commit (op : Edit α) (policy : Policy) (now : Nat) (table : Entries) :
    Except Status α × Entries :=
  let swept := Lifetime.sweep table now policy.idleMs
  match op.run policy now swept with
  | .error cause => (.error cause, swept)
  | .ok (value, next) => (.ok value, next)

/-- Finish returns a count only for a successful outcome. Both the
newly published outcome and a replay go through this same function. -/
def Server.finishReply (wire : hydra_scheduler_v1.UploadPosition)
    (header : Hydra.Protocol.Placement.Upload.Header) (outcome : Lifetime.Outcome) :
    Except Status hydra_scheduler_v1.UploadAck := do
  let rows ← outcome
  return ack wire.upload_id header 0 rows.size

end Hydra.Scheduler.Grpc.Upload
