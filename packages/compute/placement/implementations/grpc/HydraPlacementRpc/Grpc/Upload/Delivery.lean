module

public import HydraPlacementRpc.Grpc.Upload.Read
public import HydraPlacementRpc.Grpc.Upload.Lifetime

/-! From the server's retained encoding to the caller's observation. The
caller checks the count on every Read. An empty result has no such evidence.
The generation and successful codec assumptions are explicit. -/

@[expose] public section

namespace Hydra.Scheduler.Grpc.Upload.Delivery

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload (Header)
open hydra_scheduler_v1 (UploadPosition)

/-- Encode each selection as the repeated field retained by the server. -/
def encodeRows (plan : Snapshot.Plan) : Array ByteArray :=
  plan.selected.map fun selection =>
    Proto.Wire.encodeBytes ByteArray.empty 1 (Grpc.encodeSelection selection)

def gather (rows : Array ByteArray) (overhead limit offset : Nat)
    (acc : ByteArray) : Nat → ByteArray
  | 0 => acc
  | fuel + 1 =>
    if h : offset < rows.size then
      let row := rows[offset]
      if overhead + Grpc.fieldBytes 2 (acc.size + row.size) > limit then acc
      else gather rows overhead limit (offset + 1) (acc ++ row) fuel
    else acc

/-- The server packs complete rows up to the caller's reply envelope. -/
def pack (rows : Array ByteArray) (offset overhead limit : Nat) : ByteArray :=
  gather rows overhead limit offset ByteArray.empty (rows.size - offset)


end Hydra.Scheduler.Grpc.Upload.Delivery
