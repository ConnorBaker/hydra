/-
Copyright © 2026, Riley Betts Ltd (rileybetts.ai)
Derived via `ProtoSchema.ProtoMessage` (proto3 wire compatible).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Proto
public import HydraTransport.Proto.Schema

@[expose] public section

namespace hydra_worker_v1

open Hydra.Transport.Proto.ProtoSchema

structure HeldDispatch where
  request : String := ""
  generation : String := ""
  operation : String := ""
  claimant : String := ""
  assignment : String := ""
  profile : String := ""
  deriving Inhabited, ProtoMessage

structure Evidence where
  derivation_path : String := ""
  output_name : String := ""
  output_path : String := ""
  deriving Inhabited, ProtoMessage

@[proto_non_empty 1 3]
structure ControlRequest where
  dispatch : ByteArray := ByteArray.empty
  operation : UInt32 := 0
  evidence : ByteArray := ByteArray.empty
  reservation_scope : String := ""
  deriving Inhabited, ProtoMessage

@[proto_non_empty 1 6]
structure ControlReply where
  dispatch : ByteArray := ByteArray.empty
  operation : UInt32 := 0
  result : UInt32 := 0
  phase : UInt32 := 0
  local_result : UInt32 := 0
  evidence : ByteArray := ByteArray.empty
  reservation_scope : String := ""
  deriving Inhabited, ProtoMessage

end hydra_worker_v1
