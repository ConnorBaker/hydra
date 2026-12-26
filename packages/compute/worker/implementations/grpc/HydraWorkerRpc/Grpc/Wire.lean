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

structure ControlRequest where
  dispatch : ByteArray := ByteArray.empty
  operation : UInt32 := 0
  evidence : ByteArray := ByteArray.empty
  reservation_scope : String := ""
  deriving Inhabited

def ControlRequest.schema : ProtoSchema :=
  [⟨1, .nonEmptyMessage, false⟩, ⟨2, .uint32, false⟩,
   ⟨3, .nonEmptyMessage, false⟩, ⟨4, .text, false⟩]

def ControlRequest.iso : MessageIso ControlRequest.schema ControlRequest where
  toValues m := (m.dispatch, m.operation, m.evidence, m.reservation_scope, ())
  ofValues v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1⟩

def ControlRequest.encode (m : ControlRequest) : ByteArray := ControlRequest.iso.encode m
def ControlRequest.decode (b : ByteArray) : Except String ControlRequest := ControlRequest.iso.decode b

public instance : ProtoMessage ControlRequest where
  schema := ControlRequest.schema
  iso := ControlRequest.iso
  left_inv := by intro x; cases x; rfl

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
