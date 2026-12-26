/-
Copyright © 2026, Riley Betts Ltd (rileybetts.ai)
Derived via `ProtoSchema.ProtoMessage` (proto3 wire compatible).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Proto
public import HydraTransport.Proto.Schema

@[expose] public section

namespace hydra_authority_v1

open Hydra.Transport.Proto.ProtoSchema

structure ManagedAdmissionRequest where
  invocation : ByteArray := ByteArray.empty
  history : String := ""
  scope : String := ""
  claimant : String := ""
  kind : UInt32 := 0
  dispatch : ByteArray := ByteArray.empty
  worker_instance : String := ""
  boundary : String := ""
  occurrence : String := ""
  deriving Inhabited, ProtoMessage

structure ManagedAdmissionReply where
  echo : ByteArray := ByteArray.empty
  outcome : UInt32 := 0
  boundary : String := ""
  occurrence : String := ""
  deriving Inhabited, ProtoMessage

end hydra_authority_v1
