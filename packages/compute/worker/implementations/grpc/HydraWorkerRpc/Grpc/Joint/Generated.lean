/-
Copyright © 2026, Riley Betts Ltd (rileybetts.ai)
Derived via `ProtoSchema.ProtoMessage` (proto3 wire compatible).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Proto
public import HydraTransport.Proto.Schema

@[expose] public section

namespace hydra_joint_v2

open Hydra.Transport.Proto.ProtoSchema

structure JointRequest where
  invocation : ByteArray := ByteArray.empty
  history : String := ""
  scope : String := ""
  boundary : String := ""
  dispatch : ByteArray := ByteArray.empty
  command : String := ""
  expected : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure JointReply where
  request : ByteArray := ByteArray.empty
  outcome : String := ""
  selection : ByteArray := ByteArray.empty
  successor : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

end hydra_joint_v2
