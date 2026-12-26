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

structure ManagedRequest where
  invocation : ByteArray := ByteArray.empty
  history : String := ""
  scope : String := ""
  claimant : String := ""
  kind : UInt32 := 0
  dispatch : ByteArray := ByteArray.empty
  boundary : String := ""
  occurrence : String := ""
  evidence : String := ""
  limit : UInt32 := 0
  request : String := ""
  generation : String := ""
  assignment : String := ""
  operation : String := ""
  authority : String := ""
  token : String := ""
  build : String := ""
  receiver : String := ""
  directory : String := ""
  deriving Inhabited, ProtoMessage

structure ManagedRow where
  dispatch : ByteArray := ByteArray.empty
  occurrence : String := ""
  deriving Inhabited, ProtoMessage

structure ManagedOffer where
  operation : String := ""
  claimant : String := ""
  descriptor : String := ""
  deriving Inhabited, ProtoMessage

structure ManagedReply where
  echo : ByteArray := ByteArray.empty
  outcome : UInt32 := 0
  boundary : String := ""
  occurrence : String := ""
  evidence : String := ""
  accepted : Bool := false
  rows : ByteArray := ByteArray.empty
  operation : String := ""
  assignment : String := ""
  descriptor : String := ""
  held : Bool := false
  offers : ByteArray := ByteArray.empty
  registration : String := ""
  deriving Inhabited, ProtoMessage

end hydra_authority_v1
