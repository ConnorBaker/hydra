/-
Copyright © 2026, Riley Betts Ltd (rileybetts.ai)
Derived via `ProtoSchema.ProtoMessage` (proto3 wire compatible).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Proto
public import HydraTransport.Proto.Schema

@[expose] public section

namespace hydra_delivery_v1

open Hydra.Transport.Proto.ProtoSchema

structure Order where
  receiver : String := ""
  directory : String := ""
  history : String := ""
  scope : String := ""
  request : String := ""
  generation : String := ""
  operation : String := ""
  assignment : String := ""
  claimant : String := ""
  descriptor : String := ""
  source : String := ""
  receipt : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure Request where
  order : ByteArray := ByteArray.empty
  nonce : String := ""
  action : UInt32 := 0
  reference : String := ""
  deriving Inhabited, ProtoMessage

structure Reply where
  request : ByteArray := ByteArray.empty
  outcome : UInt32 := 0
  report : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure ArchiveRequest where
  selection : ByteArray := ByteArray.empty
  receiver : String := ""
  challenge : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure ArchiveReply where
  request : ByteArray := ByteArray.empty
  event : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

end hydra_delivery_v1
