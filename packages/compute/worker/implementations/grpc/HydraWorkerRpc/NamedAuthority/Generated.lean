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

structure AuthorityRequest where
  invocation : ByteArray := ByteArray.empty
  history : String := ""
  scope : String := ""
  claimant : String := ""
  operation : UInt32 := 0
  dispatch : ByteArray := ByteArray.empty
  decision : UInt32 := 0
  «instance» : String := ""
  deriving Inhabited, ProtoMessage

structure AuthorityReply where
  echo : ByteArray := ByteArray.empty
  result : UInt32 := 0
  deriving Inhabited, ProtoMessage

structure WorkerRouteReceipt where
  echo : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

end hydra_authority_v1
