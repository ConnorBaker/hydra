/-
Copyright © 2026, Riley Betts Ltd (rileybetts.ai)
Derived via `ProtoSchema.ProtoMessage` (proto3 wire compatible).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Proto
public import HydraTransport.Proto.Schema

@[expose] public section

namespace hydra_footprint_v1

open Hydra.Transport.Proto.ProtoSchema

structure FootprintRequest where
  invocation : ByteArray := ByteArray.empty
  store_scope : String := ""
  claimant : String := ""
  descriptor : String := ""
  request : String := ""
  generation : String := ""
  operation : String := ""
  expected : String := ""
  deriving Inhabited, ProtoMessage

structure FootprintReply where
  request_sha256 : String := ""
  missing_nar_bytes : String := ""
  deriving Inhabited, ProtoMessage

structure GroupRequest where
  batch : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

end hydra_footprint_v1
