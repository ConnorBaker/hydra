/-
Copyright © 2026, Riley Betts Ltd (rileybetts.ai)
Derived via `ProtoSchema.ProtoMessage` (proto3 wire compatible).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Proto
public import HydraTransport.Proto.Schema

@[expose] public section

namespace hydra_activities_v1

open Hydra.Transport.Proto.ProtoSchema

structure ActivityQuery where
  scope : String := ""
  dispatch : ByteArray := ByteArray.empty
  evidence : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure Activity where
  kind : String := ""
  subject : String := ""
  closed : Bool := false
  deriving Inhabited, ProtoMessage

structure ActivityReply where
  query : ByteArray := ByteArray.empty
  rows : ByteArray := ByteArray.empty
  observed : Bool := false
  deriving Inhabited, ProtoMessage

end hydra_activities_v1
