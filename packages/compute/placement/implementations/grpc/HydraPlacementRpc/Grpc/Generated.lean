/-
Copyright © 2026, Riley Betts Ltd (rileybetts.ai)
Derived via `ProtoSchema.ProtoMessage` (proto3 wire compatible).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Proto
public import HydraTransport.Proto.Schema

@[expose] public section

namespace hydra_scheduler_v1

open Hydra.Transport.Proto.ProtoSchema

structure Resource where
  name : String := ""
  units : String := ""
  deriving Inhabited, ProtoMessage

structure ResourceVector where
  entries : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure Alternative where
  id : String := ""
  machine : String := ""
  demand : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure AlternativeBatch where
  entries : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure PlanningRequest where
  id : String := ""
  kind : UInt32 := 0
  alternatives : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure RequestBatch where
  entries : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure PlanRequest where
  snapshot_id : String := ""
  capacity : ByteArray := ByteArray.empty
  held : ByteArray := ByteArray.empty
  requests : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure Selection where
  request_id : String := ""
  alternative_id : String := ""
  machine : String := ""
  deriving Inhabited, ProtoMessage

structure SelectionBatch where
  entries : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure PlanReply where
  snapshot_id : String := ""
  selected : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

end hydra_scheduler_v1
