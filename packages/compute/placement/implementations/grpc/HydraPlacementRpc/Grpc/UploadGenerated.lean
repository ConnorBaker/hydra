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

structure UploadId where
  upload_id : String := ""
  deriving Inhabited, ProtoMessage

structure UploadHeader where
  snapshot : ByteArray := ByteArray.empty
  request_count : String := ""
  deriving Inhabited, ProtoMessage

structure UploadInputPage where
  upload_id : String := ""
  offset : String := ""
  requests : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure UploadPosition where
  upload_id : String := ""
  position : String := ""
  deriving Inhabited, ProtoMessage

structure UploadRead where
  upload_id : String := ""
  position : String := ""
  reply_bytes : String := ""
  deriving Inhabited, ProtoMessage

structure UploadAck where
  upload_id : String := ""
  snapshot_id : String := ""
  position : String := ""
  total : String := ""
  deriving Inhabited, ProtoMessage

structure UploadOutputPage where
  range : ByteArray := ByteArray.empty
  selected : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

end hydra_scheduler_v1
