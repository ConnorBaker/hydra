/-
Copyright © 2026, Riley Betts Ltd (rileybetts.ai)
Derived via `ProtoSchema.ProtoMessage` (proto3 wire compatible).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Proto
public import HydraTransport.Proto.Schema

@[expose] public section

namespace hydra_evaluator_v1

open Hydra.Transport.Proto.ProtoSchema

structure PageRequest where
  invocation : String := ""
  attempt : String := ""
  start : String := ""
  limit : UInt32 := 0
  deriving Inhabited, ProtoMessage

structure PageReply where
  invocation : String := ""
  attempt : String := ""
  start : String := ""
  disposition : UInt32 := 0
  boundary : String := ""
  source : ByteArray := ByteArray.empty
  reports : ByteArray := ByteArray.empty
  terminal : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure ReportAt where
  ordinal : String := ""
  payload : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure Terminal where
  report_count : String := ""
  outcome : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

@[proto_tags 9 10]
structure AuthorityPageRequest where
  authority : String := ""
  request : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

@[proto_tags 9 11]
structure AuthorityPageReply where
  authority : String := ""
  reply : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure BlobChunkRequest where
  kind : UInt32 := 0
  invocation : String := ""
  attempt : String := ""
  ordinal : String := ""
  offset : String := ""
  limit : UInt32 := 0
  deriving Inhabited, ProtoMessage

structure BlobChunkReply where
  kind : UInt32 := 0
  invocation : String := ""
  attempt : String := ""
  ordinal : String := ""
  offset : String := ""
  primary_size : String := ""
  secondary_size : String := ""
  source : ByteArray := ByteArray.empty
  terminal : ByteArray := ByteArray.empty
  report_count : String := ""
  outcome_size : String := ""
  outcome_snapshot : ByteArray := ByteArray.empty
  payload : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

@[proto_tags 9 12]
structure AuthorityBlobChunkRequest where
  authority : String := ""
  request : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

@[proto_tags 9 13]
structure AuthorityBlobChunkReply where
  authority : String := ""
  reply : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

end hydra_evaluator_v1
