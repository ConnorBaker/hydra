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

structure AuthorityPageRequest where
  authority : String := ""
  request : ByteArray := ByteArray.empty
  deriving Inhabited

def AuthorityPageRequest.schema : ProtoSchema :=
  [⟨9, .text, false⟩, ⟨10, .bytes, false⟩]

def AuthorityPageRequest.iso : MessageIso AuthorityPageRequest.schema AuthorityPageRequest where
  toValues m := (m.authority, m.request, ())
  ofValues v := ⟨v.1, v.2.1⟩

def AuthorityPageRequest.encode (m : AuthorityPageRequest) : ByteArray := AuthorityPageRequest.iso.encode m
def AuthorityPageRequest.decode (b : ByteArray) : Except String AuthorityPageRequest := AuthorityPageRequest.iso.decode b

structure AuthorityPageReply where
  authority : String := ""
  reply : ByteArray := ByteArray.empty
  deriving Inhabited

def AuthorityPageReply.schema : ProtoSchema :=
  [⟨9, .text, false⟩, ⟨11, .bytes, false⟩]

def AuthorityPageReply.iso : MessageIso AuthorityPageReply.schema AuthorityPageReply where
  toValues m := (m.authority, m.reply, ())
  ofValues v := ⟨v.1, v.2.1⟩

def AuthorityPageReply.encode (m : AuthorityPageReply) : ByteArray := AuthorityPageReply.iso.encode m
def AuthorityPageReply.decode (b : ByteArray) : Except String AuthorityPageReply := AuthorityPageReply.iso.decode b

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

structure AuthorityBlobChunkRequest where
  authority : String := ""
  request : ByteArray := ByteArray.empty
  deriving Inhabited

def AuthorityBlobChunkRequest.schema : ProtoSchema :=
  [⟨9, .text, false⟩, ⟨12, .bytes, false⟩]

def AuthorityBlobChunkRequest.iso : MessageIso AuthorityBlobChunkRequest.schema AuthorityBlobChunkRequest where
  toValues m := (m.authority, m.request, ())
  ofValues v := ⟨v.1, v.2.1⟩

def AuthorityBlobChunkRequest.encode (m : AuthorityBlobChunkRequest) : ByteArray := AuthorityBlobChunkRequest.iso.encode m
def AuthorityBlobChunkRequest.decode (b : ByteArray) : Except String AuthorityBlobChunkRequest := AuthorityBlobChunkRequest.iso.decode b

structure AuthorityBlobChunkReply where
  authority : String := ""
  reply : ByteArray := ByteArray.empty
  deriving Inhabited

def AuthorityBlobChunkReply.schema : ProtoSchema :=
  [⟨9, .text, false⟩, ⟨13, .bytes, false⟩]

def AuthorityBlobChunkReply.iso : MessageIso AuthorityBlobChunkReply.schema AuthorityBlobChunkReply where
  toValues m := (m.authority, m.reply, ())
  ofValues v := ⟨v.1, v.2.1⟩

def AuthorityBlobChunkReply.encode (m : AuthorityBlobChunkReply) : ByteArray := AuthorityBlobChunkReply.iso.encode m
def AuthorityBlobChunkReply.decode (b : ByteArray) : Except String AuthorityBlobChunkReply := AuthorityBlobChunkReply.iso.decode b

end hydra_evaluator_v1
