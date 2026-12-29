module

public import HydraCompletionApi.Completion
public import HydraQueue.BuildIngress
public import Proto
public import HydraTransport.Proto.Schema

/-! The canonical fields shared by the native BuildIngress server and reply readers. -/

@[expose] public section

open Hydra.Controller.BuildIngress
open Hydra.Completion (Key)
open Proto.Wire

namespace Hydra.Controller.BuildIngress.Native

/-- Maximum request payload in bytes. -/
def maxRequestBytes := 64 * 1024

/-- Append one unsigned protobuf field. -/
def number (bytes : ByteArray) (n : Nat) (value : UInt64) : ByteArray :=
  encodeVarint (encodeKey bytes n .varint) value

/-- Both peers read this key shape, with different field presence policies. -/
structure WireKey where
  request : UInt64 := 0
  generation : UInt64 := 0
  deriving Inhabited, Hydra.Transport.Proto.ProtoSchema.ProtoMessage

/-- Encode both key fields, including zero values. -/
def keyBytes (key : Key) : ByteArray :=
  number (number ByteArray.empty 1 key.request) 2 key.generation

/-- Append the Submit outcome to an echoed request. -/
def receipt (echo : ByteArray) : Result → ByteArray
  | .registered key => encodeBytes echo 2 (keyBytes key)
  | .conflict => encodeBytes echo 3 ByteArray.empty
  | .exhausted => encodeBytes echo 4 ByteArray.empty
  | .rejected => encodeBytes echo 5 ByteArray.empty

/-- Retain the exact original request as the first reply field. -/
def echo (input : ByteArray) := encodeBytes ByteArray.empty 1 input

end Hydra.Controller.BuildIngress.Native
