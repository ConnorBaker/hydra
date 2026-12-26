/-
Copyright © 2026, Riley Betts Ltd (rileybetts.ai)
Derived via `ProtoSchema.ProtoMessage` (proto3 wire compatible).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Proto
public import HydraTransport.Proto.Schema

@[expose] public section

namespace hydra_baseline_v1

open Hydra.Transport.Proto.ProtoSchema

structure Challenge where
  nonce : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure Reading where
  incarnation : String := ""
  clock_usec : String := ""
  cpu_usec : String := ""
  runnable_milli : String := ""
  memory_bytes : String := ""
  deriving Inhabited, ProtoMessage

structure Observation where
  nonce : ByteArray := ByteArray.empty
  worker : String := ""
  provider : String := ""
  identity : String := ""
  domain : UInt32 := 0
  memory_basis : UInt32 := 0
  incarnation : String := ""
  clock_id : String := ""
  first : ByteArray := ByteArray.empty
  last : ByteArray := ByteArray.empty
  last_at_ms : String := ""
  deriving Inhabited, ProtoMessage

end hydra_baseline_v1
