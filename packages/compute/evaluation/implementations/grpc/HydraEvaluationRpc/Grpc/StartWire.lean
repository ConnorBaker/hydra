/-
Copyright © 2026, Riley Betts Ltd (rileybetts.ai)
Derived via `ProtoSchema.ProtoMessage` (proto3 wire compatible).
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Grpc
public import Proto
public import HydraTransport.Grpc
public import HydraTransport.Proto.Schema

@[expose] public section

namespace hydra_evaluator_v1

open Hydra.Transport.Proto.ProtoSchema

structure StartRequest where
  invocation : String := ""
  attempt : String := ""
  profile : String := ""
  expected_binding : ByteArray := ByteArray.empty
  operation : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure StartReply where
  invocation : String := ""
  attempt : String := ""
  profile : String := ""
  admission : UInt32 := 0
  operation : ByteArray := ByteArray.empty
  deriving Inhabited, ProtoMessage

structure PrelaunchRequest where
  invocation : String := ""
  attempt : String := ""
  profile : String := ""
  expected_binding : ByteArray := ByteArray.empty
  operation : ByteArray := ByteArray.empty
  authority : String := ""
  deriving Inhabited, ProtoMessage

structure PrelaunchReply where
  invocation : String := ""
  attempt : String := ""
  profile : String := ""
  expected_binding : ByteArray := ByteArray.empty
  operation : ByteArray := ByteArray.empty
  disposition : UInt32 := 0
  authority : String := ""
  deriving Inhabited, ProtoMessage

structure StartAtAuthorityRequest where
  invocation : String := ""
  attempt : String := ""
  profile : String := ""
  expected_binding : ByteArray := ByteArray.empty
  operation : ByteArray := ByteArray.empty
  authority : String := ""
  deriving Inhabited

def StartAtAuthorityRequest.schema : ProtoSchema :=
  [⟨1, .text, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩,
   ⟨4, .bytes, false⟩, ⟨5, .bytes, false⟩, ⟨8, .text, false⟩]

def StartAtAuthorityRequest.iso : MessageIso StartAtAuthorityRequest.schema StartAtAuthorityRequest where
  toValues m := (m.invocation, m.attempt, m.profile, m.expected_binding, m.operation, m.authority, ())
  ofValues v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1⟩

def StartAtAuthorityRequest.encode (m : StartAtAuthorityRequest) : ByteArray := StartAtAuthorityRequest.iso.encode m
def StartAtAuthorityRequest.decode (b : ByteArray) : Except String StartAtAuthorityRequest := StartAtAuthorityRequest.iso.decode b

structure StartAtAuthorityReply where
  invocation : String := ""
  attempt : String := ""
  profile : String := ""
  expected_binding : ByteArray := ByteArray.empty
  operation : ByteArray := ByteArray.empty
  authority : String := ""
  admission : UInt32 := 0
  deriving Inhabited

def StartAtAuthorityReply.schema : ProtoSchema :=
  [⟨1, .text, false⟩, ⟨2, .text, false⟩, ⟨3, .text, false⟩, ⟨4, .bytes, false⟩,
   ⟨5, .bytes, false⟩, ⟨8, .text, false⟩, ⟨9, .uint32, false⟩]

def StartAtAuthorityReply.iso : MessageIso StartAtAuthorityReply.schema StartAtAuthorityReply where
  toValues m := (m.invocation, m.attempt, m.profile, m.expected_binding, m.operation, m.authority, m.admission, ())
  ofValues v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2.1⟩

def StartAtAuthorityReply.encode (m : StartAtAuthorityReply) : ByteArray := StartAtAuthorityReply.iso.encode m
def StartAtAuthorityReply.decode (b : ByteArray) : Except String StartAtAuthorityReply := StartAtAuthorityReply.iso.decode b

structure ListenerControlRequest where
  authority : String := ""
  has_epoch : UInt32 := 0
  epoch : String := ""
  expected_instance : String := ""
  deriving Inhabited, ProtoMessage

structure ListenerStatusReply where
  authority : String := ""
  has_epoch : UInt32 := 0
  epoch : String := ""
  listener_instance : String := ""
  draining : UInt32 := 0
  pending_starts : String := ""
  active_producers : String := ""
  active_attempts_json : String := ""
  deriving Inhabited, ProtoMessage

/-- Register a typed unary handler for `JobsetEvaluation/StartAtAuthority`. -/
def registerJobsetEvaluationStartAtAuthority (s : Grpc.Server)
    (h : StartAtAuthorityRequest → IO (StartAtAuthorityReply × Grpc.Status)) : Grpc.Server :=
  Hydra.Transport.Grpc.registerUnary s "hydra.evaluator.v1.JobsetEvaluation" "StartAtAuthority" fun reqBytes => do
    match StartAtAuthorityRequest.decode reqBytes with
    | .error e => return (ByteArray.empty, Grpc.Status.invalidArgument e)
    | .ok req =>
      let (resp, st) ← h req
      return (StartAtAuthorityReply.encode resp, st)

/-- Register a typed unary handler for `JobsetEvaluation/Prelaunch`. -/
def registerJobsetEvaluationPrelaunch (s : Grpc.Server)
    (h : PrelaunchRequest → IO (PrelaunchReply × Grpc.Status)) : Grpc.Server :=
  Hydra.Transport.Grpc.registerUnary s "hydra.evaluator.v1.JobsetEvaluation" "Prelaunch" fun reqBytes => do
    match PrelaunchRequest.decode reqBytes with
    | .error e => return (ByteArray.empty, Grpc.Status.invalidArgument e)
    | .ok req =>
      let (resp, st) ← h req
      return (PrelaunchReply.encode resp, st)

end hydra_evaluator_v1
