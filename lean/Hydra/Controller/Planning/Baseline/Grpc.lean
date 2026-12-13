import Hydra.Controller.Planning.Baseline.Generated
import Hydra.Controller.Planning.Baseline
import Hydra.Transport.Grpc

/-! A read-only endpoint for one independently sampled population. The
caller supplies only a challenge. The relay checks the meter identity, age,
counter continuity and high-water mark independently of this exchange. -/

namespace Hydra.Controller.Planning.Baseline.Grpc

open Hydra.Usage
open hydra_baseline_v1 (Challenge Observation)

deriving instance DecidableEq for PhaseSampler.Reading, Pair

private def service := "hydra.baseline.v1.Baseline"
private def method := "Latest"
private def challengeSize := 34
private def maxReply := 16384
private def maxReceived := 32768

def encodeRequest (nonce : ByteArray) : ByteArray := Challenge.encode ⟨nonce⟩

private def challenge (bytes : ByteArray) : Option ByteArray := do
  guard (bytes.size == challengeSize)
  let request ← (Challenge.decode bytes).toOption
  guard (request.nonce.size == 32)
  return request.nonce

def decodeRequest (bytes : ByteArray) : Option ByteArray :=
  (challenge bytes).filter (fun nonce => bytes == encodeRequest nonce)

theorem decodeRequest_exact {bytes nonce : ByteArray} (accepted : decodeRequest bytes = some nonce) :
    bytes = encodeRequest nonce := by
  simpa using (Option.filter_eq_some_iff.mp accepted).2

private def encodeReading (reading : PhaseSampler.Reading) : ByteArray :=
  hydra_baseline_v1.Reading.encode ⟨reading.incarnation, toString reading.clockUsec,
    reading.cpuUsec.elim "" toString, reading.runnableMilli.elim "" toString,
    reading.memoryBytes.elim "" toString⟩

private def decodeReading (bytes : ByteArray) : Option PhaseSampler.Reading := do
  let r ← (hydra_baseline_v1.Reading.decode bytes).toOption
  return ⟨r.incarnation, ← r.clock_usec.toNat?, r.cpu_usec.toNat?,
    r.runnable_milli.toNat?, r.memory_bytes.toNat?⟩

/-- Keep both incarnations and all optional readings. The UTC calibration
belongs to the sample and never advances on a repeat read. -/
def encodeReply (nonce : ByteArray) (pair : Pair) : ByteArray :=
  let m := pair.meter
  let domain : UInt32 := match m.scope.domain with
    | .process => 1
    | .ownedProcesses => 2
    | .resourceGroup => 3
  let basis : UInt32 := match m.scope.memoryBasis with
    | none => 0
    | some .charged => 1
    | some .physicalFootprint => 2
  Observation.encode ⟨nonce, m.worker, m.scope.provider, m.scope.identity,
    domain, basis, m.incarnation, m.clockId, encodeReading pair.first,
    encodeReading pair.last, toString pair.lastAtMs⟩

private def observation (nonce bytes : ByteArray) : Option Pair := do
  guard (nonce.size == 32 && bytes.size ≤ maxReply)
  let m ← (Observation.decode bytes).toOption
  let domain : PhaseProfile.Domain ← match m.domain with
    | 1 => some .process
    | 2 => some .ownedProcesses
    | 3 => some .resourceGroup
    | _ => none
  let basis : Option PhaseProfile.MemoryBasis ← match m.memory_basis with
    | 0 => some none
    | 1 => some (some .charged)
    | 2 => some (some .physicalFootprint)
    | _ => none
  return ⟨⟨m.worker, ⟨m.provider, m.identity, domain, basis⟩, m.incarnation, m.clock_id⟩,
    ← decodeReading m.first, ← decodeReading m.last, ← m.last_at_ms.toNat?⟩

def decodeReply (nonce bytes : ByteArray) : Option Pair :=
  (observation nonce bytes).filter (fun pair => bytes == encodeReply nonce pair)

theorem decodeReply_exact {nonce bytes : ByteArray} {pair : Pair}
    (accepted : decodeReply nonce bytes = some pair) : bytes = encodeReply nonce pair := by
  simpa using (Option.filter_eq_some_iff.mp accepted).2

/-- Supply the latest-value cell, never the sampling action. A successful
reply must decode to that exact sample on this challenge. -/
def handle (latest : IO (Option Pair)) : _root_.Grpc.UnaryHandler := fun bytes => do
  let some nonce := decodeRequest bytes
    | return (ByteArray.empty, .invalidArgument "invalid baseline challenge")
  let .ok (some pair) ← latest.toBaseIO
    | return (ByteArray.empty, .unavailable "no baseline observation")
  let reply := encodeReply nonce pair
  unless decodeReply nonce reply = some pair do
    return (ByteArray.empty, .unavailable "baseline reply exceeds limits or failed validation")
  return (reply, .ok)

/-- Accept exactly one uncompressed challenge on the dedicated listener. -/
def handler (latest : IO (Option Pair)) : H2.StreamHandler :=
  let server := Hydra.Transport.Grpc.registerUnary { _root_.Grpc.Server.empty with maxMsgSize := challengeSize }
    service method (handle latest)
  let dispatch : H2.StreamHandler := server.handlerFor
  Hydra.Transport.Grpc.limitUnaryRequest challengeSize fun stream headers data ended sent => do
    if ended then
      let frame := Bytes.Slice.ofByteArray data
      unless data.size == challengeSize + 5 && frame.get! 0 == 0 &&
          Bytes.BE.readU32 frame 1 == some challengeSize.toUInt32 do
        let status := _root_.Grpc.Status.invalidArgument "expected one baseline challenge"
        return { headers := _root_.Grpc.Metadata.trailersOnly status }
    dispatch stream headers data ended sent

def serve (host : String) (port : UInt16) (latest : IO (Option Pair)) : IO Unit :=
  Hydra.Transport.Grpc.listenH2c { host, port } (handler latest)

/-- Fetch one bounded unary response for this endpoint and deadline. -/
def fetch (endpoint : Hydra.Transport.Grpc.Endpoint) (deadline : Nat)
    (request : ByteArray) : IO ByteArray :=
  endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some maxReceived) fun connection => do
    let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection maxReceived
      service method endpoint.authority request
    Hydra.Transport.Grpc.unaryBody "baseline" maxReply response

/-- A transport failure or a malformed reply leaves the sample unavailable.
A fresh challenge can receive the same old measurement. -/
def read (endpoint : Hydra.Transport.Grpc.Endpoint) : IO (Option Pair) := do
  let attempt : IO (Option Pair) := do
    let deadline ← endpoint.deadline
    let nonce ← IO.getRandomBytes 32
    let bytes ← fetch endpoint deadline (encodeRequest nonce)
    let pair := decodeReply nonce bytes
    if (← IO.monoMsNow) ≥ deadline then return none
    return pair
  try attempt catch _ => pure none

/-- Both decoders check the nonce length. At that length, the request
has a common protobuf header followed by the complete nonce. -/
theorem same_nonce {sent received response : ByteArray} {pair : Pair}
    (request : decodeRequest (encodeRequest sent) = some received)
    (reply : decodeReply sent response = some pair) : sent = received ∧ sent.size = 32 := by
  have first : sent.size = 32 := by
    by_contra wrong
    simp [decodeReply, observation, wrong] at reply
  have second : received.size = 32 := by
    have read := (Option.filter_eq_some_iff.mp request).1
    unfold challenge at read
    simp [Option.bind_eq_some_iff, guard] at read
    obtain ⟨_, _, _, size, rfl⟩ := read
    exact size
  have eq := decodeRequest_exact request
  refine ⟨?_, first⟩
  simpa [encodeRequest, Challenge.encode, ByteArray.isEmpty, first, second,
    Proto.Wire.encodeBytes, Bytes.Pool.pushBytes, ByteArray.append_right_inj] using eq

end Hydra.Controller.Planning.Baseline.Grpc
