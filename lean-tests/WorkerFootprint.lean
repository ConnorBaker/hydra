import Hydra.Agent.Grpc.Footprint
import Hydra.Completion.ResourceReservation

/-! A measured zero needs the exact request, even if the operation and
incarnation are unchanged. Test the unary handler without touching a store. -/

open Hydra.Agent.Grpc.Footprint
open hydra_footprint_v1

private def nonce (n : UInt8) := ByteArray.mk (Array.replicate 32 n)
private def scope := "worker-a/instance-2"

private def sample : IO Call := do
  let work ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode {
    profile := "builder", derivationPath := "/nix/store/00000000000000000000000000000000-test.drv"
    outputName := "out", storeDir := some "/nix/store", originStore := some "local"
    targetStore := some "local" })
  let outer ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 2⟩]⟩)
  return ⟨⟨3, 4⟩, 5, ⟨7, some (2 ^ 70), outer⟩⟩

def main : IO Unit := do
  let call ← sample
  let request := encodeRequest (nonce 0) scope call
  let reads ← IO.mkRef 0
  let worker := handle 7 scope fun descriptor => do
    reads.modify (· + 1)
    unless descriptor == call.request.descriptor do throw (IO.userError "changed descriptor")
    return some 0
  let (reply, status) ← worker request
  unless status.code == .ok && decodeReply request reply == some 0 do
    throw (IO.userError "lost measured zero")
  let wire ← IO.ofExcept (FootprintRequest.decode request)
  let answer ← IO.ofExcept (FootprintReply.decode reply)
  for changed in [{ wire with invocation := nonce 1 }, { wire with store_scope := "old-store" },
      { wire with claimant := "8" }, { wire with operation := "6" }, { wire with request := "2" },
      { wire with generation := "3" }, { wire with expected := "" }, { wire with descriptor := "other" }] do
    if (decodeReply changed.encode reply).isSome then throw (IO.userError "replayed footprint")
  for bad in [{ wire with invocation := ByteArray.empty }.encode,
      { wire with store_scope := "old-store" }.encode, { wire with claimant := "8" }.encode,
      { wire with expected := "001" }.encode, { wire with descriptor := "profile" }.encode,
      request ++ request] do
    let (_, rejected) ← worker bad
    if rejected.code == .ok || (← reads.get) != 1 then throw (IO.userError "unexpected probe")
  for bad in [reply ++ reply, { answer with missing_nar_bytes := "" }.encode,
      { answer with missing_nar_bytes := "00" }.encode, { answer with request_sha256 := "" }.encode] do
    if (decodeReply request bad).isSome then throw (IO.userError "accepted malformed reply")
  for probe in [pure none, throw (IO.userError "lost probe"), pure (some (10 ^ 64))] do
    let (bytes, result) ← handle 7 scope (fun _ => probe) request
    unless result.code == .unavailable && bytes.isEmpty do throw (IO.userError "failure became a hit")
  let bound := 10 ^ 64 - 1
  let large := encodeReply request bound
  unless large.size == 132 && decodeReply request large == some bound do
    throw (IO.userError "reply boundary changed")
  IO.println "Worker footprint matched the exact observation and distinguished unavailable from zero"
