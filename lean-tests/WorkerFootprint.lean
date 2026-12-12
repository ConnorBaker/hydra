import Hydra.Agent.Grpc.Footprint
import Hydra.Agent.LaunchScope.Preparation
import Hydra.Completion.ResourceReservation

/-! A measured zero needs the exact request, even if the operation and
incarnation are unchanged. Test the unary handler without touching a store. -/

open Hydra.Agent.Grpc.Footprint
open Hydra.Agent.LaunchScope.Preparation
open hydra_footprint_v1

private def nonce (n : UInt8) := ByteArray.mk (Array.replicate 32 n)
private def scope := "worker-a/instance-2"

private def sample (origin target : String) : IO Call := do
  let work ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode {
    profile := "builder", derivationPath := "/nix/store/00000000000000000000000000000000-test.drv"
    outputName := "out", storeDir := some "/nix/store", originStore := some origin
    targetStore := some target })
  let outer ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 2⟩]⟩)
  return ⟨⟨3, 4⟩, 5, ⟨7, some (2 ^ 70), outer⟩⟩

-- The script accepts exactly two cache path-info queries followed by one
-- query of the selected receiving store. It records every invocation.
private def registrations (python chmod script : String) (dir : System.FilePath) : IO Unit := do
  let nix := dir / "nix"
  IO.FS.writeFile nix (s!"#!{python}\n" ++ (← IO.FS.readFile script))
  let result ← IO.Process.output { cmd := chmod, args := #["+x", nix.toString] }
  unless result.exitCode == 0 do throw (IO.userError result.stderr)
  let cache : Hydra.Store.Nix.Client := ⟨nix, "https://cache.test"⟩
  let daemon := "daemon?real=/host/nix/store"
  for (store, policy) in [(daemon, LaunchCache.direct cache), ("local", .managed cache)] do
    let client : Hydra.Store.Nix.Client := ⟨nix, store⟩
    let route : ProvisionedScope := ⟨⟨"builder", client, client, "/nix/store", #["fixture"]⟩, policy⟩
    let worker := handle 7 scope (footprint nix (Std.HashMap.emptyWithCapacity.insert "builder" route))
    let check (mode origin target : String) (expected : Option Nat) (queries : Nat) := do
      IO.FS.writeFile (dir / "case") (mode ++ "\n" ++ store)
      IO.FS.writeFile (dir / "calls") ""
      let request := encodeRequest (nonce 2) scope (← sample origin target)
      let (bytes, status) ← worker request
      let calls ← IO.FS.lines (dir / "calls")
      unless calls == #[cache.store, cache.store, store].take queries do
        throw (IO.userError s!"unexpected {mode} metadata queries: {calls}")
      if let some n := expected then
        unless status.code == .ok && decodeReply request bytes == some n do
          throw (IO.userError s!"expected {n} missing bytes for {mode} at {store}")
      else unless status.code == .unavailable && bytes.isEmpty do
        throw (IO.userError s!"unexpected estimate for {mode} at {store}")
    check "wrong-origin" "other" store none 0
    check "wrong-target" store "other" none 0
    check "source-null" store store none 2
    for mode in ["orphan", "missing-row", "changed"] do check mode store store none 3
    check "empty" store store (some 128) 3
    check "partial" store store (some 37) 3
    check "complete" store store (some 0) 3

def main (args : List String) : IO Unit := do
  let [python, chmod, script] := args | throw (IO.userError "expected Python, chmod and path-info fixture")
  IO.FS.withTempDir (registrations python chmod script)
  let call ← sample "local" "local"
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
