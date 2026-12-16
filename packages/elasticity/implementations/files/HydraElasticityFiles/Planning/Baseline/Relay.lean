module

public import HydraElasticity.Planning.Baseline.Relay.Core
public import HydraPlanning.Planning.Baseline.Json
import HydraFoundation.Hex
import Std.Time

/-! Single-writer publication into an operator-provisioned directory on a
filesystem with atomic same-directory rename. Keep the published file and
its original meter binding through restarts. -/

namespace Hydra.Controller.Planning.Baseline.Relay

open Lean

/-- The peer supplies measurements only. The local operator selects the
route, expected meter, freshness policy and output file. -/
public structure Config where
  host : String
  port : Nat
  timeoutMs : Nat
  intervalMs : Nat
  meter : FilePolicy
  deriving FromJson

/-- Validate the independent route and the scaler's policy before polling. -/
public def Config.validate (config : Config) : Except String Unit := do
  unless !config.host.isEmpty && !config.host.toList.any (fun c => c.toNat ≤ 32 || c.toNat == 127) &&
      0 < config.port && config.port < UInt16.size do
    throw "expected a relay host and port in 1 through 65535"
  unless 0 < config.timeoutMs && config.timeoutMs < UInt32.size &&
      0 < config.intervalMs && config.intervalMs < UInt32.size do
    throw "expected positive 32-bit timeoutMs and intervalMs"
  let policy := config.meter
  unless WarmPool.Pressure.identified policy.expected &&
      policy.maxAgeUsec > 0 && policy.persistUsec > 0 do
    throw "expected a pinned meter with positive freshness limits"
  let some name := policy.sample.fileName | throw "expected a relay sample file"
  unless policy.sample.isAbsolute && !policy.sample.toString.contains '\x00' &&
      name != "." && name != ".." do
    throw "expected an absolute relay sample file"
  -- A first publication must not create its destination during staging.
  -- Other relays can share this directory, even on case-folding filesystems.
  let folded := name.toLower
  if folded.startsWith ".hydra-" && (Hydra.Hex.decode (folded.drop 7).toString).any (·.size == 16) then
    throw "relay sample file uses a reserved staging name"

-- Absent means initial publication. Never treat corrupt, oversized or
-- unrelated state as a reset of the replay boundary.
private def retained (policy : FilePolicy) : IO (Option Pair) := do
  let path := policy.sample
  match ← path.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return none
  | .error error => throw error
  | .ok info =>
    unless info.type == .file do throw (IO.userError "expected a regular relay sample file")
  IO.FS.withFile path .read fun file => do
    let bytes ← file.read 65536
    unless (← file.read 1).isEmpty do throw (IO.userError "oversized relay sample")
    let some text := String.fromUTF8? bytes | throw (IO.userError "invalid relay sample encoding")
    let pair ← IO.ofExcept (Json.parse text >>= fromJson?)
    unless compatible policy.toPolicy pair do throw (IO.userError "invalid or unrelated retained meter")
    return some pair

private def timely (policy : Policy) (previous : Option Pair) (pair : Pair)
    (deadline : Nat) : IO Bool := do
  let .ofNat cut := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val | return false
  return (← IO.monoMsNow) < deadline && accepts policy previous pair cut

private def stage (path : System.FilePath) (bytes : ByteArray) : IO Unit :=
  IO.FS.withFile path .writeNew fun file => do
    try
      file.write bytes
      file.flush
    catch error =>
      discard <| (IO.FS.removeFile path).toBaseIO
      throw error

private def replace (policy : FilePolicy) (previous : Option Pair) (pair : Pair)
    (deadline : Nat) (staging : System.FilePath) : IO (Option Pair) := do
  unless ← timely policy.toPolicy previous pair deadline do return none
  IO.FS.rename staging policy.sample
  return some pair

/-- Poll a bounded reader. Only the local policy selects the output. Check
the deadline and freshness on receipt and after writing, before rename.
Readers must check freshness again at use. Require a single trusted writer
and a protected directory. Atomic visibility does not imply crash durability. -/
public def relayOnce (config : Config) (read : IO (Option Pair)) : IO (Option Pair) := do
  IO.ofExcept config.validate
  let policy := config.meter
  let previous ← retained policy
  let deadline := (← IO.monoMsNow) + config.timeoutMs
  let .ok (some pair) ← read.toBaseIO | return none
  unless ← timely policy.toPolicy previous pair deadline do return none
  let bytes := pair.encode.compress.toUTF8
  if bytes.size > 65536 then return none
  let some parent := policy.sample.parent | throw (IO.userError "missing sample directory")
  let staging := parent / (".hydra-" ++ Hydra.Hex.encode (← IO.getRandomBytes 16))
  stage staging bytes
  try replace policy previous pair deadline staging
  finally
    discard <| (IO.FS.removeFile staging).toBaseIO

end Hydra.Controller.Planning.Baseline.Relay
