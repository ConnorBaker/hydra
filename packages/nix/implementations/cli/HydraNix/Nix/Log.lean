module

public import HydraJobsetApi.Store.Realization.Activity.Types
import HydraNix.Nix.Path
import Std.Sync.Mutex

/-! On-demand Nix log lookup for an explicitly enabled local store.
The service resolves a retained selection or build activity before calling
this adapter. Nix can replace a log or return it after the derivation has
gone. No attempt identity or build outcome follows from this lookup. -/

namespace Hydra.Store.Nix

private def limit := 64 * 1024

-- Keep the last complete block and the current partial block. Nix itself
-- can decompress the full log before writing any bytes to its stdout.
private def readTail (handle : IO.FS.Handle) : IO (Option Realization.Log) := do
  let mut previous := ByteArray.empty
  let mut current := ByteArray.empty
  let mut total := 0
  repeat
    let block ← handle.read (limit - current.size).toUSize
    if block.isEmpty then break
    total := total + block.size
    current := current ++ block
    if current.size == limit then
      previous := current
      current := ByteArray.empty
  let bytes := previous ++ current
  let mut start := bytes.size - limit
  -- The cut may be inside one UTF-8 scalar.
  if total > limit then
    for _ in [:3] do
      let some b := bytes[start]? | break
      unless 128 ≤ b && b < 192 do break
      start := start + 1
  let some text := String.fromUTF8? (bytes.extract start bytes.size) | return none
  return some { text, truncated := total > limit }

private def lookup (executable : System.FilePath) (store drv : String) :
    IO (Option Realization.Log) := do
  let untilMs := (← IO.monoMsNow) + 5000
  let child ← IO.Process.spawn {
    cmd := executable.toString
    args := #["--option", "substituters", "", "--store", store, "--read-log", "--", drv]
    stdin := .null, stdout := .piped, stderr := .null }
  let tail ← IO.asTask (readTail child.stdout) (prio := .dedicated)
  -- A successful exit need not close stdout if a descendant inherited
  -- the descriptor. Require both exit and end of stream by the deadline.
  let mut exited := false
  while (← IO.monoMsNow) < untilMs do
    unless exited do
      if let some code ← child.tryWait then
        unless code == 0 do return none
        exited := true
    if exited then
      if let .finished ← IO.getTaskState tail then
        return (← IO.wait tail).toOption.join
    IO.sleep 10
  unless exited do
    discard child.kill.toBaseIO
    discard child.wait
  return none

/-- Open a local reader with one lookup at a time. A concurrent request, missing
log, timeout, malformed path or failed tool yields no observation. A
successful tool may return an empty log. Present at most the last 64 KiB
of UTF-8 text. The five second timeout governs polling of the trusted
local process, without a hard bound on process creation or teardown. -/
public def openLogReader (executable : System.FilePath) (store : String)
    (dir : System.FilePath) : IO (String → IO (Option Realization.Log)) := do
  unless store == "daemon" || store == "local" do
    throw (IO.userError "build logs require a local or daemon store")
  let lock ← Std.Mutex.new ()
  return fun drv => do
    let some name := pathName? dir drv | return none
    unless name.endsWith ".drv" do return none
    let result ← lock.tryAtomically do
      return (← (lookup executable store drv).toBaseIO).toOption.join
    return result.join

end Hydra.Store.Nix
