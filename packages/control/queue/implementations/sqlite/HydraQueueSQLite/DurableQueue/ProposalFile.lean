module

public import HydraAdmission.ProposalBatch
import HydraFoundation.Hex
import Lean.Data.Json
import Std.Data.HashSet.Basic

/-! One advisory file for a named SQLite queue. A launcher owns a fresh
private directory for one scheduler process and its gateway. No file
survives as an input to the next deployment. -/

namespace Hydra.Controller.DurableQueue.ProposalFile

open Lean ProposalBatch

deriving instance ToJson, FromJson for ProposalBatch.Scope
deriving instance ToJson, FromJson for Row
deriving instance ToJson, FromJson for Batch

private def limit := 262144
private def path (directory : System.FilePath) := directory / "proposal-v1.json"

/-- Replace a complete batch atomically. An oversized batch clears the
observation instead of assigning new ordinals to a truncated selection. -/
public def writer (directory : System.FilePath) (scope : ProposalBatch.Scope) : Writer := fun rows => do
  unless directory.isAbsolute do throw (IO.userError "expected a private proposal directory")
  let token := Hydra.Hex.encode (← IO.getRandomBytes 16)
  let data := if rows.size > 1024 then "" else (toJson (Batch.mk scope token rows)).compress
  let temporary := directory / s!"proposal-{token}.tmp"
  let handle ← IO.FS.Handle.mk temporary .writeNew
  try
    if data.utf8ByteSize ≤ limit then handle.putStr data
    handle.flush
    IO.FS.rename temporary (path directory)
  catch e =>
    IO.FS.removeFile temporary
    throw e

private def decode (scope : ProposalBatch.Scope) (bytes : ByteArray) : Option Batch := do
  guard (bytes.size ≤ limit)
  let text ← String.fromUTF8? bytes
  let batch : Batch ← ((Json.parse text).bind fromJson?).toOption
  guard (batch.scope = scope ∧ batch.token.length = 32 ∧ batch.rows.size ≤ 1024)
  guard (batch.token.toList.all fun c => "0123456789abcdef".toList.contains c)
  guard (!batch.rows.isEmpty && (toJson batch).compress == text)
  let mut seen : Std.HashSet (UInt64 × UInt64) := {}
  for row in batch.rows do
    let (duplicate, next) := seen.containsThenInsert (row.request, row.generation)
    guard (!duplicate)
    seen := next
  return batch

/-- Absence, a different queue and malformed or incomplete reads leave
the independent grant and registration observations available. -/
public def reader (directory : System.FilePath) : Reader := fun scope => do
  unless directory.isAbsolute do return none
  try
    IO.FS.withFile (path directory) .read fun handle => do
      return decode scope (← handle.read (limit + 1).toUSize)
  catch _ => return none

end Hydra.Controller.DurableQueue.ProposalFile
