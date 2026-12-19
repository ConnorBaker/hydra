module

public import HydraEvaluation.IetsJournal.Reader
public import HydraEvaluation.ManagedIets.Descriptor
public import HydraEvaluationApi.JournalAuthority

/-! Retain one protected managed evaluator join observation separately from
the evaluation journal. Readers compare an exact claim with the archived
bytes. Authenticity depends on the trusted capture directory and publisher. -/

namespace Hydra.Evaluator.ManagedIets.JoinReceipt

open Lean (Json toJson)

/-- The attributed command whose manager reported whole-execution exit. -/
public structure Claim where
  /-- The identity checked by the protected journal open. -/
  authority : JournalAuthority.Id
  /-- Invocation and attempt number of the producer. -/
  attempt : Journal.Attempt
  /-- Exact journal source, including the producer operation token. -/
  source : ByteArray
  /-- The producer used to assemble the command. -/
  provider : Provider
  /-- The system manager's unit for the command. -/
  unit : String
  /-- Reports confirmed against the command exit receipt. -/
  reportCount : Nat
  /-- Exit status from that same command receipt. -/
  exitCode : UInt32

/-- Include every attribution field in the versioned canonical record. -/
public def Claim.encode (claim : Claim) : String :=
  (Json.mkObj [("version", toJson (1 : Nat)), ("authority", toJson claim.authority.val),
    ("invocation", toJson claim.attempt.invocation), ("attempt", toJson claim.attempt.number),
    ("source", toJson (claim.source.data.map UInt8.toNat)), ("provider", toJson claim.provider),
    ("unit", toJson claim.unit), ("reportCount", toJson claim.reportCount), ("exitCode", toJson claim.exitCode.toNat)]).compress

/-- Validate a unit's exact namespace before using it as a file address. -/
public def Claim.path (claim : Claim) (directory : System.FilePath) : Except String System.FilePath := do
  unless directory.isAbsolute do throw "expected a protected absolute evaluator directory"
  let some nonce := IetsJournal.commandNonce? claim.unit | throw "invalid evaluator join unit"
  return directory / s!"{nonce}.joined.json"

private def read? (file : System.FilePath) : IO (Option String) :=
  tryCatch (do pure (some (← IO.FS.readFile file))) fun
  | .noFileOrDirectory .. => pure none
  | error => throw error

/-- A missing file gives no join observation. Accept the exact canonical
record for the independently supplied claim in the protected directory. -/
public def Claim.confirmed (claim : Claim) (directory : System.FilePath) : IO Bool := do
  let file ← IO.ofExcept (claim.path directory)
  return (← read? file) == some claim.encode

end Hydra.Evaluator.ManagedIets.JoinReceipt
