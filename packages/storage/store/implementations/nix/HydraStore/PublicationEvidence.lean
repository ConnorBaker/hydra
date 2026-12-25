module

public import HydraStoreApi.PublicationEvidence
public import HydraNix.Nix
import Std.Data.TreeMap.Lemmas
import Vir.Hash

namespace Hydra.Store.PublicationEvidence

open Lean

/-- Version 2 native receipts commit to the compact UTF-8 JSON array of
path/metadata pairs in path order with sorted, duplicate-free references.
The SQL reference limit is independent of the number of rows. -/
public def closureSha256 (table : Table) : String :=
  let rows := (table.map fun _ row => row.normalized).toList
  Vir.sha256 (Lean.toJson rows).compress.toUTF8

/-- Compare each direct query as a set, including empty rows. -/
@[expose] public def checkReferences (client : Nix.Client) (table : Table) :
    List String → IO Unit
  | [] => pure ()
  | path :: rest => do
    let some row := table[path]? | throw (IO.userError s!"missing metadata for {path}")
    let direct ← client.references path
    unless { row with references := direct }.normalized = row.normalized do
      throw (IO.userError s!"Nix direct references differ for {path}")
    checkReferences client table rest

/-- Opt-in replay of both query forms against a captured root. Checks
registration reports only. Neither the selector nor these path queries
establish physical identity, NAR availability or continuous retention. -/
@[expose] public def Receipt.auditQueries (receipt : Receipt) (client : Nix.Client)
    (root : Artifact) : IO (Array String) := do
  unless receipt.selector == client.store && receipt.roots.toList.any (fun a => decide (a = root)) do
    throw (IO.userError "expected the captured store selector and root")
  let paths ← client.requisites root.path
  unless checkRequisites receipt.table root.path paths do
    throw (IO.userError "Nix requisites differ from the recorded closure")
  checkReferences client receipt.table paths.toList
  return paths

/-- Preserve every occurrence in the selection, including repeated roots.
Check each recursive answer before combining their paths. -/
@[expose] public def requisitesFor (client : Nix.Client) (table : Table) :
    List Artifact → IO (List String)
  | [] => pure []
  | root :: rest => do
    let paths ← client.requisites root.path
    unless checkRequisites table root.path paths do
      throw (IO.userError s!"Nix requisites differ for {root.path}")
    return paths.toList ++ (← requisitesFor client table rest)


/-- Audit one complete selection. Check the direct row of a shared
dependency once. Output names and attachments belong to the caller's
selection check. This operation does not acquire a lease. -/
@[expose] public def Receipt.auditSelection (receipt : Receipt) (client : Nix.Client) : IO Unit := do
  unless receipt.selector == client.store do
    throw (IO.userError "expected the captured store selector")
  let paths ← requisitesFor client receipt.table receipt.roots.toList
  unless exactCoverage receipt.table paths do
    throw (IO.userError "the selected closures do not cover precisely the recorded rows")
  checkReferences client receipt.table receipt.table.keys

private def invoke (nix : System.FilePath) (client : Nix.Client) (arguments : Array String)
    (input : Option String := none) : IO String := do
  let result ← IO.Process.output {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command", "--store", client.store] ++ arguments
  } input
  if result.exitCode != 0 then
    throw (IO.userError
      s!"nix {String.intercalate " " arguments.toList} exited with code {result.exitCode}\n{result.stderr}")
  return result.stdout

/-- Read at most `maxBytes` UTF-8 bytes from a child process stream. -/
public def readBounded (handle : IO.FS.Handle) (maxBytes : Nat := 1048576)
    (label : String := "path-info response") : IO String := do
  let mut data := ByteArray.empty
  repeat
    let chunk ← handle.read 65536
    if chunk.isEmpty then break
    if data.size + chunk.size > maxBytes then
      throw (IO.userError s!"excessive {label}")
    data := data ++ chunk
  let some text := String.fromUTF8? data | throw (IO.userError s!"invalid {label}")
  return text

/-- Read at most `maxBytes` UTF-8 bytes from a stderr stream, continuing to drain
and discard any excess bytes so the child process never blocks on a full pipe. -/
private def readStderrBounded (handle : IO.FS.Handle) (maxBytes : Nat := 1048576) :
    IO (String × Bool) := do
  let mut data := ByteArray.empty
  let mut truncated := false
  repeat
    let chunk ← handle.read 65536
    if chunk.isEmpty then break
    if !truncated then
      if data.size + chunk.size > maxBytes then
        let keep := maxBytes - data.size
        data := data ++ chunk.extract 0 keep
        truncated := true
      else
        data := data ++ chunk
  let text := String.fromUTF8? data |>.getD "<invalid UTF-8 stderr>"
  return (text, truncated)

private def drainStream (handle : IO.FS.Handle) : IO (String × Bool) := do
  repeat
    let chunk ← handle.read 65536
    if chunk.isEmpty then break
  return ("", false)

private def cleanupChild {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (reader : Task (Except IO.Error String))
    (errReader : Task (Except IO.Error (String × Bool))) : IO Unit := do
  try child.kill catch _ => pure ()
  try discard child.wait catch _ => pure ()
  discard (IO.wait reader)
  discard (IO.wait errReader)

private def pollChild {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (reader : Task (Except IO.Error String))
    (errReader : Task (Except IO.Error (String × Bool)))
    (deadline : Option Nat) : IO String := do
  repeat
    let done := (← IO.getTaskState reader) == .finished
    let expired : Bool ← match deadline with
      | some limit => (fun now => decide (now ≥ limit)) <$> IO.monoMsNow
      | none => pure false
    if expired then
      cleanupChild child reader errReader
      throw (IO.userError "Nix query exceeded its budget")
    if done then
      match reader.get with
      | .error err =>
        cleanupChild child reader errReader
        throw err
      | .ok stdout =>
        if let some exit ← child.tryWait then
          let errRes ← IO.wait errReader
          if exit != 0 then
            let errText := match errRes with
              | .ok (msg, false) => msg
              | .ok (msg, true) => s!"{msg}\n[stderr truncated]"
              | .error err => s!"[stderr read failed: {err}]"
            if errText.isEmpty then
              throw (IO.userError s!"Nix command failed (exit {exit})")
            else
              throw (IO.userError s!"nix command failed (exit {exit})\n{errText}")
          return stdout
    IO.sleep 5

/-- Spawn a command, stream optional stdin, capture stdout (and optionally
stderr) up to `maxBytes`, and poll until both stdout and process exit complete
or `deadline` (monotonic ms) expires. Excess stderr is drained and flagged. -/
public def runWithDeadline (cmd : System.FilePath) (args : Array String)
    (deadline : Option Nat := none) (maxBytes : Nat := 1048576)
    (label : String := "path-info response") (input : Option String := none)
    (captureStderr : Bool := false) : IO String := do
  let child ← IO.Process.spawn {
    cmd := cmd.toString
    args := args
    stdin := .piped
    stdout := .piped
    stderr := .piped }
  let reader ← IO.asTask (readBounded child.stdout maxBytes label) (prio := .dedicated)
  let errReader ← IO.asTask
    (if captureStderr then readStderrBounded child.stderr maxBytes else drainStream child.stderr)
    (prio := .dedicated)
  let child ← try
    let (stdin, child') ← child.takeStdin
    if let some data := input then
      stdin.putStr data
      stdin.flush
    pure child'
  catch err =>
    cleanupChild child reader errReader
    throw err
  pollChild child reader errReader deadline

private def readPaths (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (paths : Array String) : IO Table := do
  let json ← invoke nix client (#["path-info", "--recursive", "--json", "--json-format", "2", "--"] ++ paths)
  return ← IO.ofExcept (readMetadata scope.storeDir json)

private def readCapture (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (paths : Array String) : IO Table := do
  unless !scope.destination.isEmpty && !scope.observation.isEmpty &&
      !paths.isEmpty && scope.storeDir.isAbsolute &&
      scope.storeDir.toString.toList.all (fun c => !c.isWhitespace && c != '\x00') do
    throw (IO.userError "expected a named destination and observation in an absolute store directory")
  unless paths.all (validPath scope.storeDir) do
    throw (IO.userError "expected absolute roots in the named Nix store directory")
  readPaths nix client scope paths

private def verifyTrust (nix : System.FilePath) (client : Nix.Client) (advertised : Table) : IO Unit := do
  let paths := String.intercalate "\n" (advertised.toList.map Prod.fst) ++ "\n"
  discard <| invoke nix client #["store", "verify", "--no-contents", "--stdin"] (some paths)

/-- Check the supplying store's advertised closure and trust against
independent evidence. This does not read its NAR contents and cannot
supply a receipt. The receiver must verify the actual contents locally. -/
public def checkAdvertisement (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (roots : Array Artifact) (expected : Table) : IO Unit := do
  let advertised ← readCapture nix client scope (roots.map Artifact.path)
  unless checkClosure advertised roots && sameObservation expected advertised do
    throw (IO.userError "advertised Nix closure differs from the expected exact closure")
  verifyTrust nix client advertised

/-- Observe a protected origin's recursive advertisement under the client's
Nix trust policy. This is a client metadata observation, with no assertion of
source contents, availability or particular signer. -/
public def advertiseAt (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (path : String) : IO (Artifact × Table) := do
  let table ← readCapture nix client scope #[path]
  let some root := resolve table path
    | throw (IO.userError "no advertisement for the requested address")
  unless checkClosure table #[root] do
    throw (IO.userError "incomplete advertised closure")
  verifyTrust nix client table
  unless sameObservation table (← readPaths nix client scope #[path]) do
    throw (IO.userError "Nix closure metadata changed during advertisement")
  return (root, table)

private def verifyCaptured (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (roots : Array Artifact) (before : Table) : IO Receipt := do
  if checked : checkClosure before roots = true then
    let verifyPaths := String.intercalate "\n" (before.toList.map Prod.fst) ++ "\n"
    let _ ← invoke nix client #["store", "verify", "--stdin"] (some verifyPaths)
    let after ← readPaths nix client scope (roots.map Artifact.path)
    unless sameObservation before after do
      throw (IO.userError "Nix closure metadata changed during publication observation")
    return ⟨scope, client.store, before, roots, checked⟩
  else
    throw (IO.userError "Nix publication observation has missing references or changed root identities")

/-- Collect a finite publication certificate at a configured Nix store.
Check that the expected roots match its registration metadata, ask Nix to
verify the NAR bytes and configured trust of each returned path, then compare
the closure metadata again. A caller can additionally require the metadata
of an exact previously observed closure. In that case retain its original
reference presentation in the receipt. The checks report these command
observations. The store can change and restore the same metadata between
reads. Correspondence to an atomic or retained destination observation
requires a guarantee from the deployment. -/
public def capture (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (roots : Array Artifact) (expectedClosure : Option Table := none) : IO Receipt := do
  let before ← readCapture nix client scope (roots.map Artifact.path)
  unless expectedClosure.all (sameObservation before) do
    throw (IO.userError "Nix publication metadata differs from the expected exact closure")
  verifyCaptured nix client scope roots (expectedClosure.getD before)

private def verifyCapturedWith (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (roots : Array Artifact) (before : Table) (verifyOptions : Array String) : IO Receipt := do
  if checked : checkClosure before roots = true then
    let verifyPaths := String.intercalate "\n" (before.toList.map Prod.fst) ++ "\n"
    let _ ← invoke nix client (#["store", "verify"] ++ verifyOptions ++ #["--stdin"]) (some verifyPaths)
    let after ← readPaths nix client scope (roots.map Artifact.path)
    unless sameObservation before after do
      throw (IO.userError "Nix closure metadata changed during publication observation")
    return ⟨scope, client.store, before, roots, checked⟩
  else
    throw (IO.userError "Nix publication observation has missing references or changed root identities")

/-- Like `capture`, passing explicit verification options (such as pinned
`--option require-sigs true --option trusted-public-keys ...`) to `nix store verify`. -/
public def captureWithVerifyOptions (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (roots : Array Artifact) (expectedClosure : Option Table := none)
    (verifyOptions : Array String := #[]) : IO Receipt := do
  let before ← readCapture nix client scope (roots.map Artifact.path)
  unless expectedClosure.all (sameObservation before) do
    throw (IO.userError "Nix publication metadata differs from the expected exact closure")
  verifyCapturedWith nix client scope roots (expectedClosure.getD before) verifyOptions

/-- Observe the exact artifact registered at an already accepted address.
The configured store supplies its NAR identity. The caller establishes the
relation between this live observation and the operation that selected the
address, and provides coherence of the store view. -/
public def captureAt (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (path : String) : IO (Artifact × Receipt) := do
  let before ← readCapture nix client scope #[path]
  let some root := resolve before path
    | throw (IO.userError "Nix publication observation has no registration for the selected address")
  return (root, ← verifyCaptured nix client scope #[root] before)

/-- Learn every selected identity in order from one metadata table. Paths
shared between names retain all positions. The deployment supplies store
coherence across the command, the metadata reads and verification. -/
public def capturePaths (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (paths : Array String) : IO Receipt := do
  let before ← readCapture nix client scope paths
  let roots ← paths.mapM fun path => do
    let some root := resolve before path
      | throw (IO.userError "missing selected Nix output registration")
    return root
  verifyCaptured nix client scope roots before

end Hydra.Store.PublicationEvidence
