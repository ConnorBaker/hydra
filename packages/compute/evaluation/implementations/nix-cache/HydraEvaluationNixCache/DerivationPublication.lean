module

public import HydraEvaluation.IetsJournal.Reader
public import HydraNixApi.DerivationEvidence
import HydraFoundation.Config
import HydraStore.PublicationEvidence
import Std.Data.HashSet

/-!
# Export selected managed evaluator derivations

The operator owns a local file cache, its signing key and the mapping of
a profile to this evaluation store. A signed copy is an opportunity to
stage work. It is neither a launch permit nor a durable availability claim.
The receiving worker independently checks its provisioned cache and store.
-/

namespace Hydra.Evaluator.DerivationPublication

open Lean Journal Hydra.Store.PublicationEvidence

/-- An operator-selected positive report and output. -/
public structure Selection where
  /-- Literal attribute components. -/
  name : List String
  /-- One declared output. -/
  output : String
  deriving FromJson, ToJson

/-- The evaluator's private cache policy. No report chooses a route or key. -/
public structure Config where
  /-- Absolute path to stock Nix. -/
  nix : System.FilePath
  /-- The store populated by this evaluator. -/
  originStore : String
  /-- Shared logical store namespace. -/
  storeDir : System.FilePath
  /-- Local directory served as the worker's binary cache. -/
  cacheDirectory : System.FilePath
  /-- Private signing key outside the served directory. -/
  secretKey : System.FilePath
  /-- Signature name required on each exported cache entry. -/
  signer : String
  /-- Managed evaluator profile permitted to populate this cache. -/
  profile : String
  /-- Work allowed to leave the evaluation store. -/
  selections : Array Selection
  /-- Shared command budget per publication attempt, in milliseconds. -/
  timeoutMs : Nat := 30000
  deriving FromJson, ToJson

private def safePath (path : System.FilePath) : Bool :=
  path.isAbsolute && path.toString.toList.all fun c =>
    c.isAlphanum || "/._-+".contains c

/-- Validate the provisioned route without requiring a live cache at startup. -/
public def Config.validate (config : Config) : IO Unit := do
  unless config.nix.isAbsolute && config.storeDir.isAbsolute &&
      safePath config.cacheDirectory && safePath config.secretKey && config.cacheDirectory.toString != "/" &&
      !config.originStore.trimAscii.isEmpty && !config.profile.isEmpty &&
      !config.signer.isEmpty && !config.signer.contains ':' && config.timeoutMs > 0 &&
      !config.selections.isEmpty && config.selections.all (fun s => !s.output.isEmpty) do
    throw (IO.userError "invalid managed derivation publication configuration")

/-- Poll a local stock Nix client under the report's common deadline. A
timeout can leave partial cache effects. Join the child before returning. -/
private def run (config : Config) (deadline : Nat) (args : Array String)
    (acceptanceTime : IO Nat := IO.monoMsNow) : IO String := do
  let timeout := IO.userError "derivation publication deadline expired"
  if (← IO.monoMsNow) ≥ deadline then throw timeout
  let child ← IO.Process.spawn {
    cmd := config.nix.toString
    args := #["--extra-experimental-features", "nix-command"] ++ args
    stdin := .null
    stdout := .piped }
  try
    let output ← IO.asTask child.stdout.readToEnd (prio := .dedicated)
    repeat
      if let some code ← child.tryWait then
        while !(← IO.hasFinished output) do
          if (← IO.monoMsNow) ≥ deadline then throw timeout
          IO.sleep 10
        let text ← IO.ofExcept (← IO.wait output)
        unless code == 0 do throw (IO.userError s!"Nix publication command exited with code {code}")
        -- Both polls can succeed immediately after a long scheduling delay.
        if (← acceptanceTime) ≥ deadline then throw timeout
        return text
      if (← IO.monoMsNow) ≥ deadline then throw timeout
      IO.sleep 10
    throw timeout
  finally
    unless (← child.tryWait).isSome do
      child.kill
      discard child.wait

private def metadata (config : Config) (deadline : Nat) (selector drv : String)
    (cache : Bool) : IO Table := do
  let raw ← run config deadline #["--store", selector, "path-info", "--json", "--json-format", "2",
    "--recursive", "--sigs", "--", drv]
  let table ← IO.ofExcept (readMetadata config.storeDir raw)
  let some root := resolve table drv | throw (IO.userError "missing publication root")
  unless checkClosure table #[root] do throw (IO.userError "incomplete derivation closure")
  if cache then
    let entries ← IO.ofExcept do
      let json ← Json.parse raw
      Hydra.Config.decodeObj json fun obj =>
        Hydra.Config.fieldWith obj "info" (Hydra.Config.Validate.ofExcept ∘ Json.getObj?)
    for (_, entry) in entries.toArray do
      let signatures ← IO.ofExcept (Hydra.Config.decodeObj entry (Hydra.Config.field (α := Array String) · "signatures"))
      unless signatures.any (·.startsWith (config.signer ++ ":")) do
        throw (IO.userError "cache entry lacks the provisioned signature name")
  return table

private def verify (config : Config) (deadline : Nat) (selector drv : String) : IO Unit := do
  discard <| run config deadline #["--store", selector, "store", "verify", "--recursive", "--", drv]

/-- Only a matching positive record can produce a fresh cache observation. -/
public inductive Result where
  /-- A diagnostic or a report outside the chosen attributes. -/
  | skipped
  /-- The selected closure matched the cache during this check. -/
  | verified
  deriving DecidableEq, BEq

/-- Export at most one derivation closure per positive report. Validate
the selected outputs against the evaluator's own derivation before signing.
Nix verifies contents and its configured trust policy. In a protected cache
we additionally require the provisioned signature name, even for paths
accepted by content address. This does not authenticate hostile cache metadata. -/
public def publish (config : Config) (report : Iets.Report) : IO Result := do
  let .ok job := report.result | return .skipped
  let selections := config.selections.filter (·.name == report.name)
  if selections.isEmpty then return .skipped
  config.validate
  let deadline := (← IO.monoMsNow) + config.timeoutMs
  let requests ← selections.mapM fun s => do
    let selected ← IO.ofExcept (DerivationEvidence.request config.storeDir job s.output)
    return (⟨s.output, selected⟩ : Σ name, DerivationEvidence.Request config.storeDir job name)
  let raw ← run config deadline #["--store", config.originStore, "derivation", "show", "--", job.drvPath]
  let document ← IO.ofExcept ((DerivationJson.parse raw).mapError reprStr)
  for ⟨_, selected⟩ in requests do
    discard <| IO.ofExcept (DerivationEvidence.observe selected document)
  let directory ← IO.FS.realPath config.cacheDirectory
  let key ← IO.FS.realPath config.secretKey
  unless safePath directory && safePath key && directory.toString != "/" &&
      !key.toString.startsWith (directory.toString ++ "/") do
    throw (IO.userError "expected a private key outside the provisioned cache")
  let cache := "file://" ++ directory.toString
  let origin ← metadata config deadline config.originStore job.drvPath false
  verify config deadline config.originStore job.drvPath
  discard <| run config deadline #["copy", "--derivation", "--from", config.originStore, "--to",
    cache ++ "?secret-key=" ++ key.toString, "--", job.drvPath]
  verify config deadline cache job.drvPath
  let destination ← metadata config deadline cache job.drvPath true
  unless sameMetadata origin destination do
    throw (IO.userError "cache closure differs from the evaluator's derivation closure")
  return .verified

/-- A managed owner can require verification before offering a report to the
journal. The operator permits speculative copies, including before a rejected
append. The cache must survive the writer and retain the verified closure.
An export error propagates as an append failure, leaving capture unsealed. -/
public def beforeAppend (config : Config) (cap : Option Nat)
    (store : Store ByteArray ByteArray ByteArray) : Store ByteArray ByteArray ByteArray :=
  { store with
    appendBatch? := some fun attempt start reports => do
      let mut validReports : Array Iets.Report := #[]
      let mut bad? : Option (Nat × IO.Error) := none
      let mut idx := 0
      for bytes in reports do
        if cap.any (bytes.size > ·) then
          bad? := some (idx, IO.userError "evaluation record exceeds the configured admission budget")
          break
        match IetsJournal.decodeReport bytes with
        | .error err =>
          bad? := some (idx, IO.userError err)
          break
        | .ok (report, _) =>
          validReports := validReports.push report
        idx := idx + 1
      let mut published : Std.HashSet (String × List (String × Option String) × List String) := {}
      for report in validReports do
        if let .ok job := report.result then
          let selected := config.selections.filter (·.name == report.name)
          if !selected.isEmpty then
            let key := (job.drvPath, job.outputs.toList, selected.toList.map (·.output))
            if !published.contains key then
              let .verified ← publish config report
                | throw (IO.userError "required derivation publication skipped")
              published := published.insert key
      match bad? with
      | some (badIdx, err) =>
        if badIdx > 0 then
          let res ← store.appendBatch attempt start (reports.extract 0 badIdx)
          match res with
          | .appended | .replayed => pure ()
          | other => return other
        throw err
      | none =>
        store.appendBatch attempt start reports
    append := fun attempt ordinal bytes => do
      if cap.any (bytes.size > ·) then
        throw (IO.userError "evaluation record exceeds the configured admission budget")
      let (report, _) ← IO.ofExcept (IetsJournal.decodeReport bytes)
      if report.result.isOk && config.selections.any (·.name == report.name) then
        let .verified ← publish config report | throw (IO.userError "required derivation publication skipped")
      store.append attempt ordinal bytes }

/-- A confirmed append permits a publication attempt. A missing append
reply can skip this opportunity. Publication errors leave the report, its
ordinal and the continuation of discovery intact. Exact append replay may
retry publication. The journal itself supplies no availability evidence. -/
public def onAppend (config : Config) (profile : String)
    (store : Store ByteArray ByteArray ByteArray) : Store ByteArray ByteArray ByteArray :=
  if profile != config.profile then store else
  { store with
    appendBatch? := some fun attempt start reports => do
      let result ← store.appendBatch attempt start reports
      match result with
      | .appended | .replayed =>
        let mut seen : Std.HashSet (String × List (String × Option String) × List String) := {}
        let mut idx := 0
        for bytes in reports do
          let ordinal := start + idx
          let citation := s!"{attempt.invocation}/{attempt.number} report {ordinal}"
          try
            let (report, _) ← IO.ofExcept (IetsJournal.decodeReport bytes)
            let key? := match report.result with
              | .ok job =>
                let selected : Array Selection := config.selections.filter (fun s => s.name == report.name)
                if selected.isEmpty then none
                else some (job.drvPath, job.outputs.toList, selected.toList.map (fun s => s.output))
              | .error _ => none
            if let some key := key? then
              if !seen.contains key then
                seen := seen.insert key
                if (← publish config report) == Result.verified then
                  discard (IO.eprintln s!"verified derivation publication for {citation}").toBaseIO
          catch error =>
            discard (IO.eprintln s!"unconfirmed derivation publication for {citation}: {error}").toBaseIO
          idx := idx + 1
      | _ => pure ()
      return result
    append := fun attempt ordinal bytes => do
      let result ← store.append attempt ordinal bytes
      match result with
      | .appended | .replayed =>
        let citation := s!"{attempt.invocation}/{attempt.number} report {ordinal}"
        try
          let (report, _) ← IO.ofExcept (IetsJournal.decodeReport bytes)
          if (← publish config report) == .verified then
            discard (IO.eprintln s!"verified derivation publication for {citation}").toBaseIO
        catch error =>
          discard (IO.eprintln s!"unconfirmed derivation publication for {citation}: {error}").toBaseIO
      | _ => pure ()
      return result }

end Hydra.Evaluator.DerivationPublication
