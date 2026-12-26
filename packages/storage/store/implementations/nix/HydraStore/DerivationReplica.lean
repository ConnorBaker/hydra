module

public import HydraNixApi.DerivationEvidence
public import HydraStore.PublicationEvidence

/-! Stage a reported derivation through provisioned Nix stores. The caller
retains a checked origin observation before an outage and supplies the
available routes independently of the evaluation report. -/

namespace Hydra.Store.DerivationReplica

open Hydra.Evaluator
open PublicationEvidence

/-- One provisioned Nix store and the caller's scope for observing it. -/
public structure Endpoint where
  client : Nix.Client
  scope : Scope

/-- Origin evidence for the exact derivation (and any additional root
artifacts) cited by an accepted output selection. Attribution of the
provisioned origin belongs to the caller. -/
public structure Origin {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : DerivationEvidence.Request storeDir job name) where
  private mk ::
  /-- The registered root artifacts of the captured closure (nonempty; first is `job.drvPath`). -/
  roots : Array Artifact
  /-- The scope of the historical origin observation. -/
  scope : Scope
  /-- The Nix selector through which the origin was observed. -/
  selector : String
  /-- The exact registered contents and references of the origin closure. -/
  table : Table
  /-- The captured roots are nonempty. -/
  rootsNonempty : 0 < roots.size
  /-- The primary root has the derivation path named in the evaluation report. -/
  reported : (roots[0]'rootsNonempty).path = job.drvPath
  /-- The captured metadata resolves all roots and all their references. -/
  checked : checkClosure table roots = true

/-- The primary registered derivation at the root of the captured closure. -/
public def Origin.root {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    {selected : DerivationEvidence.Request storeDir job name}
    (origin : Origin selected) : Artifact :=
  origin.roots[0]'origin.rootsNonempty

/-- Interpret a historical table with optional additional root paths only after
the witness authority has authenticated the original observation binding. -/
public def Origin.restoreRoots {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    {selected : DerivationEvidence.Request storeDir job name}
    (scope : Scope) (selector : String) (table : Table)
    (extraPaths : Array String := #[]) : Except String (Origin selected) := do
  match resolved : resolve table job.drvPath with
  | none => throw "the origin table does not contain the reported derivation"
  | some root =>
    let deduped := extraPaths.foldl (init := #[]) fun acc path =>
      if path == job.drvPath || acc.contains path then acc else acc.push path
    let extras ← deduped.mapM fun path =>
      match resolve table path with
      | some extra => .ok extra
      | none => .error s!"the origin table does not contain the extra root {path}"
    let roots := #[root] ++ extras
    have hne : 0 < roots.size := by
      simp only [roots, Array.size_append, Array.size_singleton]
      exact Nat.add_pos_left Nat.one_pos _
    if checked : checkClosure table roots = true then
      have hrep : (roots[0]'hne).path = job.drvPath := by
        dsimp only [roots]
        rw [Array.getElem_append_left (by simp)]
        simpa using resolve_path resolved
      return ⟨roots, scope, selector, table, hne, hrep, checked⟩
    else
      throw "the recorded derivation references do not form a closed origin table"

/-- Interpret a historical table only after the witness authority has
authenticated the original observation binding. -/
public def Origin.restore {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    {selected : DerivationEvidence.Request storeDir job name}
    (scope : Scope) (selector : String) (table : Table) : Except String (Origin selected) :=
  Origin.restoreRoots scope selector table #[]

private def observeSource (nix : System.FilePath) (endpoint : Endpoint)
    {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : DerivationEvidence.Request storeDir job name) : IO (Origin selected × PublicationEvidence.Receipt) := do
  unless endpoint.scope.storeDir == storeDir do
    throw (IO.userError "the origin and reported derivation use different store namespaces")
  let (root, observation) ← captureAt nix endpoint.client endpoint.scope job.drvPath
  if checked : root.path = job.drvPath ∧ observation.roots = #[root] then
    have hne : 0 < (#[root] : Array Artifact).size := by simp
    return (⟨#[root], observation.scope, observation.selector, observation.table, hne,
      by simpa using checked.1, checked.2 ▸ observation.checked⟩, observation)
  else
    throw (IO.userError "the verified origin did not confirm the reported derivation")

/-- Capture the registered derivation and its verified closure while the
provisioned evaluation origin is accessible. The returned value can be
retained independently of that Nix endpoint. -/
public def observe (nix : System.FilePath) (endpoint : Endpoint)
    {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : DerivationEvidence.Request storeDir job name) : IO (Origin selected) := do
  return (← observeSource nix endpoint selected).1

/-- The successful source and worker agreed with the entire origin closure.
The destination observation was verified after Nix completed the copy. -/
public structure Receipt {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    {selected : DerivationEvidence.Request storeDir job name} (origin : Origin selected) where
  private mk ::
  source : PublicationEvidence.Receipt
  destination : PublicationEvidence.Receipt
  sourceAgrees : sameMetadata origin.table source.table = true
  destinationAgrees : sameMetadata origin.table destination.table = true
  destinationRoots : destination.roots = origin.roots

private def receive {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    {selected : DerivationEvidence.Request storeDir job name} (origin : Origin selected)
    (nix : System.FilePath) (source destination : Endpoint)
    (supplying : PublicationEvidence.Receipt) : IO (Receipt origin) := do
  let roots := origin.roots
  let expected := origin.table
  unless source.client.store == destination.client.store do
    for root in roots do
      if root.path.endsWith ".drv" then
        source.client.copyDerivationTo nix destination.client root.path
      else
        source.client.copyTo nix destination.client root.path
  let receiving ← capture nix destination.client destination.scope roots (some expected)
  if checked : sameMetadata expected supplying.table = true ∧
      sameMetadata expected receiving.table = true ∧ receiving.roots = roots then
    return ⟨supplying, receiving, checked.1, checked.2.1, checked.2.2⟩
  else
    throw (IO.userError "the verified transfer did not preserve the observed derivation closure")

private def copy {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    {selected : DerivationEvidence.Request storeDir job name} (origin : Origin selected)
    (nix : System.FilePath) (source destination : Endpoint) : IO (Receipt origin) := do
  unless source.scope.storeDir == storeDir do
    throw (IO.userError "the source and reported derivation use different store namespaces")
  let roots := origin.roots
  let expected := origin.table
  let supplying ← capture nix source.client source.scope roots (some expected)
  receive origin nix source destination supplying

/-- Stage directly from the provisioned origin. Use the fresh verified source
receipt for this one transfer, then independently verify the receiving store
against that exact closure. There is no lease on the source. Use `stage` for
historical evidence or alternative replicas. -/
public def observeAndStage (nix : System.FilePath) (source destination : Endpoint)
    {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : DerivationEvidence.Request storeDir job name) :
    IO ((origin : Origin selected) × Receipt origin) := do
  let (origin, supplying) ← observeSource nix source selected
  unless destination.scope.storeDir == storeDir do
    throw (IO.userError "the worker and reported derivation use different store namespaces")
  try
    return ⟨origin, ← receive origin nix source destination supplying⟩
  catch error =>
    throw (IO.userError s!"failed to stage the reported derivation: {error}")

/-- Only the receiver supplies a contents receipt. The operator binds the
advertising endpoint to the publisher for this selection. The source
index alone cannot establish that a particular call occurred. -/
public structure AdvertisedReceipt {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : DerivationEvidence.Request storeDir job name) (source target : Endpoint) where
  private mk ::
  /-- The advertised artifact at the selected derivation path. -/
  root : Artifact
  /-- The NAR metadata and references advertised for the derivation closure. -/
  advertised : Table
  /-- The receiver’s contents and trust verification for the staged closure. -/
  destination : PublicationEvidence.Receipt
  /-- The advertised root has the derivation path in the evaluator report. -/
  reported : root.path = job.drvPath
  /-- The advertised table resolves the root and every listed reference. -/
  checked : checkClosure advertised #[root] = true
  /-- Both observations contain exactly the same paths, NAR metadata and references. -/
  agrees : sameMetadata advertised destination.table = true
  /-- The receiving observation uses the configured target store selector. -/
  received : destination.selector = target.client.store
  /-- The receiver checked the advertised derivation as its sole root. -/
  roots : destination.roots = #[root]

/-- Stage from a provisioned binary cache without reading every source NAR
before Nix decides which paths to copy. Check the advertised closure and
its Nix trust, then independently verify the entire receiving closure.
A failed copy or check may leave paths in the receiving store. -/
public def stageAdvertised (nix : System.FilePath) (source target : Endpoint)
    {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : DerivationEvidence.Request storeDir job name) :
    IO (AdvertisedReceipt selected source target) := do
  unless source.scope.storeDir == storeDir && target.scope.storeDir == storeDir do
    throw (IO.userError "cache and worker must share the reported store namespace")
  let (root, table) ← advertiseAt nix source.client source.scope job.drvPath
  if advertised : root.path = job.drvPath ∧ checkClosure table #[root] = true then
    source.client.copyDerivationTo nix target.client job.drvPath
    let result ← capture nix target.client target.scope #[root] (some table)
    if verified : sameMetadata table result.table = true ∧
        result.selector = target.client.store ∧ result.roots = #[root] then
      return ⟨root, table, result, advertised.1, advertised.2, verified.1, verified.2.1, verified.2.2⟩
    throw (IO.userError "worker observation differs from advertised closure")
  throw (IO.userError "advertisement did not confirm the reported derivation")

/-- Opt-in helper for container images (such as `hydra-managed-warm-worker-postgres-pod-image`)
whose preloaded `/nix/store` runtime closure is registered without signatures in the local
Nix database. Verifies the remote advertised closure and its trust on `source` first, then
imports signatures from `source` into `target` ONLY for closure members that are already
registered in `target` with identical NAR hash, size, and reference metadata (`sameMetadata`).
Subsequent `stageAdvertised` still verifies every path's NAR bytes on disk and trust locally. -/
public def importPreloadedSignatures (nix : System.FilePath) (source target : Endpoint)
    {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (_selected : DerivationEvidence.Request storeDir job name) : IO Unit := do
  unless source.scope.storeDir == storeDir && target.scope.storeDir == storeDir do
    throw (IO.userError "cache and worker must share the reported store namespace")
  let (_, advertised) ← advertiseAt nix source.client source.scope job.drvPath
  let paths := advertised.toArray.map Prod.fst
  if paths.isEmpty then return
  let stdinAll := String.intercalate "\n" paths.toList ++ "\n"
  let probe ← IO.Process.output {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command", "--store", target.client.store,
      "path-info", "--json", "--json-format", "2", "--stdin"]
  } (some stdinAll)
  if probe.exitCode != 0 then
    throw (IO.userError
      s!"nix path-info on {target.client.store} exited with code {probe.exitCode}\n{probe.stderr}")
  let localTable ← IO.ofExcept (readPathInfoRows storeDir paths probe.stdout true)
  let mut preloaded : Array String := #[]
  for (path, expected) in advertised.toList do
    if let some actual := localTable[path]? then
      unless actual.normalized == expected.normalized do
        throw (IO.userError s!"preloaded local path {path} metadata differs from advertised binary cache")
      preloaded := preloaded.push path
  unless preloaded.isEmpty do
    let stdinPaths := String.intercalate "\n" preloaded.toList ++ "\n"
    let copied ← IO.Process.output {
      cmd := nix.toString
      args := #["--extra-experimental-features", "nix-command", "--store", target.client.store,
        "store", "copy-sigs", "--substituter", source.client.store, "--stdin"]
    } (some stdinPaths)
    if copied.exitCode != 0 then
      throw (IO.userError
        s!"nix store copy-sigs from {source.client.store} exited with code {copied.exitCode}\n{copied.stderr}")

/-- One unsuccessful provisioned source observation or transfer. -/
public structure Failure where
  source : String
  error : IO.Error

/-- Try the candidates in caller order. A successful result carries a
verified receiving observation and any earlier failures. A failed copy may
leave registered paths, so every retry verifies both endpoint observations.
The same origin witness applies to every candidate. -/
public def stage {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    {selected : DerivationEvidence.Request storeDir job name} (origin : Origin selected)
    (nix : System.FilePath) (sources : Array Endpoint) (destination : Endpoint) :
    IO (Except (Array Failure) (Receipt origin × Array Failure)) := ExceptT.run do
  unless destination.scope.storeDir == storeDir do
    ExceptT.lift (throw (IO.userError "the worker and reported derivation use different store namespaces"))
  let mut failures := #[]
  for source in sources do
    match ← (copy origin nix source destination).toBaseIO with
    | .ok receipt => return (receipt, failures)
    | .error error => failures := failures.push ⟨source.scope.destination, error⟩
  throw failures

end Hydra.Store.DerivationReplica
