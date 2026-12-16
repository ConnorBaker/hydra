module

public import HydraNix.Realization

/-!
Combine checked Nix build reports in one named store. The finite table
denotes their union as a partial function from derivation and output name
to reported path. A new report can add observations, and agreement on an
existing name leaves its binding intact. Conflicts are refused.

These are path observations. Admissibility of a build, artifact identity,
availability, and retention depend on evidence from the store boundary.
-/

namespace Hydra.Store.Realization

open Hydra.Evaluator.DerivationJson
open Hydra.Realization (Interpretation)

private abbrev PathTable := Std.HashMap (String × String) String

/-- The checked union of reports supplied for one Nix client and directory. -/
public structure Observations where
  private mk ::
  /-- The common executable and store selector of these reports. -/
  client : Nix.Client
  /-- The namespace for their derivation and output paths. -/
  storeDir : System.FilePath
  private paths : Std.HashMap (String × String) String
  private derivations : Std.HashSet String

/-- No bundle has been observed in this store yet. -/
public def Observations.empty (client : Nix.Client) (storeDir : System.FilePath) : Observations :=
  ⟨client, storeDir, {}, {}⟩

/-- The partial path interpretation supplied by the accepted reports. -/
public def Observations.interpretation (state : Observations) :
    Interpretation String String String :=
  fun derivation => some fun name => state.paths[(derivation, name)]?

/-- Interpret a path as a derivation when one accepted report documents a
build of exactly that derivation. -/
public def Observations.asDerivation (state : Observations) (path : String) : Option String :=
  if path ∈ state.derivations then some path else none

private def addPath (derivation : String) (paths : PathTable)
    (named : String × String) : Except String PathTable :=
  let key := (derivation, named.1)
  match paths[key]? with
  | none => .ok (paths.insert key named.2)
  | some path =>
    if path = named.2 then .ok paths
    else .error s!"conflicting paths reported for {derivation}^{named.1}"

/-- Extend these observations with all the named outputs observed together
in a bundle. The paths must have one common store scope. Each existing
derivation and output binding must agree with the new path. -/
public def Observations.accept (state : Observations) (bundle : Bundle) :
    Except String Observations := do
  unless bundle.client.executable == state.client.executable && bundle.client.store == state.client.store &&
      bundle.storeDir == state.storeDir do
    throw "build report belongs to another Nix store scope"
  let paths ← bundle.outputs.toList.foldlM (addPath bundle.derivationPath) state.paths
  return { state with paths, derivations := state.derivations.insert bundle.derivationPath }

/-- A generated build report and the derivation document supplied at that step. -/
public structure GeneratedReport where
  /-- The producer output that must designate the next derivation. -/
  outputName : String
  /-- A document containing the generated derivation in the same namespace. -/
  document : Document
  /-- The successful Nix build report to interpret at this step. -/
  report : String

/-- A checked generated chain and its resulting terminal bundle. -/
public structure ChainObservation where
  private mk ::
  /-- The shared interpretation of all accepted paths along the chain. -/
  observed : Observations
  /-- The last observed build, or the root if the chain is empty. -/
  terminal : Bundle

private def observeChain (state : Observations) (current : Bundle) :
    List GeneratedReport → Except String ChainObservation
  | [] => .ok ⟨state, current⟩
  | report :: remaining => do
    let child ← observeGeneratedBuild current report.outputName report.document report.report
    let next ← state.accept child
    observeChain next child remaining

/-- Check a sequence of generated build reports against the already checked
root bundle. Each step must identify its producer's document-backed output.
Every accepted binding remains fixed throughout the sequence. -/
public def observeGeneratedChain (root : Bundle) (reports : List GeneratedReport) :
    Except String ChainObservation := do
  let initial ← (Observations.empty root.client root.storeDir).accept root
  observeChain initial root reports

end Hydra.Store.Realization
