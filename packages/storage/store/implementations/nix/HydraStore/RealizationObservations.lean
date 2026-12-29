module

public import HydraNix.Realization
public import HydraNix.Direct
public import HydraStoreApi.Realization
public import Std.Data.ExtTreeMap
public import Std.Data.ExtTreeSet
public import HydraFoundation.Distinct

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

private local instance {α β} [Ord α] [Ord β] : Ord (α × β) := lexOrd

private abbrev PathTable := Std.ExtTreeMap (String × String) String lexOrd.compare

/-- The checked union of reports supplied for one Nix client and directory. -/
public structure Observations where
  private mk ::
  /-- The common executable and store selector of these reports. -/
  client : Nix.Client
  /-- The namespace for their derivation and output paths. -/
  storeDir : System.FilePath
  private paths : Std.ExtTreeMap (String × String) String lexOrd.compare
  private derivations : Std.ExtTreeSet String compare

/-- The partial interpretation supplied by this one bundle. -/
public def Bundle.interpretation (bundle : Bundle) : Hydra.Realization.Interpretation String String String :=
  fun derivation => if derivation == bundle.derivationPath then some bundle.output? else none

/-- A prepared first-path lookup for repeated queries of this exact bundle. -/
public def Bundle.paths (bundle : Bundle) (queries : Nat) :
    { idx : Array.KeyLookup String (String × String) //
      (fun name => (idx.get name).map Prod.snd) = bundle.output? } :=
  ⟨bundle.outputs.lookupByKey Prod.fst queries, by funext; simp only [Array.lookupByKey_eq, Bundle.output?]⟩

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

/-- One generated step. Keep the exact producer projection and nested report
for replay. The terminal observation can include unrequested siblings. -/
public structure GeneratedResult where
  private mk ::
  /-- The selected producer output. -/
  producer : Bundle
  /-- The child document and nested build report. -/
  report : GeneratedReport
  /-- Joint observations through the generated derivation. -/
  chain : ChainObservation
  /-- The first requested terminal output's observed path. -/
  path : String
  /-- Names from the submitted command, independent of any extra reported siblings. -/
  requested : List String

open Hydra.Evaluator

/-- Validate each additional literal name against the same child document
before constructing a comma-separated Nix output selection. -/
public def checkAdditionalOutputs (dir : System.FilePath) (child first : String)
    (additional : List String) (document : Document) : Except String Unit := do
  unless (first :: additional).allDistinct do
    throw "duplicate generated output selection"
  let prepared := Thunk.mk fun _ => DerivationEvidence.prepare document child additional.length
  for name in additional do
    let selected ← DerivationEvidence.request dir ⟨child, #[(name, none)]⟩ name
    discard <| DerivationEvidence.observe selected document prepared.get

/-- Realize a producer, query its selected output as a derivation on the
target and build the named child outputs in one nested invocation.
The first path is returned directly. The terminal bundle supplies every
requested path, including those for any additional names.
The client and store must support dynamic derivations. A cross-store
producer is staged first. The generated derivation lives at the target. -/
public def realizeGenerated (nix : System.FilePath) (origin target : Nix.Client)
    (dir : System.FilePath) (job : Iets.Job) (name terminal : String) (additional : List String := []) :
    IO GeneratedResult := do
  let producer ← Hydra.Agent.realizeFrom nix origin target dir job name
  let some child := producer.output? name
    | throw (IO.userError "missing selected producer output")
  let selected ← IO.ofExcept (DerivationEvidence.request dir ⟨child, #[(terminal, none)]⟩ terminal)
  let observed ← Hydra.Agent.observeDerivation nix target selected
  IO.ofExcept (checkAdditionalOutputs dir child terminal additional observed.document)
  let outputs := String.intercalate "," (terminal :: additional)
  let reply ← IO.Process.output {
    cmd := nix.toString
    args := #["--store", target.store, "--extra-experimental-features", "nix-command",
      "build", "--no-link", "--json", "--", s!"{job.drvPath}^{name}^{outputs}"] }
  unless reply.exitCode == 0 do
    throw (IO.userError s!"Nix generated build exited with code {reply.exitCode}\n{reply.stderr}")
  let report := GeneratedReport.mk name observed.document reply.stdout
  let chain ← IO.ofExcept (observeGeneratedChain producer [report])
  let some path := chain.terminal.output? terminal
    | throw (IO.userError s!"missing generated output {terminal}")
  let paths := chain.terminal.paths additional.length
  unless ∀ name ∈ additional, ((paths.val.get name).map Prod.snd).isSome do
    throw (IO.userError "missing additional generated output")
  return ⟨producer, report, chain, path, terminal :: additional⟩

end Hydra.Store.Realization
