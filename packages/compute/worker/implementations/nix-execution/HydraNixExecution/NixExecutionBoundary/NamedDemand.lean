module

public import HydraNixExecution.NixExecutionBoundary.Core
public import HydraStore.PublicationSelection
public import HydraNixExecution.NixExecutionBoundary.NamedDemand.Reference
import HydraFoundation.Distinct

/-! One prepared local derivation, an explicit finite set of requested names,
and a joint terminal command. The descriptor version fixes both stores to
local and the namespace to /nix/store. The original scalar decoder rejects it. -/

namespace Hydra.Agent.NixExecutionBoundary.NamedDemand

open Lean Hydra.Store Hydra.Evaluator Hydra.Completion Hydra.Agent.ExecutionBoundary

/-- Exactly the selected names, independently of the report and declared siblings. -/
public def Work.request (work : Work) : Capabilities.Request String String :=
  ⟨work.derivation, [], work.names.toFinset⟩

public def Work.installable (work : Work) : String :=
  work.derivation ++ "^" ++ String.intercalate "," work.names

/-- Validate all names in the same queried document before starting the child. -/
public def Work.mode (work : Work) (doc : DerivationJson.Document) : Except String BuildMode := do
  let mut mode := BuildMode.standard
  let job := work.job
  let outputs := job.outputs.lookupGroup Prod.fst job.outputs.size
  for name in work.names do
    let request ← DerivationEvidence.request "/nix/store" job name outputs.named
    let observed ← DerivationEvidence.observe request doc
    if BuildMode.ofDeclaration observed.declaration = .floating then mode := .floating
  return mode

/-- With distinct terminal names and one matching declaration each, equal
sizes witness a permutation; no sorting or repeated multiset erasure. -/
public def matchesOutputs (outputs : Array (String × Option String)) (actual : Array (String × String)) : Bool :=
  let reported := outputs.lookupGroup Prod.fst actual.size
  actual.size == outputs.size && actual.allDistinctBy Prod.fst &&
    actual.all (fun (name, path) => Outputs.agrees outputs name path reported.named)

/-- Require one complete terminal report. No extra selected output may enter
through a sibling declaration or through the captured reference closure. -/
public def Work.interpret (work : Work) (client : Nix.Client) (derivation report : String) :
    Except String Realization.ChainObservation := do
  let doc ← (DerivationJson.parse derivation).mapError reprStr
  discard <| work.mode doc
  let bundle ← Realization.observeBuild client "/nix/store" doc work.derivation report
  unless client.store == "local" && matchesOutputs work.job.outputs bundle.outputs do
    throw "joint report differs from admitted names or paths"
  Realization.observeGeneratedChain bundle []

public def Row.artifact (row : Row) : PublicationEvidence.Artifact :=
  ⟨row.path, row.narHash, row.narSize⟩

/-- The protected journal keeps the original documents. Only the attributed
named artifact rows have to travel into the guarded completion record. -/
public structure Terminal where
  owner : Subject
  derivation : String
  report : String
  rows : List Row
  deriving FromJson, ToJson

public def Terminal.roots (terminal : Terminal) : Array PublicationEvidence.Artifact :=
  (terminal.rows.map Row.artifact).toArray

public def Terminal.reference (terminal : Terminal) : ByteArray :=
  (toJson (terminal.owner, terminal.rows)).compress.toUTF8

/-- Name by name, read the exact artifact from a single checked selection. -/
public def rows (work : Work) (selection : Capabilities.Selection work.request PublicationEvidence.Artifact) :
    List Row :=
  work.names.attach.map fun name =>
    let root := selection.output ⟨name.val, List.mem_toFinset.mpr name.property⟩
    ⟨name.val, root.path, root.narHash, root.narSize⟩

/-- Interpret a retained transcript against an independently supplied capture.
Equality of the unordered root sets would miss a swap of two floating outputs. -/
public structure Confirmed (expected : Subject) (terminal : Terminal) (client : Nix.Client)
    (capture : PublicationEvidence.Receipt) where
  private mk ::
  /-- The admitted static local demand. -/
  work : Work
  /-- The single terminal report under that demand. -/
  chain : Realization.ChainObservation
  /-- The exact named answer obtained from the independent capture. -/
  selected : PublicationRefinement.Selected work.request chain capture
  /-- The ledger, boundary and complete dispatch match. -/
  attributed : terminal.owner = expected
  /-- The immutable descriptor decodes to this demand. -/
  admitted : decode expected.descriptor = .ok work
  /-- The retained document and stdout yield exactly this terminal report. -/
  interpreted : work.interpret client terminal.derivation terminal.report = .ok chain
  /-- Every retained row agrees with the independent named selection, in order. -/
  same : terminal.rows = rows work selected.result
  /-- The capture covers exactly these rows, including shared paths. -/
  roots : capture.roots = terminal.roots

/-- Compare a protected terminal record with the independent completion capture. -/
public def confirm (expected : Subject) (terminal : Terminal) (client : Nix.Client)
    (capture : PublicationEvidence.Receipt) : Option (Confirmed expected terminal client capture) := do
  match admitted : decode expected.descriptor with
  | .error _ => none
  | .ok work =>
    match interpreted : work.interpret client terminal.derivation terminal.report with
    | .error _ => none
    | .ok chain =>
      let selected ← PublicationRefinement.select work.request chain capture
      if checks : terminal.owner = expected ∧
          terminal.rows = rows work selected.result ∧ capture.roots = terminal.roots then
        some ⟨work, chain, selected, checks.1, admitted, interpreted,
          checks.2.1, checks.2.2⟩
      else none

end Hydra.Agent.NixExecutionBoundary.NamedDemand
