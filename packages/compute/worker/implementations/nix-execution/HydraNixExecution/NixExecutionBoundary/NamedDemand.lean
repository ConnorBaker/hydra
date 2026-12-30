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

/-- Decode already checked the order. For raw, even malformed work, preserve
exactly the set of selected names, independently of the report and siblings. -/
public def Work.request (work : Work) (order : Decidable (Outputs.ordered work.names) := inferInstance) :
    Capabilities.Request String String :=
  ⟨work.derivation, [], match order with
    | .isTrue ok => ⟨work.names, ((Outputs.ordered_iff _).mp ok).2.nodup⟩
    | .isFalse _ => work.names.toFinset⟩

public theorem Work.request_eq (work : Work) (order : Decidable (Outputs.ordered work.names) := inferInstance) :
    work.request order = ⟨work.derivation, [], work.names.toFinset⟩ := by
  cases order <;> simp only [request, List.toFinset_eq]

@[inline] public def Work.installable (work : Work) : String :=
  work.derivation ++ "^" ++ String.intercalate "," work.names

/-- With distinct terminal names and one matching declaration each, equal
sizes witness a permutation; no sorting or repeated multiset erasure. -/
public def matchesOutputs (outputs : Array (String × Option String)) (actual : Array (String × String))
    (reported : Outputs.Table outputs := Outputs.prepare outputs actual.size) : Bool :=
  actual.size == outputs.size && actual.allDistinctBy Prod.fst &&
    actual.all (fun (name, path) => Outputs.agrees outputs name path (reported.named name))

/-- The checked command mode and the remaining check of its stdout against
that very job and document. Retain neither table in the terminal record. -/
public structure Ready where
  private mk ::
  mode : BuildMode
  finish : Nix.Client → String → Except String Realization.ChainObservation

/-- Validate each name against the same queried document before starting
the child. Keep request and observation interleaved: the first error wins. -/
public def Work.prepare (work : Work) (doc : DerivationJson.Document) : Except String Ready := do
  let mut mode := BuildMode.standard
  let job := work.job
  let reported := Outputs.prepare job.outputs job.outputs.size
  let prepared := Thunk.mk fun _ => DerivationEvidence.prepare doc job.drvPath job.outputs.size
  for (name, _) in work.outputs do
    let request ← DerivationEvidence.request "/nix/store" job name (reported.named name)
    let observed ← DerivationEvidence.observe request doc prepared.get
    if BuildMode.ofDeclaration observed.declaration = .floating then mode := .floating
  return ⟨mode, fun client report => do
    let bundle ← Realization.observeBuild client "/nix/store" doc job.drvPath report (some prepared.get)
    unless client.store == "local" && matchesOutputs job.outputs bundle.outputs reported do
      throw "joint report differs from admitted names or paths"
    Realization.observeGeneratedChain bundle []⟩

/-- Reconstruct the same command and terminal checks for historical replay. -/
public def Work.interpret (work : Work) (client : Nix.Client) (derivation report : String) :
    Except String Realization.ChainObservation := do
  let doc ← (DerivationJson.parse derivation).mapError reprStr
  (← work.prepare doc).finish client report

/-- At launch the read already attests to the exact parse. Applying its
continuation is replay, including the exact first error, without reparsing. -/
public theorem Work.interpret_eq_finish {work : Work} {doc : DerivationJson.Document} {ready : Ready}
    {derivation : String} (parsed : DerivationJson.parse derivation = .ok doc)
    (checked : work.prepare doc = .ok ready) (client : Nix.Client) (report : String) :
    work.interpret client derivation report = ready.finish client report := by
  simp only [interpret, parsed, Except.mapError, Bind.bind, Except.bind, checked]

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
public def rows (work : Work) {order}
    (selection : Capabilities.Selection (work.request order) PublicationEvidence.Artifact) : List Row :=
  work.outputs.attach.map fun ⟨(name, _), mem⟩ =>
    let root := selection.output ⟨name, by
      rw [work.request_eq order]; exact List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) mem)⟩
    ⟨name, root.path, root.narHash, root.narSize⟩

/-- Interpret a retained transcript against an independently supplied capture.
Equality of the unordered root sets would miss a swap of two floating outputs. -/
public structure Confirmed (expected : Subject) (terminal : Terminal) (client : Nix.Client)
    (capture : PublicationEvidence.Receipt) where
  private mk ::
  /-- The admitted static local demand. -/
  work : Demand
  /-- The single terminal report under that demand. -/
  chain : Realization.ChainObservation
  /-- The exact named answer obtained from the independent capture. -/
  selected : PublicationRefinement.Selected (work.request (.isTrue work.ordered)) chain capture
  /-- The ledger, boundary and complete dispatch match. -/
  attributed : terminal.owner = expected
  /-- The immutable descriptor decodes to this demand. -/
  admitted : decode expected.descriptor = .ok work
  /-- The retained document and stdout yield exactly this terminal report. -/
  interpreted : work.interpret client terminal.derivation terminal.report = .ok chain
  /-- Every retained row agrees with the independent named selection, in order. -/
  same : terminal.rows = rows work.toWork selected.result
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
      let selected ← PublicationRefinement.select (work.request (.isTrue work.ordered)) chain capture
      if checks : terminal.owner = expected ∧
          terminal.rows = rows work.toWork selected.result ∧ capture.roots = terminal.roots then
        some ⟨work, chain, selected, checks.1, admitted, interpreted,
          checks.2.1, checks.2.2⟩
      else none

end Hydra.Agent.NixExecutionBoundary.NamedDemand
