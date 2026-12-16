module

public import HydraNixExecution.NixExecutionBoundary.Core
public import HydraStore.PublicationSelection
import HydraNix.Nix.Path

/-! One prepared local derivation, an explicit finite set of requested names,
and a joint terminal command. The descriptor version fixes both stores to
local and the namespace to /nix/store. The original scalar decoder rejects it. -/

namespace Hydra.Agent.NixExecutionBoundary.NamedDemand

open Lean Hydra.Store Hydra.Evaluator Hydra.Completion Hydra.Agent.ExecutionBoundary

/-- A literal path is a constraint even when the derivation declares a floating output. -/
public structure Work where
  derivation : String
  outputs : List (String × Option String)
  deriving DecidableEq, FromJson, ToJson

public def Work.job (work : Work) : Iets.Job := ⟨work.derivation, work.outputs.toArray⟩
public def Work.names (work : Work) : List String := work.outputs.map Prod.fst

/-- Exactly the selected names, independently of the report and declared siblings. -/
public def Work.request (work : Work) : Capabilities.Request String String :=
  ⟨work.derivation, [], work.names.toFinset⟩

public def Work.installable (work : Work) : String :=
  work.derivation ++ "^" ++ String.intercalate "," work.names

private def tag := "hydra-realization:2:"

/-- A unique order for the immutable descriptor, terminal rows and command.
Reject selectors, unrootable names and malformed addresses before admission. -/
public def encode (work : Work) : Except String String := do
  let text := tag ++ (toJson work).compress
  unless text.utf8ByteSize ≤ 8192 && !work.names.isEmpty &&
      decide (work.names.Pairwise (· < ·)) &&
      (Nix.pathName? "/nix/store" work.derivation).isSome do
    throw "expected one local derivation and a sorted nonempty selection"
  for (name, literal) in work.outputs do
    unless name.toList.all (fun c => c.isAlphanum || "+-._?=".contains c) &&
        literal.all (fun path => (Nix.pathName? "/nix/store" path).isSome) do
      throw "invalid local output name or path"
    discard <| DerivationEvidence.request "/nix/store" work.job name
  return text

/-- Reject legacy, malformed and noncanonical launch descriptions. -/
public def decode (text : String) : Except String Work := do
  unless text.startsWith tag && text.utf8ByteSize ≤ 8192 do throw "expected a joint local demand"
  let work : Work ← (Json.parse (text.drop tag.length).toString).bind fromJson?
  unless (← encode work) == text do throw "noncanonical joint local demand"
  return work

/-- Validate all names in the same queried document before starting the child. -/
public def Work.mode (work : Work) (doc : DerivationJson.Document) : Except String BuildMode := do
  let mut mode := BuildMode.standard
  for name in work.names do
    let request ← DerivationEvidence.request "/nix/store" work.job name
    let observed ← DerivationEvidence.observe request doc
    if BuildMode.ofDeclaration observed.declaration = .floating then mode := .floating
  return mode

/-- Require one complete terminal report. No extra selected output may enter
through a sibling declaration or through the captured reference closure. -/
public def Work.interpret (work : Work) (client : Nix.Client) (derivation report : String) :
    Except String Realization.ChainObservation := do
  let doc ← (DerivationJson.parse derivation).mapError reprStr
  discard <| work.mode doc
  let bundle ← Realization.observeBuild client "/nix/store" doc work.derivation report
  unless client.store == "local" && decide ((bundle.outputs.toList.map Prod.fst).Perm work.names)
      && bundle.outputs.all (fun (name, path) => Outputs.agrees work.job.outputs name path) do
    throw "joint report differs from admitted names or paths"
  Realization.observeGeneratedChain bundle []

/-- Durable terminal row. Repeated paths retain separate names. -/
public structure Row where
  name : String
  path : String
  narHash : String
  narSize : Nat
  deriving DecidableEq, FromJson, ToJson

public def Row.artifact (row : Row) : PublicationEvidence.Artifact :=
  ⟨row.path, row.narHash, row.narSize⟩

/-- The compact reference is compared to the independently expected ledger,
boundary and complete dispatch, including the exact versioned descriptor. -/
public structure Subject where
  ledger : String × String
  boundary : String
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  assignment : Authorized.Assignment
  descriptor : String
  deriving DecidableEq, FromJson, ToJson

public def subject (ledger : String × String) (boundary : String) (h : Control.DispatchHandle) : Subject :=
  ⟨ledger, boundary, h.key.request, h.key.generation, h.dispatch.operation, h.dispatch.claimant,
    h.dispatch.assignment, h.dispatch.descriptor⟩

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

/-- Interpret compact completion bytes for the expected original dispatch. -/
public def readReference (owner : Subject) (bytes : ByteArray) : Option (List Row) := do
  let text ← String.fromUTF8? bytes
  let (supplied, entries) ← ((Json.parse text).bind (fromJson? (α := Subject × List Row))).toOption
  guard (supplied = owner ∧ (toJson (owner, entries)).compress = text)
  let work ← (decode owner.descriptor).toOption
  guard (entries.map Row.name = work.names)
  guard (entries.all fun row => !row.narHash.isEmpty &&
    (Nix.pathName? "/nix/store" row.path).isSome && Outputs.agrees work.job.outputs row.name row.path)
  return entries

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
