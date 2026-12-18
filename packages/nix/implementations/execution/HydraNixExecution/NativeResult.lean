module

public import HydraWorker.Control
public import HydraWorker.LaunchDescriptor.Core
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraNix.DerivationEvidence
public import HydraNix.Realization
public import HydraWorker.Protocol.WorkerControl
public import HydraStore.PublicationEvidence

/-!
The terminal receipt of an evidenced native worker. Bind its checked result
and exact NAR identity to one original launch. Reading the bytes observes
the historical result independently of current availability.
-/

namespace Hydra.Agent.NativeResult

open Lean Hydra.Completion
open Hydra.Agent.ExecutionAuthority (Handle)
open Hydra.Protocol.WorkerControl (Evidence)
open Hydra.Store.PublicationEvidence (Artifact)

/-- The exact native worker grant to which a result belongs. -/
public abbrev Dispatch := Handle UInt64 UInt64 String

private structure Binding where
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  assignment : Authorized.Assignment
  descriptor : String
  deriving DecidableEq, FromJson, ToJson

private def Binding.ofHandle (handle : Dispatch) : Binding :=
  ⟨handle.key.request, handle.key.generation, handle.dispatch.operation, handle.dispatch.claimant,
    handle.dispatch.assignment, handle.dispatch.descriptor⟩

/-- The named realization and exact NAR observed at the provisioned target. -/
public structure Result where
  /-- The admitted derivation path. -/
  derivationPath : String
  /-- The requested output name. -/
  outputName : String
  /-- The actual realizing store selector. -/
  targetStore : String
  /-- The namespace in that store. -/
  storeDir : String
  /-- The path of the exact realized NAR. -/
  path : String
  /-- The reported NAR identity at the accepted observation. -/
  narHash : String
  /-- The reported NAR length at the accepted observation. -/
  narSize : Nat
  deriving DecidableEq, FromJson, ToJson

/-- Project the result supplied by the worker exchange. -/
public def Result.evidence (result : Result) : Evidence :=
  ⟨result.derivationPath, result.outputName, result.path⟩

/-- Project the exact artifact observed when the worker checked the result. -/
public def Result.artifact (result : Result) : Artifact :=
  ⟨result.path, result.narHash, result.narSize⟩

private def Result.request (result : Result) : Evaluator.Iets.Job :=
  ⟨result.derivationPath, #[(result.outputName, some result.path)]⟩

/-- Select the representation used by the grant's reservation authority. -/
public inductive DescriptorMode where
  /-- The grant directly carries a versioned Nix launch selection. -/
  | exact
  /-- The grant carries a resource demand containing the exact selection. -/
  | named

private abbrev DescriptorMode.decode (mode : DescriptorMode) (descriptor : String) :
    Except String LaunchDescriptor.Descriptor :=
  match mode with
  | .exact => LaunchDescriptor.decode descriptor
  | .named => (LaunchDescriptor.NamedCapacity.interpret descriptor).map fun (_, expected) => .exact expected

/-- The observed name, store, and any previously known output path must
agree with the entire routed launch retained by the reservation authority. -/
public def accepts (handle : Dispatch) (result : Result) (mode : DescriptorMode := .exact) : Bool :=
  match (mode.decode handle.dispatch.descriptor).toOption with
  | some (.exact expected) =>
    expected.derivationPath == result.derivationPath && expected.outputName == result.outputName &&
      expected.targetStore == some result.targetStore && expected.storeDir == some result.storeDir &&
      expected.originStore.isSome && expected.outputPath.all (· == result.path) &&
      !result.narHash.isEmpty &&
      (Evaluator.DerivationEvidence.request result.storeDir result.request result.outputName).isOk
  | _ => false

private structure Encoded where
  version : Nat
  binding : Binding
  result : Result
  closureSha256? : Option String
  deriving FromJson, ToJson

/-- A receipt checked against its original immutable grant. -/
public structure Receipt (handle : Dispatch) (mode : DescriptorMode := .exact) where
  private mk ::
  /-- The historical result accepted by the guard. -/
  result : Result
  /-- The result interprets the exact recorded launch. -/
  accepted : accepts handle result mode = true
  /-- Present on version 2 exact receipts. Version 1 binds only the root. -/
  closureSha256? : Option String

private def version (digest : Option String) : Nat := if digest.isSome then 2 else 1

private def validDigest (_mode : DescriptorMode) (digest : Option String) : Bool :=
  match digest with
  | none => true
  | some hash => hash.length == 64 && hash.toList.all ("0123456789abcdef".contains ·)

/-- Read an accepted terminal receipt for one exact historical grant.
This check consults no files or live store metadata. -/
public def read (handle : Dispatch) (bytes : ByteArray) (mode : DescriptorMode := .exact) :
    Option (Receipt handle mode) := do
  let text ← String.fromUTF8? bytes
  let encoded : Encoded ← ((Json.parse text).bind fromJson?).toOption
  unless validDigest mode encoded.closureSha256? &&
      encoded.version == version encoded.closureSha256? && encoded.binding == Binding.ofHandle handle &&
      (toJson encoded).compress == text do none
  if accepted : accepts handle encoded.result mode = true then
    return ⟨encoded.result, accepted, encoded.closureSha256?⟩
  else
    none

/-- The canonical success reference retained atomically with the decision. -/
public def Receipt.encode {handle : Dispatch} {mode : DescriptorMode}
    (receipt : Receipt handle mode) : ByteArray :=
  let digest := receipt.closureSha256?
  (toJson (⟨version digest, Binding.ofHandle handle, receipt.result, digest⟩ : Encoded)).compress.toUTF8

/-- A decoded historical result agrees with the selected named output
and any known path in the exact grant. -/
private theorem Receipt.selected_output {handle : Dispatch} {mode : DescriptorMode}
    (receipt : Receipt handle mode) {expected : LaunchDescriptor.Expected}
    (decoded : mode.decode handle.dispatch.descriptor = .ok (.exact expected)) :
    receipt.result.derivationPath = expected.derivationPath ∧
      receipt.result.outputName = expected.outputName ∧
      ∀ path, expected.outputPath = some path → receipt.result.path = path := by
  have accepted := receipt.accepted
  simp only [accepts, decoded, Except.toOption, Bool.and_eq_true, beq_iff_eq] at accepted
  rcases accepted with ⟨⟨⟨⟨⟨⟨⟨derivation, output⟩, _⟩, _⟩, _⟩, agrees⟩, _⟩, _⟩
  refine ⟨derivation.symm, output.symm, ?_⟩
  intro path given
  rw [given, Option.all_some, beq_iff_eq] at agrees
  exact agrees.symm

/-- Extract the selection from a receipt in the exact descriptor mode. -/
public theorem Receipt.known_output {handle : Dispatch} (receipt : Receipt handle)
    {expected : LaunchDescriptor.Expected}
    (decoded : LaunchDescriptor.decode handle.dispatch.descriptor = .ok (.exact expected)) :
    receipt.result.derivationPath = expected.derivationPath ∧
      receipt.result.outputName = expected.outputName ∧
      ∀ path, expected.outputPath = some path → receipt.result.path = path :=
  receipt.selected_output decoded

/-- A named receipt agrees with the exact work inside the original demand
descriptor. The encoded receipt still binds the full descriptor. -/
public theorem Receipt.named_output {handle : Dispatch} (receipt : Receipt handle .named)
    {work : String} {expected : LaunchDescriptor.Expected}
    (decoded : LaunchDescriptor.NamedCapacity.interpret handle.dispatch.descriptor = .ok (work, expected)) :
    receipt.result.derivationPath = expected.derivationPath ∧
      receipt.result.outputName = expected.outputName ∧
      ∀ path, expected.outputPath = some path → receipt.result.path = path :=
  receipt.selected_output (by
    rw [DescriptorMode.decode, decoded]
    rfl)

/-- Extract the one named output from a checked worker bundle. -/
public def evidenceOf (bundle : Store.Realization.Bundle) : Option Evidence :=
  if singleton : bundle.outputs.size = 1 then
    let (name, path) := bundle.outputs[0]'(by simp [singleton])
    some ⟨bundle.derivationPath, name, path⟩
  else none

/-- Named evidence comes from the sole output of the checked bundle. -/
public theorem evidenceOf_exact {bundle : Store.Realization.Bundle} {evidence : Evidence}
    (observed : evidenceOf bundle = some evidence) :
    bundle.derivationPath = evidence.derivationPath ∧
      bundle.outputs.toList = [(evidence.outputName, evidence.outputPath)] := by
  unfold evidenceOf at observed
  split at observed
  · rename_i singleton
    obtain ⟨⟨name, path⟩, outputs⟩ := Array.size_eq_one_iff.mp singleton
    simp [outputs] at observed
    cases observed
    exact ⟨rfl, congrArg Array.toList outputs⟩
  · contradiction

/-- Form the evidence-bearing success together with the exact local closure
observation so a worker can durably publish that exact closure before
committing terminal success. Both exact and named receipts commit to the
full closure SHA-256 digest (version 2). -/
public def captureWithClosureIn (mode : DescriptorMode) (nix : System.FilePath) (handle : Dispatch)
    (echo : Evidence) (bundle : Store.Realization.Bundle) :
    IO (Option (Receipt handle mode × Store.PublicationEvidence.Receipt)) := do
  unless evidenceOf bundle = some echo do return none
  let scope : Store.PublicationEvidence.Scope :=
    ⟨bundle.client.store, s!"{handle.key.request}/{handle.key.generation}/{handle.dispatch.assignment}",
      bundle.storeDir⟩
  let (root, captured) ← Store.PublicationEvidence.captureAt nix bundle.client scope echo.outputPath
  let result := ⟨echo.derivationPath, echo.outputName, bundle.client.store, bundle.storeDir.toString,
    root.path, root.narHash, root.narSize⟩
  if accepted : accepts handle result mode = true then
    let digest := some (Store.PublicationEvidence.closureSha256 captured.table)
    return some (⟨result, accepted, digest⟩, captured)
  else
    return none

/-- Form the evidence-bearing success after receiving the exact result.
Ask Nix to verify the named artifact and its closure while reading its NAR
identity. A deployment must establish that the store supplies a coherent
observation for that checked build. This operation grants no retention. -/
public def captureIn (mode : DescriptorMode) (nix : System.FilePath) (handle : Dispatch)
    (echo : Evidence) (bundle : Store.Realization.Bundle) : IO (Option (Receipt handle mode)) := do
  let some (receipt, _) ← captureWithClosureIn mode nix handle echo bundle | return none
  return some receipt

/-- Capture a success whose dispatch uses an exact Nix descriptor. -/
public def capture (nix : System.FilePath) (handle : Dispatch) (echo : Evidence)
    (bundle : Store.Realization.Bundle) : IO (Option (Receipt handle)) :=
  captureIn .exact nix handle echo bundle

end Hydra.Agent.NativeResult
