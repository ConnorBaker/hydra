module

public import HydraQueue.NamedEvaluationMaterialization.Joint
public import HydraNixExecution.NixExecutionBoundary.NamedDemand.Reference
import HydraNixApi.DerivationEvidence
import HydraFoundation.Distinct
import HydraNixApi.Nix.Path

/-! Static local Iets jobs. Every selected literal constrains the future
launch. The partial set of paths alone never identifies the selection. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Joint

open Hydra.Evaluator

/-- A policy is fixed before reading the first report. Each producer can
select at most one family per job. -/
public def validate (policy : Policy) : Except String Unit := do
  unless !policy.joint.isEmpty &&
      policy.joint.allDistinctBy (fun rule => (rule.authority, rule.profile, rule.name)) do
    throw "expected distinct joint job selections"
  for rule in policy.joint do
    unless JournalAuthority.valid rule.authority && Profiles.validKey rule.profile &&
        Outputs.ordered rule.outputs && rule.outputs.all
          (fun name => !name.isEmpty && name.toList.all Hydra.Store.Nix.isNameChar) do
      throw "expected a protected journal, profile and ordered static output selection"

private def localJob (report : Report) (selected : Projection rule report.job) : Except String Unit := do
  unless (Hydra.Store.Nix.pathName? "/nix/store" report.job.drvPath).isSome do
    throw "expected a local static derivation"
  for row in selected.entries.attach do
    have single : Outputs.named report.job.outputs row.val.1 = [row.val.2] := by
      rw [Outputs.named, Array.toList_filter, selected.unique row.val row.property]; rfl
    discard <| DerivationEvidence.request "/nix/store" report.job row.val.1 (Thunk.pure ⟨_, single.symm⟩)
    unless row.val.2.all (fun p => (Hydra.Store.Nix.pathName? "/nix/store" p).isSome) do
      throw "malformed selected output path"

/-- Interpret a family using the same local restrictions for each name. -/
public def render (rule : Rule) (assignment : Nat) (report : Report) : Except String ByteArray := do
  let selected ← project rule report.job
  localJob report selected
  return citation rule report assignment selected

/-- Authorize the exact original family against one local report. -/
public def evidence (rules : Array Rule) (assignment : Nat) (report : Report) (selection : String) :
    Except String ByteArray := do
  let #[rule] := rules.filter (fun r => r.name == report.name)
    | throw "expected a single joint selection"
  unless rule.authority == report.source.provenance && rule.selection == selection do
    throw "wrong joint selection or producer"
  render rule assignment report

/-- Build a single launch description from the same typed job and exact
projection as the checked citation. No reported sibling is an offer. -/
public def descriptor (rule : Rule) (job : Iets.Job) : Except String String := do
  let p ← project rule job
  Hydra.Agent.NixExecutionBoundary.NamedDemand.encode ⟨job.drvPath, p.entries⟩

end Hydra.Controller.NamedEvaluationMaterialization.Joint
