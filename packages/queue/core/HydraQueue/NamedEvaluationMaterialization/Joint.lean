module

public import HydraQueue.ReportMaterialization
public import HydraAdmission.RemoteEvaluationWork.Descriptor
import HydraFoundation.Hex
import HydraQueue.DurableQueue.EnrollmentPlacements

/-! One immutable family selected before reading the report. The registry
uses one origin for the entire family, including the singleton case. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Joint

open Lean Hydra.Evaluator
open RemoteEvaluationWork (GrantCall)

/-- One explicit request at an exact segmented job name. -/
public structure Rule where
  authority : String
  profile : String
  name : List String
  outputs : List String
  deriving DecidableEq, ToJson, FromJson

/-- One independently provisioned worker route. The listener address
is a transport choice. Its ledger and retention identity are fixed. -/
public structure Target where
  history : String
  scope : String
  boundary : String
  claimant : UInt64
  operation : UInt64
  destination : String
  directory : String
  deriving DecidableEq, ToJson, FromJson

/-- The object shape is disjoint from the ordinary array of scalar rules. -/
public structure Policy where
  joint : Array Rule
  target : Option Target := none
  deriving DecidableEq, FromJson

/-- Preserve the original read-only policy bytes in the absence of a target. -/
public instance : ToJson Policy where
  toJson policy := Json.mkObj <| [("joint", toJson policy.joint)] ++
    policy.target.toList.map fun target => ("target", toJson target)

public def Policy.bytes (policy : Policy) : ByteArray := (toJson policy).compress.toUTF8

public def Rule.selection (rule : Rule) : String := DurableQueue.jointSelection rule.outputs

public abbrev Report := ReportMaterialization.AcceptedReport GrantCall ByteArray String

/-- Select the whole family by job name. A missing member fails evidence
construction instead of silently reducing the request. -/
public def select (rules : Array Rule) (report : Report) : Array String :=
  rules.filterMap fun rule => if rule.name == report.name then some rule.selection else none

/-- The exact set of selected rows, with an optional literal for each name.
A sibling outside the request can appear in the original citation only. -/
public structure Projection (rule : Rule) (job : Iets.Job) where
  entries : List (String × Option String)
  names : entries.map Prod.fst = rule.outputs
  unique : ∀ row ∈ entries, job.outputs.toList.filter (·.1 == row.1) = [row]

/-- Preserve unknown paths and reject duplicate or missing requested rows. -/
public def project (rule : Rule) (job : Iets.Job) : Except String (Projection rule job) := do
  unless !rule.outputs.isEmpty && decide (rule.outputs.Pairwise (· < ·)) do
    throw "expected nonempty, strictly ordered output names"
  let selected := job.outputs.filter (fun row => rule.outputs.contains row.1)
  let entries := (selected.qsort (fun x y => x.1 < y.1)).toList
  if exact : entries.map Prod.fst = rule.outputs ∧
      ∀ row ∈ entries, job.outputs.toList.filter (·.1 == row.1) = [row] then
    return ⟨entries, exact.1, exact.2⟩
  throw "report does not contain every requested name exactly once"

/-- Preserve report provenance and all original declarations independently
of the selected rows. Scalar planners receive no launch alternative. -/
public def citation (rule : Rule) (report : Report) (assignment : Nat)
    (selected : Projection rule report.job) : ByteArray :=
  let reference := Json.mkObj [
    ("rule", toJson rule), ("invocation", toJson report.attempt.invocation),
    ("attempt", toJson report.attempt.number),
    ("binding", toJson (Hex.encode report.source.effectiveInputs)),
    ("operation", toJson report.source.id.operation),
    ("claimant", toJson report.source.id.request.claimant),
    ("descriptor", toJson report.source.id.request.descriptor),
    ("assignment", toJson (toString assignment)), ("ordinal", toJson (toString report.ordinal)),
    ("derivation", toJson report.job.drvPath), ("outputs", toJson report.job.outputs),
    ("selected", toJson selected.entries)]
  (Json.mkObj [("jointReport", reference), ("placements", .arr #[])]).compress.toUTF8

end Hydra.Controller.NamedEvaluationMaterialization.Joint
