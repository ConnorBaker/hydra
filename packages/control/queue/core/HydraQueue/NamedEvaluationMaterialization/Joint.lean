module

public import HydraFoundation.Config.Derive
public import HydraQueue.ReportMaterialization
public import HydraAdmission.RemoteEvaluationWork.Descriptor
import HydraFoundation.Hex
import HydraFoundation.Distinct
import HydraNixApi.Outputs
import HydraQueue.DurableQueue.EnrollmentPlacements

/-! One immutable family selected before reading the report. The registry
uses one origin for the entire family, including the singleton case. -/

public section

namespace Hydra.Controller.NamedEvaluationMaterialization.Joint

open Lean Hydra.Evaluator
open RemoteEvaluationWork (GrantCall)

/-- One explicit request at an exact segmented job name. -/
structure Rule where
  authority : String
  profile : String
  name : List String
  outputs : List String
  deriving DecidableEq, ToJson, FromJson

/-- One independently provisioned worker route. The listener address
is a transport choice. Its ledger and retention identity are fixed. -/
structure Target where
  history : String
  scope : String
  boundary : String
  claimant : UInt64
  operation : UInt64
  destination : String
  directory : String
  deriving DecidableEq, ToJson, FromJson

/-- The object shape is disjoint from the ordinary array of scalar rules. -/
structure Policy where
  joint : Array Rule
  target : Option Target := none
  deriving DecidableEq, FromJson, Hydra.Config.StrictToJson

def Policy.bytes (policy : Policy) : ByteArray := (toJson policy).compress.toUTF8

def Rule.selection (rule : Rule) : String := DurableQueue.jointSelection rule.outputs

abbrev Report := ReportMaterialization.AcceptedReport GrantCall ByteArray String

/-- Select the whole family by job name. A missing member fails evidence
construction instead of silently reducing the request. -/
def select (rules : Array Rule) (report : Report) : Array String :=
  rules.filterMap fun rule => if rule.name == report.name then some rule.selection else none

/-- The exact set of selected rows, with an optional literal for each name.
A sibling outside the request can appear in the original citation only. -/
structure Projection (rule : Rule) (job : Iets.Job) where
  entries : List (String × Option String)
  names : entries.map Prod.fst = rule.outputs
  unique : ∀ row ∈ entries, job.outputs.toList.filter (·.1 == row.1) = [row]

/-- Read in request order, preserving floating paths. A repeated declaration
invalidates only its own name; siblings need not be unique. -/
def project (rule : Rule) (job : Iets.Job) : Except String (Projection rule job) := do
  unless Outputs.ordered rule.outputs do
    throw "expected nonempty, strictly ordered output names"
  let groups := job.outputs.lookupGroup Prod.fst rule.outputs.length
  let entries := rule.outputs.flatMap groups.get
  if exact : entries.map Prod.fst = rule.outputs ∧ ∀ row ∈ entries, groups.get row.1 = [row] then
    return ⟨entries, exact.1, by simpa only [groups.get_eq] using exact.2⟩
  throw "report does not contain every requested name exactly once"

/-- Preserve report provenance and all original declarations independently
of the selected rows. Scalar planners receive no launch alternative. -/
def citation (rule : Rule) (report : Report) (assignment : Nat)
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
