module

public import HydraDelivery.RetainedPublication
public import Lean.Data.Json
import Batteries.Data.Except

/-! Bind a verified artifact proposal to the work named by a retained
realization grant before preparing a destination or reopening its reference. -/

namespace Hydra.Controller.PublicationDispatch

open Lean Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)

/-- The selected realization at its original evaluation report. The generation
key is assigned to this work by the enclosing registry. -/
public structure Description where
  /-- Exact admitted derivation path. -/
  derivationPath : String
  /-- Configured store that supplied the admitted derivation. -/
  origin : String
  /-- Ordinal of the first accepted report. -/
  ordinal : Nat
  /-- Segmented job name. -/
  name : List String
  /-- Selected output name from the admitted report. -/
  output : String
  /-- Expected output path when the evaluator already knows it. -/
  reportedPath : Option String
  deriving DecidableEq, FromJson, ToJson

/-- Keep the existing realization grant descriptor format. -/
public def Description.encode (description : Description) : String :=
  (toJson description).compress

/-- The typed descriptor preserves the byte encoding used by earlier
gateway reservations, including when the reported path is absent. -/
public theorem Description.encode_eq_retainedFormat (description : Description) :
    description.encode = (Json.mkObj [
      ("derivationPath", toJson description.derivationPath), ("origin", toJson description.origin),
      ("ordinal", toJson description.ordinal), ("name", toJson description.name),
      ("output", toJson description.output), ("reportedPath", toJson description.reportedPath)]).compress := by
  rfl

/-- The retained descriptor interprets to the exact supplied selection. -/
@[expose] public def Description.matches (expected : Description) (descriptor : String) : Prop :=
  (Json.parse descriptor >>= fromJson?) = .ok expected

public instance (expected : Description) (descriptor : String) : Decidable (expected.matches descriptor) :=
  inferInstanceAs (Decidable (_ = Except.ok expected))

/-- One retained grant cannot authorize publication for two different
attributions or selected outputs. -/
public theorem Description.matches_unique {first second : Description} {descriptor : String}
    (left : first.matches descriptor) (right : second.matches descriptor) : first = second :=
  Except.ok.inj (left.symm.trans right)

private def mismatch : IO.Error :=
  IO.userError "publication work differs from the retained realization grant"

/-- Check the exact attribution before touching the retention backend. On
replay the caller supplies no work and can only recover the original binding. -/
public def propose
    (retention : RetainedPublication.Retention
      (Dispatch OperationId Claimant String) Publication Reference Current)
    (key : Key) (dispatch : Dispatch OperationId Claimant String) (expected : Description)
    (work : IO (Option Publication)) : IO (Option (Evidenced.Decision Reference)) :=
  if expected.matches dispatch.descriptor then
    RetainedPublication.propose retention key dispatch work
  else throw mismatch

/-- A mismatched proposal performs no transfer, preparation, or replay. -/
public theorem propose_refuses_mismatch
    (retention : RetainedPublication.Retention
      (Dispatch OperationId Claimant String) Publication Reference Current)
    (key : Key) (dispatch : Dispatch OperationId Claimant String) (expected : Description)
    (work : IO (Option Publication)) (different : ¬ expected.matches dispatch.descriptor) :
    propose retention key dispatch expected work =
      throw (IO.userError "publication work differs from the retained realization grant") := by
  simp [propose, different, mismatch]

end Hydra.Controller.PublicationDispatch
