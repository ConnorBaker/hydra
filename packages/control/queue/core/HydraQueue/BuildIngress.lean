module

public import HydraCompletionApi.Completion
public import Init.System.IO

/-! Direct realization requests for a trusted caller. A request identity
names one immutable enrollment. Only a subsequent observation can report
the completion authority's decision and the winning assignment's charge. -/

public section

namespace Hydra.Controller.BuildIngress

open Hydra.Completion

/-- A logical ingress and its pinned named reservation history and worker scope. -/
structure Scope where
  authority : String
  history : String
  scope : String
  deriving DecidableEq

/-- The caller retains this identity across retries and uncertain replies. -/
structure Identity extends Scope where
  token : String
  deriving DecidableEq

/-- A pre-provisioned derivation and output. The digest identifies the
operator-approved input manifest. Only local realization is supported. -/
structure Build where
  source : String
  /-- Canonical lowercase hexadecimal SHA-256. -/
  inputManifestSha256 : String
  storeDir : String
  derivationPath : String
  outputName : String
  expectedPath : Option String
  policy : String
  destination : Option String
  deriving DecidableEq

/-- Receipt of one registered generation. A refusal leaves no new binding. -/
inductive Result where
  | registered (key : Key)
  | conflict
  | exhausted
  | rejected
  deriving DecidableEq

/-- Compare the caller's work with the original binding even when the
current policy would admit different work. -/
def replay (saved requested : Build) (key : Key) : Result :=
  if saved = requested then .registered key else .conflict

/-- The same assignment that owns the pending or terminal decision. -/
structure Grant where
  operation : UInt64
  assignment : Nat
  chargeHeld : Bool

/-- An approved path to check after a successful decision. The grant retains
its separate charge observation. Neither the worker's realized path nor
current availability at any store follows from this reply. -/
structure CheckedExpectation where
  identity : Identity
  key : Key
  build : Build
  grant : Grant
  expectedPath : String

/-- An authoritative absence is different from a failed read. -/
inductive Observation where
  | absent
  | keyMismatch
  | registered (key : Key) (build : Build) (decision : Completion.Observation) (grant : Option Grant)

/-- Transport-independent operations. An exception leaves the result
unknown. The caller must have access to the requested scope. -/
structure Service where
  submit : Identity → Build → IO Result
  observe : Identity → Option Key → IO Observation

end Hydra.Controller.BuildIngress
