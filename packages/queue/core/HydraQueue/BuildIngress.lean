module

public import HydraCompletionApi.Completion
public import Init.System.IO

/-! Direct realization requests for a trusted caller. A request identity
names one immutable enrollment. Only a subsequent observation can report
the completion authority's decision and the winning assignment's charge. -/

namespace Hydra.Controller.BuildIngress

open Hydra.Completion

/-- A logical ingress and its pinned named reservation history and worker scope. -/
public structure Scope where
  authority : String
  history : String
  scope : String
  deriving DecidableEq

/-- The caller retains this identity across retries and uncertain replies. -/
public structure Identity extends Scope where
  token : String
  deriving DecidableEq

/-- A pre-provisioned derivation and output. The digest identifies the
operator-approved input manifest. Only local realization is supported. -/
public structure Build where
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
public inductive Result where
  | registered (key : Key)
  | conflict
  | exhausted
  | rejected
  deriving DecidableEq

/-- Compare the caller's work with the original binding even when the
current policy would admit different work. -/
public def replay (saved requested : Build) (key : Key) : Result :=
  if saved = requested then .registered key else .conflict

public theorem replay_registered_iff (saved requested : Build) (key found : Key) :
    replay saved requested key = .registered found ↔ saved = requested ∧ key = found := by
  unfold replay
  split <;> simp_all

/-- The same assignment that owns the pending or terminal decision. -/
public structure Grant where
  operation : UInt64
  assignment : Nat
  chargeHeld : Bool

/-- An approved path to check after a successful decision. The grant retains
its separate charge observation. Neither the worker's realized path nor
current availability at any store follows from this reply. -/
public structure CheckedExpectation where
  identity : Identity
  key : Key
  build : Build
  grant : Grant
  expectedPath : String

/-- An authoritative absence is different from a failed read. -/
public inductive Observation where
  | absent
  | keyMismatch
  | registered (key : Key) (build : Build) (decision : Completion.Observation) (grant : Option Grant)

/-- Transport-independent operations. An exception leaves the result
unknown. The caller must have access to the requested scope. -/
public structure Service where
  submit : Identity → Build → IO Result
  observe : Identity → Option Key → IO Observation

/-- One successful application invocation in the configured scope. The
worlds delimit the operation itself, before any reply encoding. Matching
the scope does not establish the caller's authorization. -/
public def Invoked {Command Reply : Type} (scope : Scope)
    (operation : Identity → Command → IO Reply) (id : Identity) (command : Command)
    (result : Reply) (before after : ST.Internal.Void IO.RealWorld) : Prop :=
  id.toScope = scope ∧ operation id command before = .ok result after

end Hydra.Controller.BuildIngress
