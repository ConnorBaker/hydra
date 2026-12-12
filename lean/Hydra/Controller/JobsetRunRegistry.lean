module

public import Hydra.Controller.StandingEvaluation

/-! A dedicated evaluation trigger binds a caller request to one invocation
and its original launch inputs. The caller chooses which observations qualify
to discharge a standing demand. The registry records a launch binding that
an evaluator can independently recover and execute. -/

namespace Hydra.Controller.JobsetRunRegistry

/-- The durable reply for a dedicated evaluation trigger. -/
public structure Run (Request Binding : Type) (Attempt : Type := Evaluator.Journal.Attempt) where
  /-- Immutable submission, including the caller's policy parameters. -/
  request : Request
  /-- Effective input attribution and immutable evaluation parameters. -/
  binding : Binding
  /-- The assigned invocation and its initial attempt. -/
  attempt : Attempt
  deriving Repr

/-- Use the original input binding with the evaluator's report journal. -/
public def Run.descriptor {Request Binding : Type} (run : Run Request Binding) :
    EvaluationWork.Descriptor Binding := ⟨run.attempt, run.binding⟩

/-- Registration can allocate a new run, recover the original, or refuse a
request whose identity is already taken. -/
public inductive Registration (Request Binding : Type) (Attempt : Type := Evaluator.Journal.Attempt) where
  /-- This registration created the original binding. -/
  | accepted (run : Run Request Binding Attempt)
  /-- This registration recovered the binding of an exact retry. -/
  | replayed (run : Run Request Binding Attempt)
  /-- The trigger identity carries a different accepted request. -/
  | conflict
  /-- The registry cannot assign another invocation identity. -/
  | exhausted
  deriving Repr

/-- Maximum number of retained occurrences returned from an inventory page. -/
public def maxPageSize : Nat := 256

/-- Durable registration and observation of dedicated evaluation runs.
Scope and trigger identity identify one submitted occurrence. A fresh
occurrence binds the exact request and candidate input and allocates a distinct
invocation. An exact retry recovers the original binding even if resolution now
produces another candidate. A different request at that identity conflicts.
Within a scope, later committed snapshots retain the previous registrations
and append fresh registrations in strictly increasing invocation order. The
caller controls admission of fresh triggers and producer assignment. -/
public structure Registry (Scope TriggerId Request Binding : Type) where
  /-- Commit the binding atomically or recover the original registration. A
  failed I/O acknowledgement may leave a committed binding. -/
  ensure : (scope : Scope) → (trigger : TriggerId) → (request : Request) →
    (candidate : Binding) → IO (Registration Request Binding)
  /-- Look up the original registration independently of current admission policy. -/
  lookup : Scope → TriggerId → IO (Option (Run Request Binding))
  /-- Read the last fresh registration in the scope at one committed snapshot.
  Successful retries preserve the original registration order. -/
  latest : Scope → IO (Option (TriggerId × Run Request Binding))
  /-- Recover every accepted occurrence for this scope at one committed snapshot. -/
  inventory : Scope → IO (Array (TriggerId × Run Request Binding))
  /-- Observe the first `min limit maxPageSize` retained occurrences strictly
  after this invocation in the scope, or all of them if fewer are available.
  Results are in ascending invocation order. Zero is the initial position.
  Each page observes a committed snapshot and a later page can include newer
  registrations. -/
  page : Scope → UInt64 → Nat → IO (Array (TriggerId × Run Request Binding)) :=
    fun scope after limit => do
      if limit == 0 then return #[]
      let later := (← inventory scope).filter (fun entry => after < entry.2.attempt.invocation)
      let ordered := later.qsort (fun left right => left.2.attempt.invocation < right.2.attempt.invocation)
      return ordered.extract 0 (min limit maxPageSize)

end Hydra.Controller.JobsetRunRegistry
