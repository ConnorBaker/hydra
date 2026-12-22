module

public import HydraEvaluationApi.Journal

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
  /-- Optional single-snapshot inventory across multiple scopes. When omitted,
  `Registry.inventoryScopes` falls back to calling `inventory` per scope. -/
  inventoryScopes? : Option (Array Scope → IO (Array (Scope × Array (TriggerId × Run Request Binding)))) := none
  /-- Largest exact row request this route supports, or none for no ceiling.
  A smaller ceiling at a replacement requires rechecking the caller's needs. -/
  pageCeiling : Option {n : Nat // 0 < n} := none
  /-- A zero limit returns no rows. Otherwise read the first requested
  registrations strictly after the cursor in ascending invocation order,
  or the whole suffix if shorter. A provider can declare a fixed positive
  ceiling, in which case the effective request is the smaller of the two.
  Zero is the initial cursor.
  Each page observes one committed snapshot. An empty positive-width page
  exhausts that snapshot. Later reads can see new registrations. -/
  page : Scope → UInt64 → Nat → IO (Array (TriggerId × Run Request Binding)) :=
    fun scope after limit => do
      if limit == 0 then return #[]
      let later := (← inventory scope).filter (fun entry => after < entry.2.attempt.invocation)
      let ordered := later.qsort (fun left right => left.2.attempt.invocation < right.2.attempt.invocation)
      return ordered.extract 0 (pageCeiling.elim limit fun cap => min limit cap.val)

/-- Read accepted occurrences across multiple scopes, using the registry's
batched snapshot query when available. -/
public def Registry.inventoryScopes {Scope TriggerId Request Binding : Type}
    (registry : Registry Scope TriggerId Request Binding) (scopes : Array Scope) :
    IO (Array (Scope × Array (TriggerId × Run Request Binding))) := do
  if scopes.isEmpty then return #[]
  match registry.inventoryScopes? with
  | some batch => batch scopes
  | none => scopes.mapM fun scope => return (scope, ← registry.inventory scope)

end Hydra.Controller.JobsetRunRegistry
