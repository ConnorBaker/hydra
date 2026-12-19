module

public import HydraElasticity.WarmPool
import all HydraElasticity.WarmPool
public import HydraDirectoryApi.ExecutorDirectory

/-! A fixed host under one serialized owner. The same writer epoch must
order intake, the launch gate and the directory. The actuator compares and
confirms the exact observed lifetime around this decision. -/

namespace Hydra.Controller.WarmPool.Host

open Hydra.Agent (WorkerInstance)

open ExecutorDirectory (Address Entry Identity)

/-- One turn's decision. The actuator may still fail after the decision. -/
public inductive Decision where
  /-- Reinspect before another turn without changing the managed unit. -/
  | pending
  /-- Request a new worker. Readiness needs a later turn. -/
  | start
  /-- The observed worker is available for intake. -/
  | running
  /-- The unit was already absent. -/
  | absent
  /-- Request removal of the observed live worker. -/
  | stop
  deriving DecidableEq, Repr

/-- The publication revision advances on every edit, including a repeated
suspension, and on every change of the launch gate's worker lifetime. -/
public structure Policy where
  /-- Non-reusable revision for this claimant. -/
  revision : Nat
  /-- The worker allowed new assignments, absent while suspended. -/
  actor : Option WorkerInstance
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Capabilities for one realization claimant on a single acquired epoch. -/
public structure Owner where
  /-- The claimant covered by this installation. -/
  who : UInt64
  /-- Activation and charge observations. -/
  ledger : Ledger
  /-- Read the policy for this claimant. -/
  read : IO Policy
  /-- Compare the observed policy revision before changing intake. -/
  publish : Nat → Option WorkerInstance → IO Bool
  /-- Directory authority for the configured fleet. -/
  id : Identity
  /-- Directory ordered by the same writer. -/
  directory : ExecutorDirectory.Provider Address
  /-- Fixed address of the installed worker. -/
  address : Address
  /-- Check this occurrence at the fixed endpoint. -/
  ready : WorkerInstance → IO Bool
  /-- Visit existing assignments without issuing new grants. -/
  visit : IO Unit

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def update (o : Owner) (rev : Nat) (change : ExecutorDirectory.Change Address) :
    IO Unit := do
  check (← o.directory.update o.id (.realization o.who) rev change)
    "managed host directory comparison failed"

private def suspend (o : Owner) (desired : Bool) (policy : Policy) : IO Unit := do
  if !desired && policy.actor.isSome then
    check (← o.publish policy.revision none) "managed host suspension failed"

private def withdraw (o : Owner) (revision : Nat) (entry : Option (Entry Address)) :
    IO Unit := do
  if let some e := entry then
    unless e.draining do update o revision .drain
    update o (if e.draining then revision else revision + 1) .withdraw

private def activate (o : Owner) (live : WorkerInstance) (revision : Nat)
    (entry : Option (Entry Address)) (demand : Demand) : IO Bool := do
  if entry.isNone || entry.any (·.draining) then update o revision (.register live o.address)
  unless demand.openForLaunch do o.ledger.reopen o.who live
  let latest ← o.read
  if latest.actor.isNone then
    unless ← o.ready live do return false
    check (← o.publish latest.revision (some live)) "managed host admission comparison failed"
  return true

private def close (o : Owner) (live : WorkerInstance) (revision : Nat)
    (entry : Option (Entry Address)) (generation : Nat) : IO Decision := do
  unless ← o.ledger.closeIdle o.who generation do return .pending
  withdraw o revision entry
  let final ← o.ledger.observe o.who
  check (final == ⟨false, none, generation⟩ && (← o.read).actor.isNone &&
    ((← o.directory.read).lookup (.realization o.who)).isNone && (← o.ready live))
    "managed host removal unconfirmed"
  return .stop

private def validate (o : Owner) (actor : Option WorkerInstance) (desired : Bool)
    (entry : Option (Entry Address)) (intake : Policy) (demand : Demand) : IO Unit := do
  check (entry.all fun e => actor == some e.worker && e.route == o.address)
    "unexpected managed host registration"
  check (!demand.openForLaunch || (demand.admitted == actor && entry.any (!·.draining)))
    "managed host gate and directory disagree"
  check (!(intake.actor.isSome && (!desired || intake.actor != demand.admitted)))
    "unexpected managed host intake policy"

private def respond (o : Owner) (desired : Bool) (actor : Option WorkerInstance)
    (revision : Nat) (entry : Option (Entry Address)) (demand : Demand) :
    IO Decision := do
  let some live := actor | do
    check (!(demand.charged || demand.openForLaunch || entry.isSome))
      "missing managed host with retained responsibility"
    return if desired then .start else .absent
  unless ← o.ready live do return .pending
  if demand.charged then
    check demand.openForLaunch "closed gate with managed holds"
    o.visit
    return .pending
  if desired then
    let running ← activate o live revision entry demand
    return if running then .running else .pending
  close o live revision entry demand.generation

/-- Decide the actuator effect under its lock. Suspension precedes the
charge observation. Visiting a charge always defers closure to another turn. -/
public def decide (o : Owner) (desired : Bool) (actor : Option WorkerInstance) :
    IO Decision := do
  let snapshot ← o.directory.read
  let role := ExecutorDirectory.Role.realization o.who
  let entry := snapshot.lookup role
  let revision := snapshot.revision role
  let policy ← o.read
  suspend o desired policy
  let intake ← o.read
  let demand ← o.ledger.observe o.who
  validate o actor desired entry intake demand
  respond o desired actor revision entry demand

end Hydra.Controller.WarmPool.Host
