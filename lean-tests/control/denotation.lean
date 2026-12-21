module

import HydraSemantics.BackendContract
import HydraAuthority.CompletionJournal
import HydraAuthority.GrantProposal
import HydraAdmission.GrantProposalJournal
import HydraAuthorityLaws.Execution.BackendSubstitution
import HydraAuthorityLaws.Execution.ExecutionAuthority
import HydraAuthorityLaws.Execution.GrantAuthorization
import HydraAuthorityLaws.Execution.RequestResolution
import HydraStoreApi.AddressedClosure
import HydraStoreApi.Availability
import HydraFoundation.Demand
import HydraCompletionApi.Capacity
import HydraPlacement.Model
import HydraPlacement.Placement
import HydraPlacementApi.Snapshot.Basic
import HydraAdmission.AdmissionLoop
import HydraQueueRpcLaws.BuildIngress
import HydraRegistryLaws.ReconciliationTrace
import HydraRegistryLaws.ReconciliationTrace
import HydraSystemLaws.Execution.Denotation
import Cslib.Languages.Mech.Choreography.Basic
import HydraPlacement.Placement
import Std.Sync.Mutex
meta import HydraRegistryLaws.ReconciliationTrace
meta import HydraRegistryLaws.ReconciliationTrace
meta import HydraPlacement.Placement
public import HydraAdmissionLaws.AdmissionLoop

open Hydra

namespace HydraLeanTest

private def root : String := "root"
private def dependency : String := "dependency"
private def leaf : String := "leaf"

private def refersTo (parent child : String) : Prop :=
  (parent = root ∧ child = dependency) ∨ (parent = dependency ∧ child = leaf)

private def roots : Set String := {path | path = root}
private def shallowView : Set String := {path | path = root ∨ path = dependency}
private def completeView : Set String := {path | path = root ∨ path = dependency ∨ path = leaf}

private theorem leafNotInShallowView : leaf ∉ shallowView := by
  change ¬ (leaf = root ∨ leaf = dependency)
  decide

example : Availability.usable refersTo completeView roots := by
  apply (Availability.usable_iff refersTo completeView roots).mpr
  intro path needed
  obtain ⟨source, isRoot, reaches⟩ := (Availability.mem_referenceClosure refersTo roots path).mp needed
  cases reaches with
  | refl => exact Or.inl isRoot
  | tail _ step =>
    rcases step with direct | indirect
    · exact Or.inr (Or.inl direct.2)
    · exact Or.inr (Or.inr indirect.2)

-- The direct references suffice for a shallow view, but the leaf is required as well.
example : ¬ Availability.usable refersTo shallowView roots := by
  intro usableRoot
  have direct : Relation.ReflTransGen refersTo root dependency := .single (Or.inl ⟨rfl, rfl⟩)
  have reaches : Relation.ReflTransGen refersTo root leaf := .tail direct (Or.inr ⟨rfl, rfl⟩)
  have required :=
    (Availability.mem_referenceClosure refersTo roots leaf).mpr ⟨root, rfl, reaches⟩
  exact leafNotInShallowView ((Availability.usable_iff refersTo shallowView roots).mp usableRoot required)

private def support (required : String) : FiniteSupports String Unit :=
  fun _ => {evidence | evidence = {required}}

private theorem singletonAccepted (required : String) (facts : Set String) :
    () ∈ Demand.ofSupports (support required) facts ↔ required ∈ facts := by
  rw [Demand.mem_ofSupports]
  constructor
  · rintro ⟨evidence, sufficient, accepted⟩
    change evidence = {required} at sufficient
    subst evidence
    exact accepted (by simp)
  · intro accepted
    refine ⟨{required}, rfl, ?_⟩
    intro fact member
    have same : fact = required := by simpa using member
    simpa only [same] using accepted

private def demand : Demand String Unit :=
  Demand.bind (Demand.ofSupports (support root)) (fun _ => Demand.ofSupports (support leaf))

example : () ∈ demand completeView := by
  refine (Demand.mem_bind ..).mpr ⟨(), ?_, ?_⟩
  · exact (singletonAccepted root completeView).mpr (Or.inl rfl)
  · exact (singletonAccepted leaf completeView).mpr (Or.inr (Or.inr rfl))

example : () ∉ demand shallowView := by
  intro accepted
  obtain ⟨_, _, leafAccepted⟩ := (Demand.mem_bind ..).mp accepted
  exact leafNotInShallowView ((singletonAccepted leaf shallowView).mp leafAccepted)

private inductive Role where
  | waiter | history
  deriving DecidableEq

private inductive Slot where
  | request | result
  deriving DecidableEq

private def slotSig : Cslib.Mech.LocalSig :=
  ⟨Slot, fun | .request => String | .result => Bool⟩

open Cslib.Languages.Mech in
private def completionRead : Choreography Role (fun _ => slotSig) Empty Empty :=
  .pre (.com .waiter (.var ⟨.request, rfl⟩) .history ⟨.request, rfl⟩)
    (.pre (.com .history (.var ⟨.result, rfl⟩) .waiter ⟨.result, rfl⟩) .nil)

example : completionRead.pn = {.waiter, .history} := by decide

open Hydra.Completion

private def expect [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private abbrev GrantModel := GrantRecovery.State UInt64 UInt64 String

private def fixtureStore (history : Std.Mutex GrantModel) (polls : Std.Mutex (Array Key)) :
    RecoverableStore where
  reserve key := history.atomically (modify (·.reserve key))
  grant key operation request := history.atomically (modifyGet (·.grant key operation request))
  dispatch key := do
    polls.atomically (modify (·.push key))
    history.atomically (do return (← get).pendingDispatch key)
  resolve key claimant assignment outcome :=
    history.atomically (modifyGet (·.resolve key claimant assignment outcome))
  read key := history.atomically (do return (← get).authority.read key)

private structure WorkActivity where
  active : Nat := 0
  peak : Nat := 0

private def awaitWorker (label : String) (started : IO.Promise Unit) : IO Unit := do
  for _ in [:1000] do
    if ← started.isResolved then return ()
    IO.sleep 10
  throw (IO.userError s!"worker did not reach its gate: {label}")

private def checkReconciliation : IO Unit := do
  let first : Key := ⟨1, 0⟩
  let second : Key := ⟨2, 0⟩
  let third : Key := ⟨3, 0⟩
  let finished : Key := ⟨4, 0⟩
  let keys := #[first, second, third, finished]
  let history ← Std.Mutex.new (GrantRecovery.State.empty : GrantModel)
  let polls ← Std.Mutex.new (#[] : Array Key)
  let store := fixtureStore history polls
  for key in keys do
    store.reserve key
    expect "give each generation a grant" (← store.grant key 1 ⟨key.request, none, "original"⟩)
      (.recorded (.granted 0))
  let discovery : DispatchDiscovery := ⟨do
    expect "replace the third grant after inventory" (← store.grant third 2 ⟨3, some 0, "replacement"⟩)
      (.recorded (.granted 1))
    expect "finish the fourth generation after inventory" (← store.resolve finished 4 0 .succeeded)
      .committed
    -- Repeated inventory entries must not cause repeated local dispatches.
    return #[first, second, first, third, finished]⟩
  let firstStarted ← IO.Promise.new (α := Unit)
  let secondStarted ← IO.Promise.new (α := Unit)
  let thirdStarted ← IO.Promise.new (α := Unit)
  let releaseFirst ← IO.Promise.new (α := Unit)
  let releaseSecond ← IO.Promise.new (α := Unit)
  let activity ← Std.Mutex.new ({} : WorkActivity)
  let work := fun (key : Key) (dispatch : GrantRecovery.Dispatch UInt64 UInt64 String) => do
    activity.atomically (modify fun state =>
      { active := state.active + 1, peak := max state.peak (state.active + 1) })
    try
      if key == first then
        firstStarted.resolve ()
        IO.wait releaseFirst.result!
        throw (IO.userError "first worker failed")
      if key == second then
        secondStarted.resolve ()
        IO.wait releaseSecond.result!
      if key == third then
        thirdStarted.resolve ()
      return some dispatch.descriptor
    finally
      activity.atomically (modify fun state => { state with active := state.active - 1 })
  let accept := fun (_ : Key) (dispatch : GrantRecovery.Dispatch UInt64 UInt64 String) evidence =>
    pure (evidence == dispatch.descriptor)
  let sweep ← BaseIO.asTask (prio := .dedicated)
    (Controller.ReconciliationTrace.run discovery store 2 work accept)
  try
    awaitWorker "first" firstStarted
    awaitWorker "second" secondStarted
    expect "two workers overlap before either gate opens" (← activity.atomically get).active 2
    expect "replace the second grant after its lookup"
      (← store.grant second 2 ⟨99, some 0, "new claimant"⟩) (.recorded (.granted 1))
    releaseSecond.resolve ()
    awaitWorker "third, while the first is still gated" thirdStarted
  finally
    releaseFirst.resolve ()
    releaseSecond.resolve ()
  let observation ← IO.wait sweep
  let .ok results := observation.result | throw (IO.userError "dispatch inventory failed")
  expect "maximum active workers" (← activity.atomically get).peak 2
  expect "results retain first occurrence order" (results.map Prod.fst) keys
  let seen ← polls.atomically get
  for key in keys do
    expect "one current dispatch lookup per generation" (seen.count key) 1
  let some (_, Controller.Recoverable.Result.workFailed failed cause) := results[0]?
    | throw (IO.userError "expected the first worker to fail")
  expect "first worker failure" cause.toString "first worker failed"
  expect "first worker got its grant" failed.claimant 1
  let some (_, Controller.Recoverable.Result.resolutionAttempted stale _ (.ok .stale)) := results[1]?
    | throw (IO.userError "expected the second worker's predecessor to be fenced")
  expect "second worker got the original assignment before its replacement" stale.assignment 0
  let some (_, Controller.Recoverable.Result.resolutionAttempted committed "replacement" (.ok .committed)) :=
    results[2]?
    | throw (IO.userError "expected the third worker to commit with current evidence")
  expect "third worker looked up the replacement" committed.operation 2
  let some (_, Controller.Recoverable.Result.noDispatch) := results[3]?
    | throw (IO.userError "expected no dispatch for the already completed generation")
  expect "work failure leaves its generation pending" (← store.read first) .pending
  expect "stale authority leaves its generation pending" (← store.read second) .pending
  expect "unrelated worker publishes successfully" (← store.read third) (.terminal .succeeded)

  let phase (key : Key) : Option (Hydra.Protocol.Reconciliation.Phase UInt64 UInt64 String) :=
    (Controller.ReconciliationTrace.normalize observation.observations key).map (·.phase)
  let some (.resolved staleKey _ .succeeded .stale) := phase second
    | throw (IO.userError "expected the observed stale resolution path")
  expect "stale path generation" staleKey second
  let some (.resolved committedKey _ .succeeded .committed) := phase third
    | throw (IO.userError "expected the observed committed resolution path")
  expect "committed path generation" committedKey third
  let some (.noDispatch missingKey) := phase finished
    | throw (IO.userError "expected the observed missing dispatch path")
  expect "missing dispatch path generation" missingKey finished

  let failedDiscovery : DispatchDiscovery := ⟨throw (IO.userError "inventory unavailable")⟩
  let .error .invalidConcurrency ← Controller.Reconcile.run failedDiscovery store 0 work accept
    | throw (IO.userError "zero concurrency should be rejected before reading inventory")
  let .error (.discoveryFailed unavailable) ← Controller.Reconcile.run failedDiscovery store 2 work accept
    | throw (IO.userError "expected inventory failure to be reported")
  expect "inventory error is preserved" unavailable.toString "inventory unavailable"
  let emptyObservation ← Controller.ReconciliationTrace.run ⟨pure #[]⟩ store 2 work accept
  let .ok empty := emptyObservation.result
    | throw (IO.userError "empty inventory should succeed")
  expect "empty inventory has no outcomes" empty.size 0
  let scopePhase : Option (Hydra.Protocol.Reconciliation.Phase UInt64 UInt64 String) :=
    (Controller.ReconciliationTrace.normalizeScope emptyObservation.observations).map (·.phase)
  let some (.listed []) := scopePhase
    | throw (IO.userError "expected the observed successful empty inventory path")
  expect "failed or empty discovery performs no dispatch lookup" (← polls.atomically get) seen

#eval checkReconciliation

namespace PlacementFixture

open Hydra.Scheduler.Placement

private abbrev Proposal := Reservation.Proposal Nat Bool
private abbrev BatchItem := WorkItem Nat Nat Bool

private def initial : Reservation.State Nat Unit := ⟨∅, ()⟩
private def limit (_ : Unit) (_ : Bool) : Nat := 1
private def charge (_ : Unit) (allocation : Nat) (slot : Bool) : Nat :=
  if (allocation % 2 == 0) == slot then 1 else 0
private def authorized (_ : Reservation.State Nat Unit) (_ : Proposal) : Prop := True
private def eligible (_ : Reservation.State Nat Unit) (proposal : Proposal) : Prop :=
  proposal.claim = true

private instance : DecidableRel authorized := fun _ _ => isTrue trivial
private instance : DecidableRel eligible := fun _ proposal =>
  inferInstanceAs (Decidable (proposal.claim = true))

private def proposal (allocation : Nat) (compatible : Bool := true) : Proposal :=
  ⟨compatible, [allocation]⟩

private def selected (items : List BatchItem) : List (Nat × List Nat) :=
  (plan limit charge authorized eligible initial items).choices.map fun (work, choice) =>
    (work, choice.allocations)

private def valid (items : List BatchItem) (choices : List (Nat × Proposal)) : Bool :=
  (validate limit charge authorized eligible initial items choices).isSome

private def checkPlacement : IO Unit := do
  let first : BatchItem := ⟨0, [proposal 0]⟩
  let sameSlot : BatchItem := ⟨1, [proposal 2]⟩
  let otherSlot : BatchItem := ⟨1, [proposal 1]⟩
  expect "first independently fits" (selected [first]) [(0, [0])]
  expect "second independently fits" (selected [sameSlot]) [(1, [2])]
  expect "shared slot prevents both selections" (selected [first, sameSlot]) [(0, [0])]
  expect "external overload fails validation"
    (valid [first, sameSlot] [(0, proposal 0), (1, proposal 2)]) false
  expect "disjoint slots both fit" (selected [first, otherSlot]) [(0, [0]), (1, [1])]
  let alternatives : BatchItem := ⟨1, [proposal 1 false, proposal 2, proposal 3]⟩
  expect "skip incompatible and overloaded alternatives"
    (selected [first, alternatives]) [(0, [0]), (1, [3])]
  expect "incompatible external alternative fails validation"
    (valid [first, alternatives] [(0, proposal 0), (1, proposal 1 false)]) false
  let repeated : BatchItem := ⟨0, [proposal 1]⟩
  expect "one placement per work identity" (selected [first, repeated]) [(0, [0])]
  expect "external duplicate work fails validation despite disjoint slots"
    (valid [first, repeated] [(0, proposal 0), (0, proposal 1)]) false
  let flexible : BatchItem := ⟨0, [proposal 0, proposal 1]⟩
  expect "greedy placement can block a later constrained work item"
    (selected [flexible, sameSlot]) [(0, [0])]
  expect "external non-greedy placement passes validation"
    (valid [flexible, sameSlot] [(0, proposal 1), (1, proposal 2)]) true
  expect "unlisted external alternative fails validation"
    (valid [first, sameSlot] [(0, proposal 1)]) false

#eval checkPlacement

private inductive Metric where
  | cpu
  | memory
  deriving DecidableEq

private abbrev TimedResource := Metric × Fin 5
private abbrev TimedAllocation := Nat × Fin 2
private abbrev TimedProposal := Reservation.Proposal TimedAllocation Unit

private instance : Fintype TimedResource :=
  Fintype.ofList ((List.finRange 5).flatMap fun slot => [(.cpu, slot), (.memory, slot)]) (by
    rintro ⟨metric, slot⟩
    refine List.mem_flatMap.mpr ⟨slot, List.mem_finRange slot, ?_⟩
    cases metric <;> simp)

private def timedLimit (_ : Unit) (resource : TimedResource) : Nat :=
  match resource.1 with
  | .cpu => 4
  | .memory => 6

-- Each forecast has three modest intervals followed by one parallel burst.
-- Feasibility applies to the supplied profile. Real execution must respect
-- the corresponding resource bounds for it to apply to actual consumption.
private def timedCharge (_ : Unit) (allocation : TimedAllocation) (resource : TimedResource) :
    Nat :=
  let start := allocation.2.val
  let slot := resource.2.val
  if slot < start ∨ start + 4 ≤ slot then 0
  else if slot < start + 3 then
    match resource.1 with
    | .cpu => 1
    | .memory => 2
  else
    match resource.1 with
    | .cpu => 3
    | .memory => 4

private def timedAllowed (_ : Reservation.State TimedAllocation Unit) (_ : TimedProposal) :
    Prop := True

private instance : DecidableRel timedAllowed := fun _ _ => isTrue trivial

private def checkTimedPlacement : IO Unit := do
  let initial : Reservation.State TimedAllocation Unit := ⟨∅, ()⟩
  let first : TimedProposal := ⟨(), [(0, 0)]⟩
  let secondEarly : TimedProposal := ⟨(), [(1, 0)]⟩
  let secondLate : TimedProposal := ⟨(), [(1, 1)]⟩
  let items : List (WorkItem Nat TimedAllocation Unit) :=
    [⟨0, [first]⟩, ⟨1, [secondEarly, secondLate]⟩]
  let concurrent : Finset TimedAllocation := {(0, 0), (1, 0)}
  expect "coincident bursts exceed CPU capacity at slot three"
    (Capacity.load (timedCharge ()) concurrent (.cpu, 3)) 6
  expect "coincident bursts exceed memory capacity at slot three"
    (Capacity.load (timedCharge ()) concurrent (.memory, 3)) 8
  let check := validate timedLimit timedCharge timedAllowed timedAllowed initial items
  expect "coincident burst placements are rejected"
    (check [(0, first), (1, secondEarly)]).isSome false
  expect "staggered burst placements are validated"
    (check [(0, first), (1, secondLate)]).isSome true
  let planned := plan timedLimit timedCharge timedAllowed timedAllowed initial items
  expect "the planner chooses one later start to avoid colliding bursts"
    (planned.choices.map fun (_, placement) => placement.allocations) [[(0, 0)], [(1, 1)]]

#eval checkTimedPlacement

end PlacementFixture

end HydraLeanTest
