module

public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
public import HydraQueueLaws.Registry.ReportMaterialization.Recovery
import all HydraQueueLaws.Registry.ReportMaterialization.Recovery
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraAuthority.AuthorityPromotion
import all HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
import all HydraRegistryLaws.Protocol.JobsetRegistration.Service
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraRegistryLaws.Execution.RealizationRegistration

/-!
# From a scoped registration to a selected realization

A trigger binds a run. Each selected output is registered separately under
that parent attempt, even when a replacement produced the report. An intent
must already carry the attributed ordinal and evidence. Neither a trigger
receipt nor a realization key asserts that work has started.
-/

namespace Hydra.Protocol.JobsetRegistration.Realization

open Hydra.Controller.JobsetRunRegistry (Allocation InvocationRange Run)
open Hydra.Controller.ReportMaterialization.Runtime (history hidden_receipt)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Completion (Key)
open Hydra.Realization.Registration (Origin State)
open Hydra.Protocol.ReportMaterialization (Obligation recorded)
open AllocationHistory (recover register)

variable {Scope Trigger Request Binding Selection Evidence : Type}
  [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request]
local notation "Input" => Service.Command (Scope × Trigger) Request Binding
local notation "Item" => Obligation (List String) Selection Evidence
local notation "Table" => State Attempt (List String) Selection Evidence

/-- The two retained bindings for a selected output. The parent belongs to
the original trigger. The evidence may identify a different producer. -/
public structure Receipt (a : Allocation) (log : List Input) (table : Table)
    (address : Scope × Trigger) (run : Run Request Binding) (item : Item) (key : Key) : Prop where
  /-- The occurrence with its immutable submission and input binding. -/
  registered : (recover a log).history address = some run
  /-- The realization belongs to this registration's logical attempt. -/
  parent : item.origin.attempt = run.attempt
  /-- The completion generation records this exact ordinal and evidence. -/
  selected : recorded table item key

variable {a : Allocation} {log : List (Service.Command (Scope × Trigger) Request Binding)}
  {table : State Attempt (List String) Selection Evidence}
  {address : Scope × Trigger} {run : Run Request Binding} {item : Obligation (List String) Selection Evidence} {key : Key}

/-- One completion generation identifies the issuing authority, scoped
trigger, run and exact selection. Cuts from the same owner must come from
one history. Separate owners share the checked assignment of ranges. -/
public theorem Receipt.same_key
    {ranges : Array InvocationRange} {owner other : String}
    {b : Allocation} {later : List Input} {second : Scope × Trigger}
    {r : Run Request Binding} {j : Item}
    (first : Receipt a log table address run item key)
    (next : Receipt b later table second r j key)
    (valid : table.Valid)
    (left : Allocation.reserve owner ranges = .ok a)
    (right : Allocation.reserve other ranges = .ok b)
    (lineage : owner = other → log <+: later ∨ later <+: log) :
    owner = other ∧ address = second ∧ run = r ∧ item = j := by
  have origin := valid.2 item.origin j.origin _ _ first.selected next.selected rfl
  have parent := first.parent.symm.trans ((congrArg Origin.attempt origin).trans next.parent)
  obtain ⟨same, addr, sameRun⟩ := AllocationHistory.same_invocation left right lineage
    first.registered next.registered (congrArg Attempt.invocation parent)
  refine ⟨same, addr, sameRun, ?_⟩
  have bound := first.selected
  have bound' := next.selected
  unfold recorded at bound bound'
  rw [origin, bound'] at bound
  have equal := Option.some.inj bound
  cases item
  cases j
  simp only [Hydra.Realization.Registration.Binding.mk.injEq] at equal
  simp only [Hydra.Realization.Registration.Intent.mk.injEq]
  exact ⟨origin, equal.1.symm, equal.2.1.symm⟩

variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

/-- A protected registration fixes the parent and original inputs even when
the candidate changes. A committed selection can lose its reply and survive
intervening registrations. A changed request at the same address conflicts
before consulting the allocator. -/
public theorem recover_selection
    {before after : AuthorityPromotion.State Input} {epoch : Nat} {view : List Input}
    {next : Table} {limit : Nat}
    (stored : (recover a log).history address = some run)
    (protectedCalls : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch view)
    (parent : item.origin.attempt = run.attempt)
    (positive : table.ensure limit item = (.registered key, next))
    (later : List (Nat × Item)) (candidate : Binding) (upper : Nat) :
    let writer := recover a after.writer.observation
    let current := history next later
    Receipt a view current address run item key ∧
      register a writer ⟨⟨address, run.request⟩, candidate⟩ = (.replayed run, writer) ∧
      current.ensure upper item = (.registered key, current) ∧
      ∀ changed, run.request ≠ changed →
        register a writer ⟨⟨address, changed⟩, candidate⟩ = (.conflict, writer) := by
  obtain ⟨visible, retry⟩ := AllocationHistory.protected_retry stored protectedCalls steps served candidate
  have hidden := (hidden_receipt (initial := table) [] positive later).2
  refine ⟨⟨visible, parent, hidden⟩, retry, State.ensure_replay _ _ _ _ hidden, ?_⟩
  intro changed different
  have active := AllocationHistory.persists served.2.2 visible
  simp [register, Service.perform, Authority.perform, AllocationHistory.registry, active, different]

end Hydra.Protocol.JobsetRegistration.Realization
