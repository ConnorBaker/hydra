module

public import HydraWeb.Jobsets.Sharded
public import HydraWebGatewayLaws.Jobsets.GatewayObservation
public import HydraEvaluationLaws.ShardAuthority.Replacement
public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
import all HydraEvaluation.ShardAuthority.Replacement
import all HydraWeb.Jobsets.Sharded

namespace Hydra.Web.Jobsets.Sharded

open Hydra.Evaluator Hydra.Evaluator.Journal
open Hydra.Controller.ShardAuthority
open Hydra.Controller.JobsetRunRegistry
open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory
open DurableService

local notation "Command" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The checked web child uses the initial replacement slot, leaving zero
for the parent. Its wire number agrees with the previous natural conversion. -/
public theorem initial_slot (receipt : DurableReceipt) (geometry : ShardPlanner.Geometry)
    (chunk : Fin geometry.count) :
    let child := producerAttempt receipt geometry chunk
    Replacement.attempt receipt.attempt chunk 0 = some child ∧
      child = ⟨receipt.attempt.invocation, (chunk.val + 1).toUInt64⟩ ∧
      child.number.toNat = chunk.val + 1 ∧ child.number ≠ 0 := by
  have fits : chunk.val + 1 < UInt64.size :=
    lt_trans (lt_of_le_of_lt chunk.isLt geometry.fitsUInt32) (by decide : UInt32.size < UInt64.size)
  have number : (producerAttempt receipt geometry chunk).number.toNat = chunk.val + 1 :=
    UInt64.toNat_ofNatLT
  refine ⟨?_, ?_, number, ?_⟩
  · simp [Replacement.attempt, Replacement.initial_attemptNumber, fits, producerAttempt]
  · simp [producerAttempt, UInt64.ofNatLT_eq_ofNat, Nat.toUInt64_eq]
  · intro zero
    rw [zero] at number
    simp at number

variable {a : Allocation} {history : List Command} {scope : Scope} {token : String}
    {run : Run ByteArray ByteArray} {receipt : DurableReceipt}

/-- A shared web child key identifies its owner, encoded registry address,
immutable run and chunk index. Equal indices alone say nothing about the plan.
Each owner must have one ordered history under the common range assignment. -/
public theorem same_child {b : Allocation} {later : List Command} {scope' : Scope} {token' : String}
    {run' : Run ByteArray ByteArray} {receipt' : DurableReceipt}
    {left right : ShardPlanner.Geometry} {i : Fin left.count} {j : Fin right.count}
    {ranges : Array InvocationRange} {owner other : String}
    (reserved : Allocation.reserve owner ranges = .ok a)
    (reserved' : Allocation.reserve other ranges = .ok b)
    (lineage : owner = other → history <+: later ∨ later <+: history)
    (one : (recover a history).history (scopeBytes scope, token.toUTF8) = some run)
    (two : (recover b later).history (scopeBytes scope', token'.toUTF8) = some run')
    (decoded : Decodes scope token run receipt)
    (decoded' : Decodes scope' token' run' receipt')
    (equal : producerAttempt receipt left i = producerAttempt receipt' right j) :
    owner = other ∧ scopeBytes scope = scopeBytes scope' ∧ token = token' ∧ run = run' ∧ i.val = j.val := by
  have invocation : run.attempt.invocation = run'.attempt.invocation := by
    rw [← decoded.attempt, ← decoded'.attempt]
    have same := congrArg Attempt.invocation equal
    exact same
  obtain ⟨same, address, registration⟩ := same_invocation reserved reserved' lineage one two invocation
  obtain ⟨scopes, tokens⟩ := Prod.mk.inj address
  have matching : token = token' := by
    cases token
    cases token'
    cases tokens
    rfl
  have slot := (initial_slot receipt left i).2.2.1
  rw [equal, (initial_slot receipt' right j).2.2.1] at slot
  exact ⟨same, scopes, matching, registration, Nat.succ.inj slot.symm⟩

/-- A new service reading a protected registration replays the original
receipt, including the plan, operation and logical attempt. No current resolver
or launch observation enters the successful lookup branch. -/
public theorem recover_registration
    {service replacement : DurableService} {registry next : Registry ByteArray ByteArray ByteArray ByteArray}
    {s t u v : Token} {force replayed : Bool}
    {before after : Hydra.AuthorityPromotion.State Command} {epoch : Nat} {view : List Command}
    (valid : ¬ token.trimAscii.isEmpty = true)
    (uses : service.Uses registry)
    (accepted : service.register scope token force s = .ok (.accepted receipt replayed) t)
    (stored : ∀ run, Recorded service registry scope token force replayed run s t →
      (recover a history).history (scopeBytes scope, token.toUTF8) = some run)
    (protectedCalls : history <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch view)
    (attached : replacement.Uses next)
    (lookup : next.lookup (scopeBytes scope) token.toUTF8 u =
      .ok ((recover a view).history (scopeBytes scope, token.toUTF8)) v) :
    replacement.register scope token force u = .ok (.accepted receipt true) v := by
  obtain ⟨run, recorded, decoded⟩ := register_recorded uses accepted
  have visible := (protected_retry (stored run recorded) protectedCalls steps served run.binding).1
  rw [visible] at lookup
  exact register_retained valid (retained_of_lookup attached lookup recorded.1 decoded)

end Hydra.Web.Jobsets.Sharded
