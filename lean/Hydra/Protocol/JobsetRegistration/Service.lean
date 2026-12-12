module

public import Hydra.Protocol.JobsetRegistration
public import Hydra.Protocol.ShardDelegation
import all Hydra.Protocol.JobsetRegistration
import Mathlib.Logic.Function.Basic

/-!
# Delivered jobset registration

The caller and registry use the worker and parent projections, respectively.
At one logical registry the address includes the scope and trigger. Both
messages identify the current candidate, even when a retry recovers a
different binding. This correlation is logical. Routing, wire fidelity,
durable commit and the allocator's freshness and order remain external.
-/

namespace Hydra.Protocol.JobsetRegistration.Service

open Hydra.Controller.JobsetRunRegistry (Registration Run)
open ShardDelegation (endpointLts initial Value)

/-- All inputs of a single Register invocation at the chosen registry. -/
public structure Command (Address Request Binding : Type) where
  /-- The occurrence and submission retained across retries. -/
  call : Call Address Request
  /-- The proposed binding on this invocation only. -/
  candidate : Binding

/-- The registry chooses the attempt for a fresh occurrence. -/
public structure State (Address Request Binding Attempt : Type) where
  /-- Previously accepted runs, indexed by scoped trigger. -/
  history : Address → Option (Run Request Binding Attempt)
  /-- No attempt is returned when allocation is exhausted. -/
  allocate : (Address → Option (Run Request Binding Attempt)) → Call Address Request → Option Attempt

variable {Address Request Binding Attempt : Type}
local notation "Registry" => State Address Request Binding Attempt
local notation "Input" => Command Address Request Binding
local notation "Reply" => Registration Request Binding Attempt

variable [DecidableEq Address]

/-- The four observations and their precise effects on the registry. -/
public inductive Outcome (before : Registry) (cmd : Input) : Reply → Registry → Prop where
  /-- Only a new occurrence can bind this invocation's candidate. -/
  | accepted (attempt : Attempt) (absent : before.history cmd.call.address = none)
      (fresh : before.allocate before.history cmd.call = some attempt) :
      Outcome before cmd (.accepted ⟨cmd.call.submission, cmd.candidate, attempt⟩)
        { before with history :=
            Function.update before.history cmd.call.address (some ⟨cmd.call.submission, cmd.candidate, attempt⟩) }
  /-- An exact retry returns the complete original run. -/
  | replayed (run : Run Request Binding Attempt) (stored : before.history cmd.call.address = some run)
      (same : run.request = cmd.call.submission) : Outcome before cmd (.replayed run) before
  /-- The trigger has already been taken by another submission. -/
  | conflict (run : Run Request Binding Attempt) (stored : before.history cmd.call.address = some run)
      (different : run.request ≠ cmd.call.submission) : Outcome before cmd .conflict before
  /-- No occurrence was recorded and no attempt was available. -/
  | exhausted (absent : before.history cmd.call.address = none)
      (empty : before.allocate before.history cmd.call = none) : Outcome before cmd .exhausted before

variable [DecidableEq Request]

/-- Specialize registration to a candidate supplied in the incoming command. -/
public def perform (before : Registry) (cmd : Input) : Reply × Registry :=
  let authority : Authority Address Request Binding Attempt :=
    ⟨before.history, fun rows call => (before.allocate rows call).map (cmd.candidate, ·)⟩
  let (reply, after) := authority.perform cmd.call
  (reply, { before with history := after.history })

/-- A terminated exchange with this observation, independent of the
registry's initial message cell. The endpoint stores contain no history. -/
public def Delivered (before : Registry) (cmd : Input) (reply : Reply) : Prop :=
  ∀ old : Value Input Reply, ∃ events final,
    (endpointLts perform before).MTr (initial cmd old) events final ∧
    (∀ r, final.net r = .nil) ∧ final.store .worker () = .response cmd reply

/-- The observed registration and the separately computed successor history
have exactly the four cases allowed by the registration rules. -/
public theorem exchange_iff (before : Registry) (cmd : Input) (reply : Reply) (after : Registry) :
    Delivered before cmd reply ∧ (perform before cmd).2 = after ↔ Outcome before cmd reply after := by
  have exactReply : Delivered before cmd reply ↔ (perform before cmd).1 = reply := by
    constructor
    · intro delivered
      obtain ⟨_, _, run, done, heard⟩ := delivered (.request cmd)
      have stored := (ShardDelegation.completed_trace run done).2.1
      exact (Value.response.inj (stored.symm.trans heard)).2
    · rintro rfl old
      obtain ⟨final, run, heard, done⟩ := ShardDelegation.exchange_trace (perform := perform) before cmd old
      exact ⟨_, final, run, done, heard⟩
  rw [exactReply]
  suffices perform before cmd = (reply, after) ↔ Outcome before cmd reply after by
    rwa [Prod.ext_iff] at this
  constructor
  · rintro eq
    unfold perform Authority.perform at eq
    simp only at eq
    split at eq
    · rename_i run stored
      split at eq
      · cases eq; exact .replayed run stored ‹_›
      · cases eq; exact .conflict run stored ‹_›
    · rename_i absent
      cases fresh : before.allocate before.history cmd.call with
      | none => simp [fresh] at eq; obtain ⟨rfl, rfl⟩ := eq; exact .exhausted absent fresh
      | some a => simp [fresh] at eq; obtain ⟨rfl, rfl⟩ := eq; exact .accepted a absent fresh
  · intro outcome
    cases outcome with
    | accepted _ h a | replayed _ h a | conflict _ h a | exhausted h a =>
      simp [perform, Authority.perform, h, a]

end Hydra.Protocol.JobsetRegistration.Service
