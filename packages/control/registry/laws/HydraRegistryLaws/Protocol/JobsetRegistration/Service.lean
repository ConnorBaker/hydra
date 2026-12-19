module

public import HydraRegistryLaws.Protocol.JobsetRegistration
public import HydraSessions.AuthorityCall
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraSessions.AuthorityCall
import Mathlib.Logic.Function.Basic

/-!
# Delivered jobset registration

The registry supplies the service reply to each submitted command.
At one logical registry the address includes the scope and trigger. Both
messages identify the current candidate, even when a retry recovers a
different binding. This correlation is logical. Routing, wire fidelity,
durable commit and the allocator's freshness and order remain external.
-/

namespace Hydra.Protocol.JobsetRegistration.Service

open Hydra.Controller.JobsetRunRegistry (Registration Run)
open AuthorityCall (endpointLts initial Value)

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
    endpointLts.MTr (initial (fun q answer => (perform before q).1 = answer) cmd old) events final ∧
    (∀ r, final.net r = .nil) ∧ final.store .client () = .response cmd reply

/-- The observed registration and the separately computed successor history
have exactly the four cases allowed by the registration rules. -/
public theorem exchange_iff (before : Registry) (cmd : Input) (reply : Reply) (after : Registry) :
    Delivered before cmd reply ∧ (perform before cmd).2 = after ↔ Outcome before cmd reply after := by
  have exactReply : Delivered before cmd reply ↔ (perform before cmd).1 = reply := by
    constructor
    · intro delivered
      obtain ⟨_, _, run, done, heard⟩ := delivered (.request cmd)
      have stored := (AuthorityCall.completed_trace (perform := perform) run done).2.1
      exact (Value.response.inj (stored.symm.trans heard)).2
    · rintro rfl old
      obtain ⟨final, run, heard, done⟩ := AuthorityCall.exchange_trace (perform := perform) before cmd old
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

/-- Once this scoped trigger is bound, any delivered retry recovers
that run or reports a submission conflict. Only this entry must survive
changes while disconnected. Each trace fixes its full command, but
a new trace can propose a different candidate for the same trigger. -/
public theorem retry_after_cut {before after : Registry} {cmd : Input}
    {run : Run Request Binding Attempt} {advance : Registry → Registry → Prop}
    {start : AuthorityCall.Connection perform cmd} {events} {reply : Reply}
    (stored : before.history cmd.call.address = some run)
    (keep : ∀ a b, advance a b → a.history cmd.call.address = some run →
      b.history cmd.call.address = some run)
    (trace : (AuthorityCall.network perform cmd advance).MTr
      (before, start) events (after, .answered reply))
    (fresh : start = .ready ∨ start = .uncertain) :
    after.history cmd.call.address = some run ∧
      reply = (if run.request = cmd.call.submission then .replayed run else .conflict) ∧
      Delivered after cmd reply ∧ (perform after cmd).2 = after := by
  obtain ⟨prior, path, last⟩ := AuthorityCall.delivered_at trace fresh
  have retained : prior.history cmd.call.address = some run := by
    clear last
    induction path with
    | refl => exact stored
    | tail _ move ih =>
      rcases move with rfl | change
      · by_cases same : run.request = cmd.call.submission <;> simp [perform, Authority.perform, ih, same]
      · exact keep _ _ change ih
  by_cases same : run.request = cmd.call.submission
  · simp [perform, Authority.perform, retained, same] at last
    obtain ⟨rfl, rfl⟩ := last
    exact ⟨retained, by simp [same], (exchange_iff ..).mpr (.replayed run retained same)⟩
  · simp [perform, Authority.perform, retained, same] at last
    obtain ⟨rfl, rfl⟩ := last
    exact ⟨retained, by simp [same], (exchange_iff ..).mpr (.conflict run retained same)⟩

/-- An exact retry can allocate twice when replacement forgets the
committed run. The connection cuts after the first acceptance. -/
public theorem forgotten_registration :
    ∃ (before recorded after : State Unit Unit Unit Bool) (cmd : Command Unit Unit Unit),
      perform before cmd = (.accepted ⟨(), (), false⟩, recorded) ∧
      recorded.history cmd.call.address = some ⟨(), (), false⟩ ∧
      let lts := AuthorityCall.network perform cmd (fun _ _ => True)
      let answer : Registration Unit Unit Bool := .accepted ⟨(), (), true⟩
      lts.MTr (before, .ready) [some (.call cmd), none, some (.cut cmd)] (recorded, .uncertain) ∧
      lts.MTr (recorded, .uncertain) [none, some (.call cmd), none, some (.response cmd answer)]
        (after, .answered answer) := by
  let empty (n : Bool) : State Unit Unit Unit Bool := ⟨fun _ => none, fun _ _ => some n⟩
  let cmd : Command Unit Unit Unit := ⟨⟨(), ()⟩, ()⟩
  let saved (n : Bool) := (perform (empty n) cmd).2
  let answer (n : Bool) : Registration Unit Unit Bool := .accepted ⟨(), (), n⟩
  have step (n : Bool) : perform (empty n) cmd = (answer n, saved n) := rfl
  refine ⟨empty false, saved false, saved true, cmd, rfl, rfl, ?_, ?_⟩
  · exact .stepL (.send _) (.stepL (.apply (step false))
      (.stepL (.cutAfter _ _ ⟨_, _, step false⟩) .refl))
  · exact .stepL (.disconnected (after := empty true) trivial) (.stepL (.retry _)
      (.stepL (.apply (step true)) (.stepL (.deliver _ _ ⟨_, _, step true⟩) .refl)))

end Hydra.Protocol.JobsetRegistration.Service
