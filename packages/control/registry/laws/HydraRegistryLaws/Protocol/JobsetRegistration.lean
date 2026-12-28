module

public import HydraRegistryApi.JobsetRunRegistry
public import HydraSemantics.WithReceipts
public import HydraSessions.AuthorityCall
public import HydraEvaluationLaws.Protocol.EvaluationPrelaunch
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraRegistry.JobsetRunRegistry.Allocation
import all HydraAuthority.AuthorityPromotion
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraSessions.AuthorityCall
import Mathlib.Logic.Function.Basic

/-! Registration observes a logical request and its original allocated run.
The serving authority can move or resolve different launch inputs on retry.
The protected history determines which binding a replay observes. -/

namespace Hydra.Protocol.JobsetRegistration
open Cslib
open Hydra.Controller.JobsetRunRegistry (Allocation Assignment InvocationRange Registration Run)

/-- A trigger occurrence in the caller's logical registration scope. -/
public structure Call (Address Request : Type) where
  /-- The address includes the scope and caller's occurrence identity. -/
  address : Address
  /-- The exact submission for that occurrence. -/
  submission : Request

/-- The durable occurrences and the allocation policy serving them. -/
public structure Authority (Address Request Binding Attempt : Type) where
  /-- The retained binding for every accepted occurrence. -/
  history : Address → Option (Run Request Binding Attempt)
  /-- Resolve a new binding and fresh attempt against the retained history.
  The allocator's freshness and ordering constraints belong to its registry. -/
  allocate : (Address → Option (Run Request Binding Attempt)) → Call Address Request → Option (Binding × Attempt)

section
variable {Address Request Binding Attempt : Type} [DecidableEq Address] [DecidableEq Request]

/-- Interpret one registration effect at the logical authority. The retained
submission is compared before consulting the allocator. -/
public def Authority.perform (authority : Authority Address Request Binding Attempt) (call : Call Address Request) :
    Registration Request Binding Attempt × Authority Address Request Binding Attempt :=
  match authority.history call.address with
  | some run => if run.request = call.submission then (.replayed run, authority) else (.conflict, authority)
  | none => match authority.allocate authority.history call with
    | some (binding, attempt) =>
      let run : Run Request Binding Attempt := ⟨call.submission, binding, attempt⟩
      (.accepted run, { authority with history := Function.update authority.history call.address (some run) })
    | none => (.exhausted, authority)

/-- A replacement continues serving the exact protected registration history.
It can already know additional registrations and use a different allocator. -/
public def Preserves (before after : Authority Address Request Binding Attempt) : Prop :=
  ∀ address run, before.history address = some run → after.history address = some run

/-- An exact retry recovers the original run before considering new inputs. -/
public theorem Authority.replays {authority : Authority Address Request Binding Attempt} {call : Call Address Request}
    {run : Run Request Binding Attempt} (recorded : authority.history call.address = some run)
    (exactSubmission : run.request = call.submission) : authority.perform call = (.replayed run, authority) := by
  simp [Authority.perform, recorded, exactSubmission]

/-- After first registration, a cut and replacement can recover exactly the
same run, even if the new resolver would propose a different binding. The
successful retry changes neither the run nor the replacement's history. -/
public theorem lost_reply_replayed (before after : Authority Address Request Binding Attempt) (call : Call Address Request)
    (binding : Binding) (attempt : Attempt) (unrecorded : before.history call.address = none)
    (allocated : before.allocate before.history call = some (binding, attempt))
    (covered : Preserves (before.perform call).2 after) :
    let run : Run Request Binding Attempt := ⟨call.submission, binding, attempt⟩
    after.perform call = (.replayed run, after) ∧
      ∃ events : List (Option (AuthorityCall.Event (Call Address Request) (fun _ => Registration Request Binding Attempt))),
        events.filterMap id = [.call call, .cut call, .call call, .response call (.replayed run)] ∧
        (AuthorityCall.network Authority.perform call Preserves).MTr
          (before, .ready) events (after, .answered (.replayed run)) := by
  let run : Run Request Binding Attempt := ⟨call.submission, binding, attempt⟩
  let recorded := { before with history := Function.update before.history call.address (some run) }
  have first : before.perform call = (.accepted run, recorded) := by simp [Authority.perform, unrecorded, allocated, run, recorded]
  have replayed := Authority.replays (covered call.address run (by simp [first, recorded])) rfl
  exact ⟨replayed, AuthorityCall.recovered_reply_trace (request := call) before recorded after
    (Registration.accepted run) (Registration.replayed run) first (by simpa [first] using covered) replayed⟩
end

namespace Service
/-!
# Delivered jobset registration

The registry supplies the service reply to each submitted command.
At one logical registry the address includes the scope and trigger. Both
messages identify the current candidate, even when a retry recovers a
different binding. This correlation is logical. Routing, wire fidelity,
durable commit and the allocator's freshness and order remain external.
-/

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

section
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
  AuthorityCall.Delivered (fun q answer => (perform before q).1 = answer) cmd reply

/-- The observed registration and the separately computed successor history
have exactly the four cases allowed by the registration rules. -/
public theorem exchange_iff (before : Registry) (cmd : Input) (reply : Reply) (after : Registry) :
    Delivered before cmd reply ∧ (perform before cmd).2 = after ↔ Outcome before cmd reply after := by
  have exactReply : Delivered before cmd reply ↔ (perform before cmd).1 = reply :=
    AuthorityCall.delivered_iff
  suffices perform before cmd = (reply, after) ↔ Outcome before cmd reply after by simpa [Prod.ext_iff, exactReply]
  refine ⟨fun eq => ?_, fun o => by cases o <;> simp [perform, Authority.perform, *]⟩
  unfold perform Authority.perform at eq
  cases stored : before.history cmd.call.address with
  | some run =>
    by_cases same : run.request = cmd.call.submission <;> simp [stored, same] at eq <;> obtain ⟨rfl, rfl⟩ := eq
    exacts [.replayed run stored same, .conflict run stored same]
  | none =>
    cases fresh : before.allocate before.history cmd.call <;> simp [stored, fresh] at eq <;> obtain ⟨rfl, rfl⟩ := eq
    exacts [.exhausted stored fresh, .accepted _ stored fresh]

end
end Service

namespace AllocationHistory

/-!
# Registration keys at a shared evaluation journal

A reserved owner uses one sequence for all its scopes. Reconstruct the
next free number from a serialized log of Register calls. Physical storage
can use the maximum committed invocation instead. The adapter must establish
the common assignment, exclusive history, commit order and protected cut
before exposing an invocation outside the registry. Allocation safety applies
to states recovered from an empty owner under that same assignment.
-/

open Hydra.Evaluator.Journal (Attempt)
open Hydra.ConcurrentGrants (Invocation)
open Hydra.Semantics.WithReceipts

section
variable {Scope Trigger Request Binding : Type}
local notation "Input" => Service.Command (Scope × Trigger) Request Binding
local notation "Reply" => Registration Request Binding
-- The immutable registrations and the owner's next free number, including
-- the position immediately after the final permitted number.
local notation "State" => BoundedAllocator.State (Scope × Trigger) (Run Request Binding)
/-- A new owner starts at its inclusive lower bound. -/
public def empty (a : Allocation) : State := BoundedAllocator.empty a.first
/-- A retained registration is checked before this allocator is consulted. -/
public def registry (a : Allocation) (s : State) : Service.State (Scope × Trigger) Request Binding Attempt :=
  ⟨s.history, fun _ _ => if s.next ≤ a.last then some ⟨s.next.toUInt64, 0⟩ else none⟩
variable [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request]
/-- Only a fresh acceptance consumes an invocation. -/
public def register (a : Allocation) (s : State) (cmd : Input) : Reply × State :=
  let (answer, after) := Service.perform (registry a s) cmd
  (answer, ⟨after.history, match answer with | .accepted _ => s.next + 1 | _ => s.next⟩)
/-- Interpret the retained calls of one owner in commit order. -/
public def recover (a : Allocation) (log : List Input) : State := log.foldl (fun s cmd => (register a s cmd).2) (empty a)
variable {a : Allocation} {s : BoundedAllocator.State (Scope × Trigger) (Run Request Binding)}
  {log : List (Service.Command (Scope × Trigger) Request Binding)}
/-- Checked invocation bounds for one allocation: positive lower bound, ordered
range, and signed 64-bit SQL ceiling. -/
public theorem Allocation.bounds (a : Allocation) : 0 < a.first ∧ a.first ≤ a.last ∧ a.last ≤ 9223372036854775807 := by
  obtain ⟨_, _, ok⟩ := a.checked; unfold Hydra.Controller.JobsetRunRegistry.checkedFields at ok
  split at ok <;> [contradiction; skip]; split at ok <;> [contradiction; skip]
  rename_i checked; split at ok <;> [contradiction; skip]
  rename_i found; obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
  simp only [Bool.not_eq_true', Bool.eq_false_iff, Array.all_eq_true, not_not] at checked
  have h1 := checked i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have eq := Except.ok.inj ok; simp only [Prod.mk.injEq] at eq
  exact ⟨eq.1 ▸ h1.1.1.2, eq.1 ▸ eq.2.1 ▸ h1.1.2, eq.2.1 ▸ h1.2⟩
public theorem signed_ceiling (a : Allocation) : a.last ≤ 9223372036854775807 := (Allocation.bounds a).2.2

private theorem exact_invocation {a : Allocation} {n : Nat} (room : n ≤ a.last) :
    n.toUInt64.toNat = n := by
  have := signed_ceiling a
  exact Nat.mod_eq_of_lt (by omega)

private theorem recover_append (a : Allocation) (log : List Input) (cmd : Input) :
    recover a (log ++ [cmd]) = (register a (recover a log) cmd).2 := by simp [recover, List.foldl_append]
private theorem register_some {a : Allocation} {s : State} {cmd : Input} {r} (h : s.history cmd.call.address = some r) :
    register a s cmd = (if r.request = cmd.call.submission then .replayed r else .conflict, s) := by
  by_cases eq : r.request = cmd.call.submission <;> simp [register, Service.perform, Authority.perform, registry, h, eq]
private theorem register_none_le {a : Allocation} {s : State} {cmd : Input}
    (h : s.history cmd.call.address = none) (sp : s.next ≤ a.last) :
    register a s cmd = let r := ⟨cmd.call.submission, cmd.candidate, ⟨s.next.toUInt64, 0⟩⟩;
      (.accepted r, ⟨Function.update s.history cmd.call.address (some r), s.next + 1⟩) := by
  simp [register, Service.perform, Authority.perform, registry, h, sp]
private theorem register_none_gt {a : Allocation} {s : State} {cmd : Input}
    (h : s.history cmd.call.address = none) (sp : a.last < s.next) :
    register a s cmd = (.exhausted, s) := by
  simp [register, Service.perform, Authority.perform, registry, h, Nat.not_le.mpr sp]

/-- The service and bounded allocation give the same reply and successor
cursor. A replay observes the original run, not this invocation's candidate. -/
public theorem register_eq_allocate (a : Allocation) (s : State) (cmd : Input) :
    register a s cmd =
      let (out, next) := BoundedAllocator.allocate s (a.last + 1) cmd.call.address Run.request
        cmd.call.submission (fun n _ => ⟨⟨cmd.call.submission, cmd.candidate, ⟨n.toUInt64, 0⟩⟩, rfl⟩)
      (match out with
       | .fresh r => .accepted r
       | .replay r => .replayed r
       | .conflict => .conflict
       | .rejected => .exhausted, next) := by
  cases h : s.history cmd.call.address with
  | some r =>
    by_cases eq : r.request = cmd.call.submission <;> simp [register_some h, BoundedAllocator.allocate, h, eq]
  | none =>
    by_cases sp : s.next ≤ a.last
    · rw [register_none_le h sp, BoundedAllocator.allocate_fresh h (Nat.lt_succ_iff.mpr sp)]
    · rw [register_none_gt h (Nat.lt_of_not_le sp), BoundedAllocator.allocate_exhausted h (mt Nat.lt_succ_iff.mp sp)]

private structure Valid (a : Allocation) (log : List Input) (s : State) : Prop where
  lower : a.first ≤ s.next
  previous : (s.next = a.first ∧ ∀ k, s.history k = none) ∨
    ∃ k r, s.history k = some r ∧ r.attempt.invocation.toNat + 1 = s.next
  known : ∀ k r, s.history k = some r → Service.Command.mk ⟨k, r.request⟩ r.binding ∈ log ∧
    r.attempt.invocation.toNat ∈ Set.Icc a.first a.last
  allocation : BoundedAllocator.Valid (fun r => r.attempt.invocation.toNat) s

private theorem valid (a : Allocation) (log : List Input) : Valid a log (recover a log) := by
  induction log using List.reverseRecOn with
  | nil =>
    exact ⟨Nat.le_refl _, .inl ⟨rfl, fun _ => rfl⟩, by simp [recover, empty, BoundedAllocator.empty],
      BoundedAllocator.valid_empty _ _ a.first⟩
  | append_singleton log cmd ih =>
    have unchanged : Valid a (log ++ [cmd]) (recover a log) :=
      ⟨ih.lower, ih.previous, fun k r h => ⟨List.mem_append_left _ (ih.known k r h).1, (ih.known k r h).2⟩, ih.allocation⟩
    rw [recover_append]
    have allocated : BoundedAllocator.Valid (fun r => r.attempt.invocation.toNat)
        (register a (recover a log) cmd).2 := by
      rw [register_eq_allocate]
      exact BoundedAllocator.allocate_preserves_valid (fun h => h)
        (fun _ room => exact_invocation (Nat.lt_succ_iff.mp room)) ih.allocation
    cases known : (recover a log).history cmd.call.address with
    | some r => simpa [register_some known] using unchanged
    | none =>
      by_cases space : (recover a log).next ≤ a.last
      case neg => simpa [register_none_gt known (Nat.lt_of_not_le space)] using unchanged
      have exactKey := exact_invocation space
      rw [register_none_le known space] at allocated ⊢
      refine ⟨Nat.le_succ_of_le ih.lower,
        .inr ⟨cmd.call.address, _, Function.update_self .., congrArg Nat.succ exactKey⟩, fun k r found => ?_, allocated⟩
      by_cases same : k = cmd.call.address
      · subst k; simp only [Function.update_self, Option.some.injEq] at found; subst r
        exact ⟨List.mem_append_right _ List.mem_cons_self, Set.mem_Icc.mpr (by simpa [exactKey] using And.intro ih.lower space)⟩
      · simp only [Function.update_of_ne same] at found
        exact unchanged.known k r found

/-- The next candidate is the lower bound on an empty registry and one above the max invocation otherwise. -/
public theorem next_number (a : Allocation) (log : List Input) :
    BoundedAllocator.Frontier (fun r => r.attempt.invocation.toNat) a.first (recover a log) := by
  have ok := valid a log
  exact ⟨ok.allocation.1, ok.previous⟩

/-- Reconstruct the exact cursor for a cut from all retained rows and their max invocation. -/
public theorem recover_iff (a : Allocation) (log : List Input) (s : State) :
    s = recover a log ↔ (∀ k, s.history k = (recover a log).history k) ∧
      BoundedAllocator.Frontier (fun r => r.attempt.invocation.toNat) a.first s :=
  BoundedAllocator.recover_iff _ _ _ s (next_number a log)

variable {address : Scope × Trigger} {run : Run Request Binding}
public theorem in_assignment (stored : (recover a log).history address = some run) :
    run.attempt.invocation.toNat ∈ Set.Icc a.first a.last := ((valid a log).known _ _ stored).2

/-- Distinct occurrences, even in different scopes, cannot share an invocation. -/
public theorem invocation_unique {other : Scope × Trigger} {second : Run Request Binding}
    (stored : (recover a log).history address = some run) (also : (recover a log).history other = some second)
    (same : run.attempt.invocation = second.attempt.invocation) : address = other :=
  (valid a log).allocation.2 _ _ _ _ stored also (congrArg UInt64.toNat same)

public theorem persists {later : List Input} (kept : log <+: later)
    (stored : (recover a log).history address = some run) : (recover a later).history address = some run := by
  obtain ⟨tail, rfl⟩ := kept
  induction tail using List.reverseRecOn with
  | nil => simpa using stored
  | append_singleton tail cmd ih =>
    rw [← List.append_assoc, recover_append]
    rw [register_eq_allocate]
    exact BoundedAllocator.allocate_preserves ih

public def AtReply (cmd : Input) (answer : Reply) (found : Option (Run Request Binding)) : Prop :=
  match answer with
  | .accepted r => found = some r ∧ r.request = cmd.call.submission ∧ r.binding = cmd.candidate
  | .replayed r => found = some r ∧ r.request = cmd.call.submission
  | .conflict => ∃ r, found = some r ∧ r.request ≠ cmd.call.submission
  | .exhausted => found = none
private theorem full (space : a.last < s.next) (cmd : Input) : (register a s cmd).2 = s := by
  cases h : s.history cmd.call.address with
  | some _ => simp [register_some h]
  | none => simp [register_none_gt h space]
public theorem after_register {later : List Input} {cmd : Input} (kept : log ++ [cmd] <+: later) :
    AtReply cmd (register a (recover a log) cmd).1 ((recover a later).history cmd.call.address) := by
  cases h : (recover a log).history cmd.call.address with
  | some r =>
    have found := persists kept (by rw [recover_append, register_some h]; exact h)
    by_cases same : r.request = cmd.call.submission <;> simp [AtReply, register_some h, same, found]
  | none =>
    by_cases space : (recover a log).next ≤ a.last
    · let r : Run Request Binding := ⟨cmd.call.submission, cmd.candidate, ⟨(recover a log).next.toUInt64, 0⟩⟩
      have found := persists kept (run := r) (address := cmd.call.address) (by rw [recover_append, register_none_le h space]; simp [r])
      simp [AtReply, register_none_le h space, found, r]
    · obtain ⟨tail, rfl⟩ := kept
      have unchanged : recover a (log ++ [cmd] ++ tail) = recover a log := by
        induction tail using List.reverseRecOn with
        | nil => rw [List.append_nil, recover_append, full (Nat.lt_of_not_le space)]
        | append_singleton tail c ih => rw [← List.append_assoc, recover_append, ih, full (Nat.lt_of_not_le space)]
      rw [unchanged]; simp [AtReply, register_none_gt h (Nat.lt_of_not_le space), h]
private theorem answer {i : Invocation Input Reply} {r : Reply} {n : Nat} {prior tail : List (Invocation Input Reply)}
    (agrees : ConcurrentGrants.Agrees (register a) s (prior ++ i :: tail)) (heard : i.reply = some (n, r)) :
    (register a ((prior.map Invocation.call).foldl (fun t c => (register a t c).2) s) i.call).1 = r := by
  induction prior generalizing s with
  | nil => rw [List.nil_append, ConcurrentGrants.Agrees] at agrees; exact agrees.1 (n, r) (by rw [heard]; rfl)
  | cons _ _ ih => rw [List.cons_append, ConcurrentGrants.Agrees] at agrees; exact ih agrees.2
private theorem register_accepted {a : Allocation} {s : State} {cmd : Input} {run : Run Request Binding}
    (h : (register a s cmd).1 = .accepted run) : run.request = cmd.call.submission ∧ run.binding = cmd.candidate := by
  cases k : s.history cmd.call.address with
  | some r => rw [register_some k] at h; split at h <;> cases h
  | none =>
    by_cases sp : s.next ≤ a.last
    · rw [register_none_le k sp] at h; simp at h; subst run; exact ⟨rfl, rfl⟩
    · rw [register_none_gt k (Nat.lt_of_not_le sp)] at h; cases h
public theorem returned_run {calls : List (Invocation Input Reply)} {i : Invocation Input Reply} {n : Nat} {reply : Reply}
    (explained : InvocationHistory.Explains (register a) (empty a) calls log) (called : i ∈ calls)
    (heard : i.reply = some (n, reply)) (success : reply = .accepted run ∨ reply = .replayed run) :
    (recover a log).history i.call.call.address = some run ∧
      run.request = i.call.call.submission ∧ (reply = .accepted run → run.binding = i.call.candidate) := by
  obtain ⟨order, schedule, agrees, rfl⟩ := explained
  obtain ⟨prior, tail, rfl⟩ := List.append_of_mem (schedule.occurrences.2.2 i called (by simp [heard]))
  have atReply := after_register (a := a) (cmd := i.call) (log := prior.map Invocation.call)
    (later := (prior ++ i :: tail).map Invocation.call) (by simp)
  rw [show recover a (prior.map Invocation.call) = (prior.map Invocation.call).foldl (fun t c => (register a t c).2) (empty a) from rfl,
    answer agrees heard] at atReply
  rcases success with rfl | rfl <;> simpa [AtReply] using atReply
public theorem protected_retry {before after : AuthorityPromotion.State Input} {epoch : Nat} {view : List Input}
    (stored : (recover a log).history address = some run) (protectedCalls : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after) (served : after.CanServe epoch view) (candidate : Binding) :
    let cmd : Input := ⟨⟨address, run.request⟩, candidate⟩
    (recover a view).history address = some run ∧
      register a (recover a after.writer.observation) cmd = (.replayed run, recover a after.writer.observation) := by
  have seen := protectedCalls.trans (AuthorityPromotion.State.served_prefix_of_steps steps served)
  exact ⟨persists seen stored,
    by simp [register_some (a := a) (cmd := ⟨⟨address, run.request⟩, candidate⟩) (persists (seen.trans served.2.2) stored)]⟩
public inductive Provision (a : Allocation) :
    Option (ByteArray × AuthorityPromotion.State Input) → Option (ByteArray × AuthorityPromotion.State Input) → Prop where
  /-- Install the initial authority binding and promotion state for `policy`. -/
  | install (policy : ByteArray) : Provision a none (some ((Assignment.mk a (some policy)).binding, ⟨⟨0, []⟩, [], List.prefix_rfl⟩))
  /-- Advance the active promotion state while preserving the installed policy binding. -/
  | advance {pin : ByteArray} {before after : AuthorityPromotion.State Input}
      (step : AuthorityPromotion.State.Step before after) : Provision a (some (pin, before)) (some (pin, after))
omit [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request] in
/-- Any `Provision` step from an installed binding is a `ConstrainedStep` preserving that binding. -/
public theorem Provision.toConstrained {pin : ByteArray} {before after : AuthorityPromotion.State Input}
    (step : Provision a (some (pin, before)) (some (pin, after))) :
    AuthorityPromotion.ConstrainedStep (fun _ _ => True) before after :=
  by cases step with | advance h => exact ⟨h, trivial⟩

@[expose] public def Authorized (a : Allocation) (gateway listener pin : ByteArray) : Prop :=
  (Assignment.mk a (some gateway)).binding = (Assignment.mk a (some listener)).binding ∧ (Assignment.mk a (some listener)).binding = pin
public theorem authorized_retry {before after : AuthorityPromotion.State Input} {epoch : Nat} {view : List Input}
    {original gateway listener pin : ByteArray} (stored : (recover a log).history address = some run) (covered : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen (Provision a) (some ((Assignment.mk a (some original)).binding, before)) (some (pin, after)))
    (served : after.CanServe epoch view) (authorized : Authorized a gateway listener pin) (candidate : Binding) :
    let cmd : Input := ⟨⟨address, run.request⟩, candidate⟩
    gateway = original ∧ listener = original ∧ (recover a view).history address = some run ∧
      register a (recover a after.writer.observation) cmd = (.replayed run, recover a after.writer.observation) := by
  have retained {next} (path : Relation.ReflTransGen (Provision a) (some ((Assignment.mk a (some original)).binding, before)) next) :
      ∃ current, next = some ((Assignment.mk a (some original)).binding, current) ∧
        Relation.ReflTransGen (AuthorityPromotion.ConstrainedStep (fun _ _ => True)) before current := by
    induction path with
    | refl => exact ⟨before, rfl, .refl⟩
    | tail _ step ih =>
      obtain ⟨_, rfl, prior⟩ := ih
      cases step with | advance h => exact ⟨_, rfl, prior.tail ⟨h, trivial⟩⟩
  obtain ⟨_, equal, history⟩ := retained steps; cases equal
  exact ⟨Assignment.policy_eq (authorized.1.trans authorized.2), Assignment.policy_eq authorized.2,
    protected_retry stored covered (AuthorityPromotion.ConstrainedStep.toSteps history) served candidate⟩

end
end AllocationHistory
end Hydra.Protocol.JobsetRegistration
