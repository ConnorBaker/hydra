module

public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraAuthorityLaws.Execution.InvocationHistory
public import HydraRegistryLaws.Protocol.JobsetRegistration.Service
import all HydraRegistry.JobsetRunRegistry.Allocation
import all HydraAuthority.AuthorityPromotion
import all HydraAuthorityLaws.Execution.InvocationHistory
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraRegistryLaws.Protocol.JobsetRegistration.Service
import all HydraRegistryLaws.Protocol.JobsetRegistration
import Mathlib.Logic.Function.Basic

/-!
# Registration keys at a shared evaluation journal

A reserved owner uses one sequence for all its scopes. Reconstruct the
next free number from a serialized log of Register calls. Physical storage
can use the maximum committed invocation instead. The adapter must establish
the common assignment, exclusive history, commit order and protected cut
before exposing an invocation outside the registry. Allocation safety applies
to states recovered from an empty owner under that same assignment.
-/

namespace Hydra.Protocol.JobsetRegistration.AllocationHistory

open Hydra.Controller.JobsetRunRegistry (Allocation InvocationRange Registration Run)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.ConcurrentGrants (Invocation)

variable {Scope Trigger Request Binding : Type}
local notation "Input" => Service.Command (Scope × Trigger) Request Binding
local notation "Reply" => Registration Request Binding

/-- The immutable registrations and the owner's next free number, including
the position immediately after the final permitted number. -/
public structure Cursor (Scope Trigger Request Binding : Type) where
  /-- Lookup by scoped trigger, independent of the submitted candidate. -/
  history : Scope × Trigger → Option (Run Request Binding)
  /-- The same counter serves every scope at this owner. -/
  next : Nat

local notation "State" => Cursor Scope Trigger Request Binding

/-- A new owner starts at its inclusive lower bound. -/
public def empty (a : Allocation) : State := ⟨fun _ => none, a.first⟩

/-- A retained registration is checked before this allocator is consulted. -/
public def registry (a : Allocation) (s : State) :
    Service.State (Scope × Trigger) Request Binding Attempt :=
  ⟨s.history, fun _ _ => if s.next ≤ a.last then some ⟨s.next.toUInt64, 0⟩ else none⟩

variable [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request]

/-- Only a fresh acceptance consumes an invocation. -/
public def register (a : Allocation) (s : State) (cmd : Input) : Reply × State :=
  let (answer, after) := Service.perform (registry a s) cmd
  (answer, ⟨after.history, match answer with | .accepted _ => s.next + 1 | _ => s.next⟩)

/-- Interpret the retained calls of one owner in commit order. -/
public def recover (a : Allocation) (log : List Input) : State :=
  log.foldl (fun s cmd => (register a s cmd).2) (empty a)

variable {a : Allocation} {s : Cursor Scope Trigger Request Binding}
  {log : List (Service.Command (Scope × Trigger) Request Binding)}

/-- The checked range ends within the signed 64-bit SQL namespace. -/
public theorem signed_ceiling (a : Allocation) : a.last ≤ 9223372036854775807 := by
  obtain ⟨owner, ranges, ok⟩ := a.checked
  unfold Hydra.Controller.JobsetRunRegistry.checkedFields at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i checked
  split at ok
  · contradiction
  rename_i selected found
  obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
  simp at checked
  have bounds := checked i h
  have eq := Except.ok.inj ok
  simp only [Prod.mk.injEq] at eq
  omega

private theorem fits (a : Allocation) : a.last < 2^64 := by
  have := signed_ceiling a
  omega

private structure Valid (a : Allocation) (log : List Input) (s : State) : Prop where
  lower : a.first ≤ s.next
  previous : s.next = a.first ∨ ∃ k r, s.history k = some r ∧ r.attempt.invocation.toNat + 1 = s.next
  known : ∀ k r, s.history k = some r →
    Service.Command.mk ⟨k, r.request⟩ r.binding ∈ log ∧
    r.attempt.invocation.toNat ∈ Set.Icc a.first a.last ∧ r.attempt.invocation.toNat < s.next
  unique : ∀ x y r t, s.history x = some r → s.history y = some t →
    r.attempt.invocation = t.attempt.invocation → x = y

omit [DecidableEq Request] in
private theorem Valid.insert (v : Valid a log s) (cmd : Input) (space : s.next ≤ a.last) :
    Valid a (log ++ [cmd]) (⟨Function.update s.history cmd.call.address
      (some ⟨cmd.call.submission, cmd.candidate, ⟨s.next.toUInt64, 0⟩⟩), s.next + 1⟩ : State) := by
  have bound := space.trans_lt (fits a)
  have exactKey : s.next.toUInt64.toNat = s.next := by
    change s.next % 2^64 = _
    exact Nat.mod_eq_of_lt bound
  refine ⟨Nat.le_succ_of_le v.lower, .inr ⟨cmd.call.address, _, Function.update_self .., ?_⟩, ?_, ?_⟩
  · exact congrArg Nat.succ exactKey
  · intro k r found
    by_cases same : k = cmd.call.address
    · subst k
      simp at found
      subst r
      exact ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl),
        Set.mem_Icc.mpr (by simpa [exactKey] using And.intro v.lower space), by simp [exactKey]⟩
    · simp [Function.update, same] at found
      have previous := v.known k r found
      exact ⟨List.mem_append_left _ previous.1, previous.2.1, Nat.lt_succ_of_lt previous.2.2⟩
  · intro x y r t first second equal
    by_cases l : x = cmd.call.address <;> by_cases h : y = cmd.call.address
    · exact l.trans h.symm
    · simp [Function.update, l, h] at first second
      subst r
      have prior := (v.known y t second).2.2
      rw [← equal] at prior
      simp [exactKey] at prior
    · simp [Function.update, l, h] at first second
      subst t
      have prior := (v.known x r first).2.2
      rw [equal] at prior
      simp [exactKey] at prior
    · simp [Function.update, l, h] at first second
      exact v.unique _ _ _ _ first second equal

private theorem valid (a : Allocation) (log : List Input) : Valid a log (recover a log) := by
  induction log using List.reverseRecOn with
  | nil => exact ⟨le_rfl, .inl rfl, by simp [recover, empty], by simp [recover, empty]⟩
  | append_singleton log cmd ih =>
    have unchanged : Valid a (log ++ [cmd]) (recover a log) :=
      ⟨ih.lower, ih.previous, fun k r h => ⟨List.mem_append_left _ (ih.known k r h).1, (ih.known k r h).2⟩,
        ih.unique⟩
    rw [show recover a (log ++ [cmd]) = (register a (recover a log) cmd).2 by
      simp [recover, List.foldl_append]]
    cases known : (recover a log).history cmd.call.address with
    | some r =>
      by_cases same : r.request = cmd.call.submission <;>
        simpa [register, Service.perform, Authority.perform, registry, known, same] using unchanged
    | none =>
      by_cases space : (recover a log).next ≤ a.last
      · simpa [register, Service.perform, Authority.perform, registry, known, space] using ih.insert cmd space
      · simpa [register, Service.perform, Authority.perform, registry, known, space] using unchanged

/-- The next candidate is the lower bound on an empty registry and one
above the greatest retained invocation otherwise, across all scopes. -/
public theorem next_number (a : Allocation) (log : List Input) :
    let s := recover a log
    (∀ k r, s.history k = some r → r.attempt.invocation.toNat < s.next) ∧
    ((s.next = a.first ∧ ∀ k, s.history k = none) ∨
      ∃ k r, s.history k = some r ∧ r.attempt.invocation.toNat + 1 = s.next) := by
  have ok := valid a log
  refine ⟨fun k r h => (ok.known k r h).2.2, ok.previous.imp_left fun eq => ⟨eq, ?_⟩⟩
  intro k
  cases found : (recover a log).history k with
  | none => rfl
  | some r =>
    have info := (ok.known k r found).2
    exact False.elim ((Nat.not_le.mpr info.2) (eq ▸ (Set.mem_Icc.mp info.1).1))

/-- Reconstruct exactly the cursor for a cut from all the owner's retained
rows and their maximum invocation. The replacement need not store the
log of replays, conflicts or exhausted calls. Under the same assignment,
cursor equality gives identical decisions for every continuation. -/
public theorem recover_iff (a : Allocation) (log : List Input) (s : State) :
    s = recover a log ↔
      (∀ k, s.history k = (recover a log).history k) ∧
      (∀ k r, s.history k = some r → r.attempt.invocation.toNat < s.next) ∧
      ((s.next = a.first ∧ ∀ k, s.history k = none) ∨
        ∃ k r, s.history k = some r ∧ r.attempt.invocation.toNat + 1 = s.next) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, next_number a log⟩
  rintro ⟨rows, above, bound⟩
  obtain ⟨higher, greatest⟩ := next_number a log
  have equal : s.next = (recover a log).next := by
    rcases bound with ⟨start, empty⟩ | ⟨k, r, stored, last⟩ <;>
      rcases greatest with ⟨start', empty'⟩ | ⟨j, t, kept, top⟩
    · exact start.trans start'.symm
    · cases (empty j).symm.trans ((rows j).trans kept)
    · cases stored.symm.trans ((rows k).trans (empty' k))
    · have h := higher k r ((rows k).symm.trans stored)
      have l := above j t ((rows j).trans kept)
      omega
  exact congrArg₂ Cursor.mk (funext rows) equal

/-- With a one-key allocation, losing another scope's only registration
preserves this scope's empty view. Reconstructing from that view assigns
the same run to a different scope under the original assignment. -/
public theorem scoped_view_reuses_invocation (a : Allocation) (single : a.first = a.last) :
    let cmd : Bool → Service.Command (Bool × Unit) Unit Unit := fun b => ⟨⟨(b, ()), ()⟩, ()⟩
    let run : Run Unit Unit := ⟨(), (), ⟨a.first.toUInt64, 0⟩⟩
    let prior := recover a [cmd false]
    let restored := recover a ([] : List (Service.Command (Bool × Unit) Unit Unit))
    (∀ trigger, prior.history (true, trigger) = restored.history (true, trigger)) ∧
      prior.history (false, ()) = some run ∧
      (register a restored (cmd true)).1 = .accepted run ∧
      (register a prior (cmd true)).1 = .exhausted := by
  intro cmd run prior restored
  have full : ¬ a.last + 1 ≤ a.last := by omega
  simp [prior, restored, recover, register, registry, empty, Service.perform, Authority.perform,
    cmd, run, single, full, Function.update]

variable {address : Scope × Trigger} {run : Run Request Binding}

/-- Each run retained by replay uses a number inside the checked inclusive
interval, including the final permitted invocation. -/
public theorem in_assignment (stored : (recover a log).history address = some run) :
    run.attempt.invocation.toNat ∈ Set.Icc a.first a.last :=
  ((valid a log).known _ _ stored).2.1

/-- Exhaustion refuses only new triggers. Existing addresses still compare
their submissions even after the last allocation. -/
public theorem exhausted_iff (a : Allocation) (s : State) (cmd : Input) :
    (register a s cmd).1 = .exhausted ↔
      s.history cmd.call.address = none ∧ a.last < s.next := by
  cases h : s.history cmd.call.address with
  | some r =>
    by_cases same : r.request = cmd.call.submission <;>
      simp [register, Service.perform, Authority.perform, registry, h, same]
  | none =>
    by_cases space : s.next ≤ a.last <;>
      simp [register, Service.perform, Authority.perform, registry, h, space]; omega

/-- A committed binding came from an invocation with these exact arguments.
The explaining schedule may include calls whose replies were lost. -/
public theorem originating_call {calls : List (Invocation Input Reply)}
    (explained : InvocationHistory.Explains (register a) (empty a) calls log)
    (stored : (recover a log).history address = some run) :
    ∃ i ∈ calls, i.call = ⟨⟨address, run.request⟩, run.binding⟩ := by
  exact List.mem_map.mp (explained.bounds.2.subset ((valid a log).known _ _ stored).1)

/-- Replays, conflicts, exhaustion and new registrations at other
addresses all preserve a retained run. -/
public theorem persists {later : List Input} (kept : log <+: later)
    (stored : (recover a log).history address = some run) :
    (recover a later).history address = some run := by
  obtain ⟨tail, rfl⟩ := kept
  induction tail using List.reverseRecOn with
  | nil => simpa using stored
  | append_singleton tail cmd ih =>
    rw [← List.append_assoc, show recover a (log ++ tail ++ [cmd]) =
      (register a (recover a (log ++ tail)) cmd).2 by simp [recover, List.foldl_append]]
    generalize recover a (log ++ tail) = state at ih ⊢
    by_cases same : cmd.call.address = address
    · simp [register, Service.perform, Authority.perform, registry, same, ih]
      split <;> exact ih
    · simp [register, Service.perform, Authority.perform, registry]
      split
      · split <;> exact ih
      · split <;> simp [Function.update, Ne.symm same, ih]

/-- Lookup of the same scoped trigger after this command is protected.
Conflict retains a different submission. Only exhaustion leaves it absent. -/
public def AtReply (cmd : Input) (answer : Reply) (found : Option (Run Request Binding)) : Prop :=
  match answer with
  | .accepted r => found = some r ∧ r.request = cmd.call.submission ∧ r.binding = cmd.candidate
  | .replayed r => found = some r ∧ r.request = cmd.call.submission
  | .conflict => ∃ r, found = some r ∧ r.request ≠ cmd.call.submission
  | .exhausted => found = none

private theorem full (space : a.last < s.next) (cmd : Input) : (register a s cmd).2 = s := by
  have no := Nat.not_le.mpr space
  simp [register, Service.perform, Authority.perform, registry, no]
  split
  · split <;> rfl
  · rfl

/-- Any applied extension of the completed operation has the same lookup
result. In particular exhaustion cannot be reversed under this allocation,
even by commands in other scopes. -/
public theorem after_register {later : List Input} {cmd : Input}
    (kept : log ++ [cmd] <+: later) :
    AtReply cmd (register a (recover a log) cmd).1 ((recover a later).history cmd.call.address) := by
  have next : recover a (log ++ [cmd]) = (register a (recover a log) cmd).2 := by
    simp [recover, List.foldl_append]
  cases h : (recover a log).history cmd.call.address with
  | some r =>
    have found := persists kept (run := r) (address := cmd.call.address) (a := a) (by
      rw [next]
      simp [register, Service.perform, Authority.perform, registry, h]
      split <;> exact h)
    by_cases same : r.request = cmd.call.submission <;>
      simp [AtReply, register, Service.perform, Authority.perform, registry, h, same, found]
  | none =>
    by_cases space : (recover a log).next ≤ a.last
    · let r : Run Request Binding := ⟨cmd.call.submission, cmd.candidate, ⟨(recover a log).next.toUInt64, 0⟩⟩
      have found := persists kept (run := r) (address := cmd.call.address) (a := a) (by
        rw [next]
        simp [register, Service.perform, Authority.perform, registry, h, space, r])
      simp [AtReply, register, Service.perform, Authority.perform, registry, h, space, found, r]
    · obtain ⟨tail, rfl⟩ := kept
      have unchanged : recover a (log ++ [cmd] ++ tail) = recover a log := by
        induction tail using List.reverseRecOn with
        | nil => rw [List.append_nil, next, full (Nat.lt_of_not_le space)]
        | append_singleton tail c ih =>
          rw [← List.append_assoc, show recover a (log ++ [cmd] ++ tail ++ [c]) =
            (register a (recover a (log ++ [cmd] ++ tail)) c).2 by simp [recover, List.foldl_append],
            ih, full (Nat.lt_of_not_le space)]
      rw [unchanged]
      simp [AtReply, register, Service.perform, Authority.perform, registry, h, space]

private theorem answer {i : Invocation Input Reply} {r : Reply} {n : Nat}
    {prior tail : List (Invocation Input Reply)}
    (agrees : ConcurrentGrants.Agrees (register a) s (prior ++ i :: tail))
    (heard : i.reply = some (n, r)) :
    (register a ((prior.map Invocation.call).foldl (fun t c => (register a t c).2) s) i.call).1 = r := by
  induction prior generalizing s with
  | nil =>
    rw [List.nil_append, ConcurrentGrants.Agrees] at agrees
    exact agrees.1 (n, r) (by rw [heard]; rfl)
  | cons _ _ ih =>
    rw [List.cons_append, ConcurrentGrants.Agrees] at agrees
    exact ih agrees.2

/-- Every successful reply identifies a retained run. Even if two gateways
race with different candidates, a replay refers to the original submission
and run, while only fresh acceptance binds the supplied candidate. -/
public theorem returned_run {calls : List (Invocation Input Reply)}
    {i : Invocation Input Reply} {n : Nat} {reply : Reply}
    (explained : InvocationHistory.Explains (register a) (empty a) calls log)
    (called : i ∈ calls) (heard : i.reply = some (n, reply))
    (success : reply = .accepted run ∨ reply = .replayed run) :
    (recover a log).history i.call.call.address = some run ∧
      run.request = i.call.call.submission ∧ (reply = .accepted run → run.binding = i.call.candidate) := by
  obtain ⟨order, schedule, agrees, rfl⟩ := explained
  obtain ⟨prior, tail, rfl⟩ := List.append_of_mem (schedule.occurrences.2.2 i called (by simp [heard]))
  have observed := answer agrees heard
  rw [List.map_append, List.map_cons, ← List.singleton_append, ← List.append_assoc]
  refine ⟨persists (List.prefix_append _ _) ?_, ?_⟩
  simp only [recover, List.foldl_append, List.foldl_cons, List.foldl_nil]
  all_goals
    generalize (prior.map Invocation.call).foldl (fun t c => (register a t c).2) (empty a) = st at observed ⊢
    rcases success with rfl | rfl <;>
      simp [register, Service.perform, Authority.perform, registry] at observed ⊢ <;>
      split at observed <;> split at observed <;> simp_all
  subst run
  exact ⟨rfl, rfl⟩

/-- For registrations feeding a common journal, the invocation alone identifies
the owner, scoped trigger and entire original run. Two cuts at one owner
must lie on a single history. Different owners need no common commit order. -/
public theorem same_invocation {ranges : Array InvocationRange} {owner other : String}
    {b : Allocation} {later : List Input} {key : Scope × Trigger} {r : Run Request Binding}
    (left : Allocation.reserve owner ranges = .ok a)
    (right : Allocation.reserve other ranges = .ok b)
    (lineage : owner = other → log <+: later ∨ later <+: log)
    (one : (recover a log).history address = some run)
    (two : (recover b later).history key = some r)
    (equal : run.attempt.invocation = r.attempt.invocation) :
    owner = other ∧ address = key ∧ run = r := by
  have same : owner = other := by
    by_contra distinct
    have member := in_assignment one
    rw [equal] at member
    exact Set.disjoint_left.mp (Allocation.reserve_disjoint left right distinct)
      member (in_assignment two)
  subst other
  cases Except.ok.inj (left.symm.trans right)
  have unique {xs : List Input} (h : (recover a xs).history address = some run)
      (k : (recover a xs).history key = some r) : address = key ∧ run = r := by
    have eq := (valid a xs).unique _ _ _ _ h k equal
    subst key
    exact ⟨rfl, Option.some.inj (h.symm.trans k)⟩
  exact ⟨rfl, (lineage rfl).elim (fun h => unique (persists h one) two)
    (fun h => unique one (persists h two))⟩

/-- Across any two protected cuts, even a lost reply leaves one possible
origin for each invocation reaching a journal. The routes may use different
attempt numbers. Only equal owners need a common promotion history. -/
public theorem protected_origin {ranges : Array InvocationRange} {owner other : String}
    {b : Allocation} {later : List Input} {key : Scope × Trigger} {r : Run Request Binding}
    {before after : AuthorityPromotion.State Input} {x y : Attempt}
    {calls : List (Invocation Input Reply)}
    (left : Allocation.reserve owner ranges = .ok a)
    (right : Allocation.reserve other ranges = .ok b)
    (explained : InvocationHistory.Explains (register a) (empty a) calls log)
    (one : (recover a log).history address = some run)
    (two : (recover b later).history key = some r)
    (first : log <+: before.protectedLog)
    (second : later <+: after.protectedLog)
    (ordered : owner = other → Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    (route : x.invocation = run.attempt.invocation)
    (route' : y.invocation = r.attempt.invocation)
    (same : x.invocation = y.invocation) :
    owner = other ∧ a = b ∧ address = key ∧ run = r ∧
      ∃ i ∈ calls, i.call = ⟨⟨key, r.request⟩, r.binding⟩ := by
  obtain ⟨sameOwner, rfl, rfl⟩ := same_invocation left right
    (fun eq => .inl (AuthorityPromotion.State.preserves_of_steps (ordered eq)).2)
    (persists first one) (persists second two) (route.symm.trans (same.trans route'))
  subst other
  exact ⟨rfl, Except.ok.inj (left.symm.trans right), rfl, rfl, originating_call explained one⟩

/-- Even an authorized promotion to a later epoch can reuse an exposed key
if the first writer failed to protect the registration before launch. -/
public theorem unprotected_promotion (a : Allocation) (single : a.first = a.last) :
    let cmd : Bool → Service.Command (Bool × Unit) Unit Unit := fun b => ⟨⟨(b, ()), ()⟩, ()⟩
    let initial : AuthorityPromotion.State _ := ⟨⟨0, [cmd false]⟩, [], List.nil_prefix⟩
    let fresh : Hydra.Semantics.FencedCell.Cell _ := ⟨1, []⟩
    let run : Run Unit Unit := ⟨(), (), ⟨a.first.toUInt64, 0⟩⟩
    initial.CanPromote fresh ∧
      (recover a initial.writer.observation).history (false, ()) = some run ∧
      (register a (recover a fresh.observation) (cmd true)).1 = .accepted run := by
  intro cmd initial fresh run
  exact ⟨⟨Nat.zero_lt_one, List.prefix_rfl⟩,
    (scoped_view_reuses_invocation a single).2.1, (scoped_view_reuses_invocation a single).2.2.1⟩

/-- Recover a protected run without consulting the allocator again, even
if all later numbers were used or the caller now supplies a new candidate.
The replacement must interpret the retained calls under the same allocation. -/
public theorem protected_retry
    {before after : AuthorityPromotion.State Input} {epoch : Nat} {view : List Input}
    (stored : (recover a log).history address = some run)
    (protectedCalls : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch view) (candidate : Binding) :
    let cmd : Input := ⟨⟨address, run.request⟩, candidate⟩
    (recover a view).history address = some run ∧
      register a (recover a after.writer.observation) cmd =
        (.replayed run, recover a after.writer.observation) := by
  have seen := protectedCalls.trans (AuthorityPromotion.State.served_prefix_of_steps steps served)
  have current := persists (seen.trans served.2.2) stored
  exact ⟨persists seen stored, by simp [register, Service.perform, Authority.perform, registry, current]⟩

open Hydra.Controller.JobsetRunRegistry (Assignment)

/-- A deployment provisions each owner once, before its first call. An
interruption can leave either no committed initialization or the original
assignment. Reopening can compare it, never replace it. -/
public inductive Provision (a : Allocation) :
    Option (ByteArray × AuthorityPromotion.State Input) →
    Option (ByteArray × AuthorityPromotion.State Input) → Prop where
  /-- Install the first policy on an empty owner before accepting work. -/
  | install (policy : ByteArray) :
      Provision a none (some ((Assignment.mk a (some policy)).binding, ⟨⟨0, []⟩, [], List.prefix_rfl⟩))
  /-- Append, protect or promote without changing the policy. -/
  | advance {pin : ByteArray} {before after : AuthorityPromotion.State Input}
      (step : AuthorityPromotion.State.Step before after) :
      Provision a (some (pin, before)) (some (pin, after))

/-- The same policy qualifies each listener and its SQL writer.
Transport and storage compare the complete bytes before executing a call. -/
@[expose] public def Authorized (a : Allocation) (gateway listener pin : ByteArray) : Prop :=
  (Assignment.mk a (some gateway)).binding = (Assignment.mk a (some listener)).binding ∧
    (Assignment.mk a (some listener)).binding = pin

/-- A replacement serving the protected prefix and authorized to register
must agree with both the original pool and the new caller. Even across
arbitrarily many promotions it replays the exact protected run. -/
public theorem authorized_retry {before after : AuthorityPromotion.State Input}
    {epoch : Nat} {view : List Input} {original gateway listener pin : ByteArray}
    (stored : (recover a log).history address = some run)
    (covered : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen (Provision a)
      (some ((Assignment.mk a (some original)).binding, before)) (some (pin, after)))
    (served : after.CanServe epoch view)
    (authorized : Authorized a gateway listener pin) (candidate : Binding) :
    let cmd : Input := ⟨⟨address, run.request⟩, candidate⟩
    gateway = original ∧ listener = original ∧
      (recover a view).history address = some run ∧
      register a (recover a after.writer.observation) cmd =
        (.replayed run, recover a after.writer.observation) := by
  have retained {next : Option (ByteArray × AuthorityPromotion.State Input)}
      (path : Relation.ReflTransGen (Provision a)
        (some ((Assignment.mk a (some original)).binding, before)) next) :
      ∃ current, next = some ((Assignment.mk a (some original)).binding, current) ∧
        Relation.ReflTransGen AuthorityPromotion.State.Step before current := by
    induction path with
    | refl => exact ⟨before, rfl, .refl⟩
    | tail _ step ih =>
      obtain ⟨state, rfl, prior⟩ := ih
      cases step with
      | advance h => exact ⟨_, rfl, prior.tail h⟩
  obtain ⟨_, equal, history⟩ := retained steps
  cases equal
  exact ⟨Assignment.policy_eq (authorized.1.trans authorized.2), Assignment.policy_eq authorized.2,
    protected_retry stored covered history served candidate⟩

open ConcurrentGrants (Agrees) in
/-- Per-cut explanations under one reservation are insufficient without
a common order. With one key left, the same pair of unanswered calls can
assign the key to opposite scopes. -/
public theorem incompatible_orders (a : Allocation) (single : a.first = a.last) :
    let cmd : Bool → Service.Command (Bool × Unit) Bool Bool := fun b => ⟨⟨(b, ()), false⟩, b⟩
    let calls : List (Invocation _ (Registration Bool Bool)) :=
      [⟨0, cmd false, none⟩, ⟨1, cmd true, none⟩]
    let left := [cmd false, cmd true]
    let right := [cmd true, cmd false]
    InvocationHistory.Explains (register a) (empty a) calls left ∧
      InvocationHistory.Explains (register a) (empty a) calls right ∧
      (recover a left).history (false, ()) = some ⟨false, false, ⟨a.first.toUInt64, 0⟩⟩ ∧
      (recover a right).history (true, ()) = some ⟨false, true, ⟨a.first.toUInt64, 0⟩⟩ ∧
      (recover a left).history (true, ()) = none ∧ (recover a right).history (false, ()) = none ∧
      ¬ (left <+: right ∨ right <+: left) := by
  intro cmd calls left right
  have full : ¬ a.last + 1 ≤ a.last := by omega
  refine ⟨⟨calls, ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩, ?_, rfl⟩,
    ⟨calls.reverse, ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩, ?_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try solve | simp [calls, Agrees]
  all_goals try exact List.Perm.swap _ _ _
  all_goals simp [recover, register, registry, empty, Service.perform, Authority.perform, left, right, cmd, single, full]

end Hydra.Protocol.JobsetRegistration.AllocationHistory
