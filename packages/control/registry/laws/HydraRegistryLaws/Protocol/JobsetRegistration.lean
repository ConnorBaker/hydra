module

public import HydraRegistryApi.JobsetRunRegistry
public import HydraSessions.AuthorityCall
public import HydraEvaluationLaws.Protocol.EvaluationPrelaunch
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraAuthorityLaws.Execution.InvocationHistory
import all HydraRegistry.JobsetRunRegistry.Allocation
import all HydraAuthority.AuthorityPromotion
import all HydraAuthorityLaws.Execution.InvocationHistory
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraSessions.AuthorityCall
import HydraSemantics.WithReceipts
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
      ∃ events : List (Option (AuthorityCall.Event (Call Address Request) (Registration Request Binding Attempt))),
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
  ∀ old : Value Input Reply, ∃ events final,
    endpointLts.MTr (initial (fun q answer => (perform before q).1 = answer) cmd old) events final ∧
    (∀ r, final.net r = .nil) ∧ final.store .client () = .response cmd reply

/-- The observed registration and the separately computed successor history
have exactly the four cases allowed by the registration rules. -/
public theorem exchange_iff (before : Registry) (cmd : Input) (reply : Reply) (after : Registry) :
    Delivered before cmd reply ∧ (perform before cmd).2 = after ↔ Outcome before cmd reply after := by
  have exactReply : Delivered before cmd reply ↔ (perform before cmd).1 = reply :=
    ⟨fun del => let ⟨_, _, run, done, heard⟩ := del (.request cmd)
      (Value.response.inj ((AuthorityCall.completed_trace (perform := perform) run done).2.1.symm.trans heard)).2,
     fun h old => let ⟨final, run, heard, done⟩ := AuthorityCall.exchange_trace (perform := perform) before cmd old
      ⟨_, final, run, done, h ▸ heard⟩⟩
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

/-- Once this scoped trigger is bound, any delivered retry recovers
that run or reports a submission conflict. Only this entry must survive
changes while disconnected. Each trace fixes its full command, but
a new trace can propose a different candidate for the same trigger. -/
public theorem retry_after_cut {before after : Registry} {cmd : Input} {run : Run Request Binding Attempt}
    {advance : Registry → Registry → Prop} {start : AuthorityCall.Connection perform cmd} {events} {reply : Reply}
    (stored : before.history cmd.call.address = some run)
    (keep : ∀ a b, advance a b → a.history cmd.call.address = some run → b.history cmd.call.address = some run)
    (trace : (AuthorityCall.network perform cmd advance).MTr (before, start) events (after, .answered reply))
    (fresh : start = .ready ∨ start = .uncertain) :
    after.history cmd.call.address = some run ∧
      reply = (if run.request = cmd.call.submission then .replayed run else .conflict) ∧
      Delivered after cmd reply ∧ (perform after cmd).2 = after := by
  obtain ⟨prior, path, last⟩ := AuthorityCall.delivered_at trace fresh
  have retained : prior.history cmd.call.address = some run := by
    clear last; induction path with
    | refl => exact stored
    | tail _ move ih => exact move.elim (by rintro rfl; by_cases same : run.request = cmd.call.submission <;>
        simp [perform, Authority.perform, ih, same]) (fun c => keep _ _ c ih)
  by_cases same : run.request = cmd.call.submission <;>
    simp [perform, Authority.perform, retained, same] at last <;> obtain ⟨rfl, rfl⟩ := last
  exacts [⟨retained, by simp [same], (exchange_iff ..).mpr (.replayed run retained same)⟩,
    ⟨retained, by simp [same], (exchange_iff ..).mpr (.conflict run retained same)⟩]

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
  have step (n : Bool) : perform (empty n) cmd = (.accepted ⟨(), (), n⟩, (empty n |> (perform · cmd)).2) := rfl
  exact ⟨empty false, (perform (empty false) cmd).2, (perform (empty true) cmd).2, cmd, rfl, rfl,
    .stepL (.send _) (.stepL (.apply (step false)) (.stepL (.cutAfter _ _ ⟨_, _, step false⟩) .refl)),
    .stepL (.disconnected (after := empty true) trivial)
      (.stepL (.retry _) (.stepL (.apply (step true)) (.stepL (.deliver _ _ ⟨_, _, step true⟩) .refl)))⟩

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
/-- The immutable registrations and the owner's next free number, including
the position immediately after the final permitted number. -/
public structure Cursor (Scope Trigger Request Binding : Type) where
  history : Scope × Trigger → Option (Run Request Binding)
  next : Nat
local notation "State" => Cursor Scope Trigger Request Binding
/-- A new owner starts at its inclusive lower bound. -/
public def empty (a : Allocation) : State := ⟨fun _ => none, a.first⟩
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
variable {a : Allocation} {s : Cursor Scope Trigger Request Binding} {log : List (Service.Command (Scope × Trigger) Request Binding)}
/-- Checked invocation bounds for one allocation: positive lower bound, ordered
range, and signed 64-bit SQL ceiling. -/
public theorem Allocation.bounds (a : Allocation) : 0 < a.first ∧ a.first ≤ a.last ∧ a.last ≤ 9223372036854775807 := by
  obtain ⟨_, _, ok⟩ := a.checked; unfold Hydra.Controller.JobsetRunRegistry.checkedFields at ok
  split at ok <;> [contradiction; skip]; split at ok <;> [contradiction; skip]
  rename_i checked; split at ok <;> [contradiction; skip]
  rename_i found; obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
  simp at checked; have := checked i h; have eq := Except.ok.inj ok; simp only [Prod.mk.injEq] at eq; omega
public theorem signed_ceiling (a : Allocation) : a.last ≤ 9223372036854775807 := (Allocation.bounds a).2.2
private theorem fits (a : Allocation) : a.last < 2^64 := by have := signed_ceiling a; omega
private abbrev toBA (s : State) : BoundedAllocator.State (Scope × Trigger) Request (Binding × Attempt) :=
  ⟨s.next, fun k => (s.history k).map fun r => ⟨r.request, (r.binding, r.attempt)⟩⟩
private abbrev idOf : Binding × Attempt → Nat := fun p => p.2.invocation.toNat
private abbrev mkOf (cmd : Input) (n : Nat) (_ : n < a.last + 1) : Binding × Attempt := (cmd.candidate, ⟨n.toUInt64, 0⟩)
omit [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request] in
private theorem toBA_inj {s₁ s₂ : State} (h : toBA s₁ = toBA s₂) : s₁ = s₂ := by
  refine congrArg₂ Cursor.mk (funext fun k => ?_) (congrArg BoundedAllocator.State.next h)
  have hk := congrFun (congrArg BoundedAllocator.State.records h) k
  cases val₁ : s₁.history k <;> cases val₂ : s₂.history k <;> simp [val₁, val₂] at hk ⊢
  cases ‹Run _ _›; cases ‹Run _ _›; simp_all
omit [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request] in
private theorem freshId (a : Allocation) (cmd : Input) (n : Nat) (h : n < a.last + 1) :
    idOf (mkOf cmd n h) = n := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp h) (fits a))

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

private theorem toBA_register (a : Allocation) (s : State) (cmd : Input) :
    toBA (register a s cmd).2 = (BoundedAllocator.allocate (toBA s) (a.last + 1)
      cmd.call.address cmd.call.submission (mkOf cmd)).2 := by
  cases h : s.history cmd.call.address with
  | some r => by_cases eq : r.request = cmd.call.submission <;> simp [register_some h, BoundedAllocator.allocate, h, eq]
  | none =>
    by_cases sp : s.next ≤ a.last
    · have sp' : s.next < a.last + 1 := Nat.lt_succ_iff.mpr sp
      refine congrArg₂ BoundedAllocator.State.mk (by simp [register_none_le h sp, BoundedAllocator.allocate, h, sp'])
        (funext fun k => by by_cases keq : k = cmd.call.address <;>
          simp [register_none_le h sp, BoundedAllocator.allocate, h, sp', updateKey, keq])
    · simp [register_none_gt h (Nat.lt_of_not_le sp), BoundedAllocator.allocate, h, show ¬ s.next < a.last + 1 by omega]

private structure Valid (a : Allocation) (log : List Input) (s : State) : Prop where
  lower : a.first ≤ s.next
  previous : s.next = a.first ∨ ∃ k r, s.history k = some r ∧ r.attempt.invocation.toNat + 1 = s.next
  known : ∀ k r, s.history k = some r → Service.Command.mk ⟨k, r.request⟩ r.binding ∈ log ∧ r.attempt.invocation.toNat ∈ Set.Icc a.first a.last
  ba : BoundedAllocator.Valid idOf (toBA s)

private theorem valid (a : Allocation) (log : List Input) : Valid a log (recover a log) := by
  induction log using List.reverseRecOn with
  | nil => exact ⟨Nat.le_refl _, .inl rfl, by simp [recover, empty], BoundedAllocator.valid_empty idOf a.first⟩
  | append_singleton log cmd ih =>
    have unchanged : Valid a (log ++ [cmd]) (recover a log) :=
      ⟨ih.lower, ih.previous, fun k r h => ⟨List.mem_append_left _ (ih.known k r h).1, (ih.known k r h).2⟩, ih.ba⟩
    rw [recover_append]
    have baV := BoundedAllocator.allocate_preserves_valid (a.last + 1) cmd.call.address cmd.call.submission
      (mkReceipt := mkOf cmd) (freshId a cmd) ih.ba
    rw [← toBA_register] at baV
    cases known : (recover a log).history cmd.call.address with
    | some r => simpa [register_some known] using unchanged
    | none =>
      by_cases space : (recover a log).next ≤ a.last
      case neg => simpa [register_none_gt known (Nat.lt_of_not_le space)] using unchanged
      have exactKey : (recover a log).next.toUInt64.toNat = (recover a log).next := Nat.mod_eq_of_lt (space.trans_lt (fits a))
      rw [register_none_le known space] at baV ⊢
      refine ⟨Nat.le_succ_of_le ih.lower, .inr ⟨cmd.call.address, _, Function.update_self .., congrArg Nat.succ exactKey⟩, fun k r found => ?_, baV⟩
      by_cases same : k = cmd.call.address
      · subst k; simp only [Function.update_self, Option.some.injEq] at found; subst r
        exact ⟨List.mem_append_right _ List.mem_cons_self, Set.mem_Icc.mpr (by simpa [exactKey] using And.intro ih.lower space)⟩
      · simp only [Function.update_of_ne same] at found; exact ⟨List.mem_append_left _ (ih.known k r found).1, (ih.known k r found).2⟩

/-- The next candidate is the lower bound on an empty registry and one above the max invocation otherwise. -/
public theorem next_number (a : Allocation) (log : List Input) :
    let s := recover a log
    (∀ k r, s.history k = some r → r.attempt.invocation.toNat < s.next) ∧
    ((s.next = a.first ∧ ∀ k, s.history k = none) ∨
      ∃ k r, s.history k = some r ∧ r.attempt.invocation.toNat + 1 = s.next) := by
  have ok := valid a log
  refine ⟨fun k r h => ok.ba.1 k ⟨r.request, (r.binding, r.attempt)⟩ (by simp [h]), ok.previous.imp_left fun eq => ⟨eq, fun k => ?_⟩⟩
  cases found : (recover a log).history k with
  | none => rfl
  | some r => have lt := ok.ba.1 k ⟨r.request, (r.binding, r.attempt)⟩ (by simp [found])
              have ge := (Set.mem_Icc.mp (ok.known k r found).2).1; dsimp [toBA, idOf] at lt; omega
/-- Reconstruct exactly the cursor for a cut from all retained rows and their max invocation. -/
public theorem recover_iff (a : Allocation) (log : List Input) (s : State) :
    s = recover a log ↔ (∀ k, s.history k = (recover a log).history k) ∧
      (∀ k r, s.history k = some r → r.attempt.invocation.toNat < s.next) ∧
      ((s.next = a.first ∧ ∀ k, s.history k = none) ∨
        ∃ k r, s.history k = some r ∧ r.attempt.invocation.toNat + 1 = s.next) := by
  obtain ⟨higher, prev⟩ := next_number a log
  let lift (x : State) (h : ∀ k r, x.history k = some r → r.attempt.invocation.toNat < x.next) :
      ∀ k rec, (toBA x).records k = some rec → idOf rec.receipt < (toBA x).next := fun k rec hk => by
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hk; exact h k r hr
  let liftPrev (x : State) (p : (x.next = a.first ∧ ∀ k, x.history k = none) ∨
      ∃ k r, x.history k = some r ∧ r.attempt.invocation.toNat + 1 = x.next) :
      ((toBA x).next = a.first ∧ ∀ k, (toBA x).records k = none) ∨
      ∃ k rec, (toBA x).records k = some rec ∧ idOf rec.receipt + 1 = (toBA x).next :=
    p.imp (fun ⟨e, emp⟩ => ⟨e, fun k => by simp [emp]⟩) (fun ⟨k, r, hr, top⟩ => ⟨k, ⟨r.request, (r.binding, r.attempt)⟩, by simp [hr], top⟩)
  have hiff := BoundedAllocator.recover_iff idOf a.first (toBA (recover a log)) (toBA s) ⟨lift _ higher, liftPrev _ prev⟩
  exact ⟨by rintro rfl; exact ⟨fun _ => rfl, higher, prev⟩,
    fun ⟨rows, above, alt⟩ => toBA_inj (hiff.mpr ⟨fun k => by simp [rows k], lift _ above, liftPrev _ alt⟩)⟩
/-- With a one-key allocation, losing another scope's only registration preserves this scope's empty view. -/
public theorem scoped_view_reuses_invocation (a : Allocation) (single : a.first = a.last) :
    let cmd : Bool → Service.Command (Bool × Unit) Unit Unit := fun b => ⟨⟨(b, ()), ()⟩, ()⟩
    let run : Run Unit Unit := ⟨(), (), ⟨a.first.toUInt64, 0⟩⟩
    let prior := recover a [cmd false]; let restored := recover a ([] : List (Service.Command (Bool × Unit) Unit Unit))
    (∀ trigger, prior.history (true, trigger) = restored.history (true, trigger)) ∧
      prior.history (false, ()) = some run ∧ (register a restored (cmd true)).1 = .accepted run ∧
      (register a prior (cmd true)).1 = .exhausted := by
  intro cmd run prior restored; have full : ¬ a.last + 1 ≤ a.last := by omega
  simp [prior, restored, recover, register, registry, empty, Service.perform, Authority.perform, cmd, run, single, full, Function.update]
variable {address : Scope × Trigger} {run : Run Request Binding}
public theorem in_assignment (stored : (recover a log).history address = some run) :
    run.attempt.invocation.toNat ∈ Set.Icc a.first a.last := ((valid a log).known _ _ stored).2
public theorem exhausted_iff (a : Allocation) (s : State) (cmd : Input) :
    (register a s cmd).1 = .exhausted ↔ s.history cmd.call.address = none ∧ a.last < s.next := by
  cases h : s.history cmd.call.address with
  | some r => by_cases eq : r.request = cmd.call.submission <;> simp [register_some h, eq]
  | none =>
    by_cases space : s.next ≤ a.last
    · simp [register_none_le h space, Nat.not_lt.mpr space]
    · simp [register_none_gt h (Nat.lt_of_not_le space), Nat.lt_of_not_le space]
public theorem originating_call {calls : List (Invocation Input Reply)}
    (explained : InvocationHistory.Explains (register a) (empty a) calls log) (stored : (recover a log).history address = some run) :
    ∃ i ∈ calls, i.call = ⟨⟨address, run.request⟩, run.binding⟩ :=
  List.mem_map.mp (explained.bounds.2.subset ((valid a log).known _ _ stored).1)
public theorem persists {later : List Input} (kept : log <+: later)
    (stored : (recover a log).history address = some run) : (recover a later).history address = some run := by
  obtain ⟨tail, rfl⟩ := kept
  induction tail using List.reverseRecOn with
  | nil => simpa using stored
  | append_singleton tail cmd ih =>
    rw [← List.append_assoc, recover_append]
    have pres := BoundedAllocator.allocate_preserves (toBA (recover a (log ++ tail))) (a.last + 1)
      cmd.call.address cmd.call.submission (mkOf cmd) address ⟨run.request, (run.binding, run.attempt)⟩ (by simp [ih])
    rw [← toBA_register] at pres; obtain ⟨r, hr, hreq, hbin, hatt⟩ := by simpa using pres
    cases r; cases hreq; cases hbin; cases hatt; exact hr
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
public theorem same_invocation {ranges : Array InvocationRange} {owner other : String} {b : Allocation}
    {later : List Input} {key : Scope × Trigger} {r : Run Request Binding}
    (left : Allocation.reserve owner ranges = .ok a) (right : Allocation.reserve other ranges = .ok b)
    (lineage : owner = other → log <+: later ∨ later <+: log) (one : (recover a log).history address = some run)
    (two : (recover b later).history key = some r) (equal : run.attempt.invocation = r.attempt.invocation) :
    owner = other ∧ address = key ∧ run = r := by
  have same : owner = other := by
    by_contra distinct; have member := in_assignment one; rw [equal] at member
    exact Set.disjoint_left.mp (Allocation.reserve_disjoint left right distinct) member (in_assignment two)
  subst other; cases Except.ok.inj (left.symm.trans right)
  have unique {xs : List Input} (h : (recover a xs).history address = some run) (k : (recover a xs).history key = some r) :
      address = key ∧ run = r := by
    have eq := (valid a xs).ba.2 address key ⟨run.request, (run.binding, run.attempt)⟩
      ⟨r.request, (r.binding, r.attempt)⟩ (by simp [h]) (by simp [k]) (congrArg UInt64.toNat equal)
    subst key; exact ⟨rfl, Option.some.inj (h.symm.trans k)⟩
  exact ⟨rfl, (lineage rfl).elim (fun h => unique (persists h one) two) (fun h => unique one (persists h two))⟩
/-- Across any two protected cuts, even a lost reply leaves one possible
origin for each invocation reaching a journal. The routes may use different
attempt numbers. Only equal owners need a common promotion history. -/
public theorem protected_origin {ranges : Array InvocationRange} {owner other : String} {b : Allocation}
    {later : List Input} {key : Scope × Trigger} {r : Run Request Binding}
    {before after : AuthorityPromotion.State Input} {x y : Attempt} {calls : List (Invocation Input Reply)}
    (left : Allocation.reserve owner ranges = .ok a) (right : Allocation.reserve other ranges = .ok b)
    (explained : InvocationHistory.Explains (register a) (empty a) calls log) (one : (recover a log).history address = some run)
    (two : (recover b later).history key = some r) (first : log <+: before.protectedLog) (second : later <+: after.protectedLog)
    (ordered : owner = other → Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    (route : x.invocation = run.attempt.invocation) (route' : y.invocation = r.attempt.invocation) (same : x.invocation = y.invocation) :
    owner = other ∧ a = b ∧ address = key ∧ run = r ∧ ∃ i ∈ calls, i.call = ⟨⟨key, r.request⟩, r.binding⟩ := by
  obtain ⟨_, rfl, rfl⟩ := same_invocation left right (fun eq => .inl (AuthorityPromotion.State.preserves_of_steps (ordered eq)).2)
    (persists first one) (persists second two) (route.symm.trans (same.trans route'))
  subst other; exact ⟨rfl, Except.ok.inj (left.symm.trans right), rfl, rfl, originating_call explained one⟩
public theorem unprotected_promotion (a : Allocation) (single : a.first = a.last) :
    let cmd : Bool → Service.Command (Bool × Unit) Unit Unit := fun b => ⟨⟨(b, ()), ()⟩, ()⟩
    let initial : AuthorityPromotion.State _ := ⟨⟨0, [cmd false]⟩, [], List.nil_prefix⟩
    let fresh : Hydra.Semantics.FencedCell.Cell _ := ⟨1, []⟩
    let run : Run Unit Unit := ⟨(), (), ⟨a.first.toUInt64, 0⟩⟩
    initial.CanPromote fresh ∧ (recover a initial.writer.observation).history (false, ()) = some run ∧
      (register a (recover a fresh.observation) (cmd true)).1 = .accepted run :=
  ⟨⟨Nat.zero_lt_one, List.prefix_rfl⟩, (scoped_view_reuses_invocation a single).2.1, (scoped_view_reuses_invocation a single).2.2.1⟩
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
      ∃ current, next = some ((Assignment.mk a (some original)).binding, current) ∧ Relation.ReflTransGen AuthorityPromotion.State.Step before current := by
    induction path with
    | refl => exact ⟨before, rfl, .refl⟩
    | tail _ step ih => obtain ⟨_, rfl, prior⟩ := ih; cases step with | advance h => exact ⟨_, rfl, prior.tail h⟩
  obtain ⟨_, equal, history⟩ := retained steps; cases equal
  exact ⟨Assignment.policy_eq (authorized.1.trans authorized.2), Assignment.policy_eq authorized.2,
    protected_retry stored covered history served candidate⟩

open ConcurrentGrants (Agrees) in
public theorem incompatible_orders (a : Allocation) (single : a.first = a.last) :
    let cmd : Bool → Service.Command (Bool × Unit) Bool Bool := fun b => ⟨⟨(b, ()), false⟩, b⟩
    let calls : List (Invocation _ (Registration Bool Bool)) := [⟨0, cmd false, none⟩, ⟨1, cmd true, none⟩]
    let left := [cmd false, cmd true]; let right := [cmd true, cmd false]
    InvocationHistory.Explains (register a) (empty a) calls left ∧ InvocationHistory.Explains (register a) (empty a) calls right ∧
      (recover a left).history (false, ()) = some ⟨false, false, ⟨a.first.toUInt64, 0⟩⟩ ∧
      (recover a right).history (true, ()) = some ⟨false, true, ⟨a.first.toUInt64, 0⟩⟩ ∧
      (recover a left).history (true, ()) = none ∧ (recover a right).history (false, ()) = none ∧ ¬ (left <+: right ∨ right <+: left) := by
  intro cmd calls left right; have full : ¬ a.last + 1 ≤ a.last := by omega
  refine ⟨⟨calls, ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩, ?_, rfl⟩, ⟨calls.reverse, ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩, ?_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try solve | simp [calls, Agrees] | exact List.Perm.swap _ _ _
  all_goals simp [recover, register, registry, empty, Service.perform, Authority.perform, left, right, cmd, single, full]

end
end AllocationHistory
end Hydra.Protocol.JobsetRegistration
