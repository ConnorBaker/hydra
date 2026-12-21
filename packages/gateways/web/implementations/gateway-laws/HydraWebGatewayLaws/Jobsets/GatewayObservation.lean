module

public import HydraWeb.Jobsets.Gateway
public import HydraFoundationProof.WP
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.Gateway

/-! The gateway checks which registration reached recovery. Whether
the registry remembers that run across a retry is a separate assumption. -/

namespace Hydra.Web.Jobsets.DurableService

open Hydra.Controller.JobsetRunRegistry (Registry Run)

open Hydra.WP Std.WP

variable {service : DurableService} {wake : DurableReceipt → BaseIO Bool}
  {project name token : String} {force replayed : Bool} {id : Nat} {s t : World}

section
set_option experimental.vcgen true

/-- The exact command returned a durable registration precisely when
registration accepted the checked receipt, its invocation number matched
and reconciliation was called on that receipt. Its Boolean is immaterial. -/
public theorem registered_iff (valid : ¬ token.trimAscii.isEmpty = true) :
    service.trigger wake project name force (some token) s = .ok (.registered id replayed) t ↔
      ∃ (r : Matched (project, name) token force) (u : World),
        service.register (project, name) token force s = .ok (.accepted r.val replayed) u ∧
        r.val.attempt.invocation.toNat = id ∧ (wake r.val u).state = t := by
  simp only [trigger, Option.filter, valid, Bool.not_false, ↓reduceIte]
  constructor
  · intro ok
    apply Triple.of_ok ok
    simp only [check]
    vcgen <;> simp_all only
    all_goals try contradiction
    · have hchk := ‹(if h : _ then some _ else none) = some _›
      split at hchk
      · cases hchk
        cases ‹Jobset.TriggerResult.registered _ _ = Jobset.TriggerResult.registered id replayed›
        exact ⟨⟨_, ‹_›⟩, _, rfl, rfl, by rw [‹wake _ _ = _›]⟩
      · cases hchk
  · rintro ⟨⟨receipt, eq⟩, u, call, rfl, rfl⟩
    rw [EIO.bind_of_ok _ call]
    simp only [check, dite_eq_left eq]
    rw [EIO.bind_of_ok _ (EIO.discard_ok_iff.mpr ⟨(wake receipt u).val, EIO.lift_BaseIO_eq _ u⟩),
      EIO.pure_eq]

/-- The existing authority returned this run at the configured project,
jobset and occurrence token, with the exact force request and successful
decoding. No fresh profile resolution or admission is assumed. -/
public def Retained (service : DurableService) (scope : Scope) (token : String) (force : Bool)
    (r : DurableReceipt) (s t : World) : Prop :=
  ∃ run u, service.registry.lookup (encode scope) token.toUTF8 s = .ok (some run) u ∧
    run.request.data = (encode force).data ∧ receipt scope token run u = .ok r t

/-- A retained exact submission replays directly through registration,
including when the jobset is disabled or absent in the new configuration. -/
public theorem register_retained {scope : Scope} {r : DurableReceipt}
    (valid : ¬ token.trimAscii.isEmpty = true)
    (saved : service.Retained scope token force r s t) :
    service.register scope token force s = .ok (.accepted r true) t := by
  obtain ⟨run, u, lookup, same, decoded⟩ := saved
  simp only [register, valid, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ lookup]
  simp only [ByteArray.ext same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ decoded, EIO.pure_eq]

/-- The underlying registry a service uses, independently of the
configured producer resolver or current jobset selection. -/
public def Uses (service : DurableService) (registry : Registry ByteArray ByteArray ByteArray ByteArray) :
    Prop := service.registry = registry

private theorem openDurable_fields {jobsets registry resolve}
    (opened : openDurable jobsets registry resolve s = .ok service t) :
    service.registry = registry ∧ service.jobsets = jobsets ∧ service.resolve = resolve := by
  apply Triple.of_ok opened
  unfold openDurable
  vcgen <;> simp_all <;> subst_vars <;> rfl

/-- Recover the actual registry used by the configured service. -/
public theorem opened {jobsets registry resolve}
    (opened : openDurable jobsets registry resolve s = .ok service t) :
    service.Uses registry :=
  (openDurable_fields opened).1

/-- The existing scope representation at the registry call. -/
public def scopeBytes (scope : Scope) : ByteArray := encode scope

/-- The existing trigger request representation at the registry call. -/
public def forceBytes (force : Bool) : ByteArray := encode force

/-- The selected configuration and exact result of the resolver call
between an empty lookup and a registration attempt. -/
public def Candidate (service : DurableService) (scope : Scope) (bytes : ByteArray)
    (s t : World) : Prop :=
  ∃ jobset producer,
    service.jobsets.find? (fun j => (j.project, j.name) == scope) = some jobset ∧
    service.resolve jobset s = .ok producer t ∧
    service.candidate ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩ = .ok bytes

/-- Additional metadata does not wrap or redirect registry calls. -/
public theorem Uses.withField {registry} (uses : service.Uses registry) (name value validate) :
    (service.withField name value validate).Uses registry := uses

/-- A binding constructed from the service's selected jobset and actual resolver. -/
public def Resolved (service : DurableService) (scope : Scope) (binding : LaunchBinding)
    (s t : World) : Prop :=
  ∃ jobset producer,
    service.jobsets.find? (fun j => (j.project, j.name) == scope) = some jobset ∧
    service.resolve jobset s = .ok producer t ∧
    binding = ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩

/-- Build the resolution premise from the exact jobset and resolver supplied at open. -/
public theorem opened_resolved {jobsets registry resolve scope jobset producer} {u v : World}
    (opened : openDurable jobsets registry resolve s = .ok service t)
    (chosen : jobsets.find? (fun j => (j.project, j.name) == scope) = some jobset)
    (resolved : resolve jobset u = .ok producer v) :
    service.Resolved scope ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩ u v :=
  have ⟨_, hj, hr⟩ := openDurable_fields opened
  ⟨_, _, hj ▸ chosen, hr ▸ resolved, rfl⟩

/-- An extension does not change which jobset or resolver supplies the launch binding. -/
public theorem Resolved.withField {scope binding} (resolved : service.Resolved scope binding s t)
    (name value validate) : (service.withField name value validate).Resolved scope binding s t :=
  resolved

open Lean in
/-- A candidate on a configured service adds exactly one disjoint field,
passes preflight on that object, and uses its entire encoding. -/
public theorem Candidate.withField {name value validate scope bytes}
    (prepared : (service.withField name value validate).Candidate scope bytes s t) :
    ∃ binding fields, service.Resolved scope binding s t ∧
      (toJson binding).getObj? =
        .ok fields ∧ fields.contains name = false ∧
      let enriched := Json.obj (fields.insert name value)
      validate enriched = .ok () ∧ bytes = enriched.compress.toUTF8 := by
  obtain ⟨jobset, producer, chosen, resolved, ok⟩ := prepared
  have valid : producer.operation.all Evaluator.Profiles.validOperation = true := by
    by_contra bad; simp [candidate, bad] at ok; cases ok
  simp only [candidate, valid, ↓reduceIte, show (service.withField name value validate).extension =
    some (name, value, validate) from rfl, bind, Except.bind] at ok
  split at ok; · cases ok
  next fields original =>
    split at ok; · cases ok
    next disjoint =>
      split at ok; · cases ok
      next done checked =>
        cases done; cases ok
        exact ⟨_, fields, ⟨jobset, producer, chosen, resolved, rfl⟩, original,
          by simpa using disjoint, checked, rfl⟩

/-- Registration refuses malformed operation tokens before submission, including
on extended services. The resolver itself is trusted to leave registration alone.
A disabled jobset can also stop before resolution. -/
public theorem invalid_operation {scope : Scope} {registry binding operation} {u v : World}
    (uses : service.Uses registry) (valid : ¬ token.trimAscii.isEmpty = true)
    (miss : registry.lookup (scopeBytes scope) token.toUTF8 s = .ok none u)
    (resolved : service.Resolved scope binding u v)
    (given : binding.producer.operation = some operation)
    (malformed : Evaluator.Profiles.validOperation operation = false) :
    service.register scope token force s = .ok .disabled u ∨
    ∃ cause, service.register scope token force s = .error cause v := by
  cases uses
  obtain ⟨jobset, producer, found, resolved, rfl⟩ := resolved
  change producer.operation = _ at given
  unfold scopeBytes at miss
  simp only [register, valid, Bool.false_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ miss]; simp only [found]
  split
  · exact .inl (EIO.pure_eq _ _)
  · right; erw [EIO.bind_of_ok _ resolved]
    split; · exact ⟨_, EIO.bind_throw_eq _ _ _⟩
    split; · exact ⟨_, EIO.bind_throw_eq _ _ _⟩
    have hcand : service.candidate ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩ =
        .error "invalid retained evaluation operation token" := by
      simp [given, candidate, malformed]; rfl
    rw [hcand, IO.ofExcept_eq]; exact ⟨_, EIO.bind_throw_eq _ _ _⟩

/-- A positive trigger obtained its run by a scoped lookup or a scoped
Ensure after an empty lookup. Fresh replies must return the actual candidate.
A raced replay may return the binding from a different resolver. -/
@[expose] public def Recorded (service : DurableService) (registry : Registry ByteArray ByteArray ByteArray ByteArray)
    (scope : Scope) (token : String) (force replayed : Bool) (run : Run ByteArray ByteArray)
    (s t : World) : Prop :=
  run.request.data = (forceBytes force).data ∧
  ((registry.lookup (scopeBytes scope) token.toUTF8 s = .ok (some run) t ∧ replayed = true) ∨
   (∃ u v candidate, registry.lookup (scopeBytes scope) token.toUTF8 s = .ok none u ∧
      service.Candidate scope candidate u v ∧
      registry.ensure (scopeBytes scope) token.toUTF8 (forceBytes force) candidate v =
        .ok (if replayed then .replayed run else .accepted run) t ∧
      (replayed = false → run.binding.data = candidate.data)))

/-- Original decoding at the gateway. It is independent of later jobset configuration. -/
public def Decodes (scope : Scope) (token : String) (run : Run ByteArray ByteArray)
    (r : DurableReceipt) : Prop := r.attempt = run.attempt ∧ ∀ u, receipt scope token run u = .ok r u

private theorem decode_ok {α} [Lean.FromJson α] {bytes : ByteArray} {x : α}
    (ok : decode bytes s = .ok x t) : s = t ∧ ∀ u, decode bytes u = .ok x u := by
  unfold decode at *
  cases text : String.fromUTF8? bytes with
  | none => rw [text] at ok; exact (EIO.throw_ok_absurd ok).elim
  | some str =>
    rw [text] at ok
    simp only at ok ⊢
    obtain ⟨d, rfl⟩ := IO.ofExcept_ok ok
    exact ⟨rfl, fun _ => IO.ofExcept_ok_iff.mpr ⟨d, rfl⟩⟩

private theorem receipt_ok {scope : Scope} {r : DurableReceipt} {run}
    (ok : receipt scope token run s = .ok r t) : s = t ∧ Decodes scope token run r := by
  apply Triple.of_ok ok; unfold receipt; vcgen <;> subst_vars
  · exact (decode_ok ‹decode run.request _ = _›).1.trans (decode_ok ‹decode run.binding _ = _›).1
  · refine ⟨rfl, fun u => ?_⟩; unfold receipt
    rw [EIO.bind_of_ok _ ((decode_ok ‹decode run.request _ = _›).2 u),
      EIO.bind_of_ok _ ((decode_ok ‹decode run.binding _ = _›).2 u), EIO.pure_eq]

/-- The registration attempt identifier is taken from the registry run. -/
public theorem Decodes.attempt {scope token run r} (ok : Decodes scope token run r) :
    r.attempt = run.attempt := ok.1

/-- Exact registry calls behind any successful durable registration. -/
public theorem register_recorded {scope : Scope} {r : DurableReceipt} {registry}
    (uses : service.Uses registry)
    (ok : service.register scope token force s = .ok (.accepted r replayed) t) :
    ∃ run, Recorded service registry scope token force replayed run s t ∧ Decodes scope token run r := by
  cases uses
  apply Triple.of_ok ok
  unfold register
  vcgen <;> subst_vars <;> simp_all [Bool.and_eq_true, beq_iff_eq]
  · obtain ⟨rfl, decodes⟩ := receipt_ok ‹receipt _ _ _ _ = _›
    exact ⟨_, ⟨‹_›, .inl ⟨‹service.registry.lookup _ _ _ = _›, rfl⟩⟩, decodes⟩
  all_goals
    have hnone := Option.eq_none_iff_forall_ne_some.mpr ‹∀ previous : Run ByteArray ByteArray, ¬ _ = some previous›
    have hlook := ‹service.registry.lookup _ _ _ = EST.Out.ok _ _›
    rw [hnone] at hlook
    obtain ⟨rfl, decodes⟩ := receipt_ok ‹receipt _ _ _ _ = _›
    refine ⟨_, ⟨by unfold forceBytes; grind, .inr ⟨_, _, _, hlook,
      ⟨_, _, by assumption, by assumption, by assumption⟩, by assumption, fun _ => by grind⟩⟩, decodes⟩

end

/-- A subsequent lookup of that same raw run, possibly in a newly opened
service, reconstitutes the same decoded receipt. -/
public theorem retained_of_lookup {registry : Registry ByteArray ByteArray ByteArray ByteArray}
    {scope run r} (uses : service.Uses registry)
    (lookup : registry.lookup (scopeBytes scope) token.toUTF8 s = .ok (some run) t)
    (same : run.request.data = (forceBytes force).data)
    (decoded : Decodes scope token run r) :
    service.Retained scope token force r s t := by
  cases uses
  exact ⟨run, t, lookup, same, decoded.2 t⟩

/-- A different request encoding conflicts on lookup alone, before decoding
the binding or consulting the current configuration. -/
public theorem conflict_of_lookup {registry : Registry ByteArray ByteArray ByteArray ByteArray}
    {run} (uses : service.Uses registry) (valid : ¬ token.trimAscii.isEmpty = true)
    (lookup : registry.lookup (scopeBytes (project, name)) token.toUTF8 s = .ok (some run) t)
    (changed : run.request.data ≠ (forceBytes force).data) :
    service.trigger wake project name force (some token) s = .ok .triggerConflict t := by
  cases uses
  unfold scopeBytes at lookup
  unfold forceBytes at changed
  simp only [trigger, Option.filter, valid, Bool.not_false, ↓reduceIte, register, Bool.false_eq_true]
  rw [bind_assoc, EIO.bind_of_ok _ lookup]
  simp [bne_iff_ne, changed, EIO.pure_eq]

end Hydra.Web.Jobsets.DurableService
