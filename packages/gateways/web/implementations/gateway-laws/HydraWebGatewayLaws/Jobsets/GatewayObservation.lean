module

public import HydraWeb.Jobsets.Gateway
import HydraFoundationProof.WP
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.Gateway

/-! The gateway checks which registration reached recovery. Whether
the registry remembers that run across a retry is a separate assumption. -/

namespace Hydra.Web.Jobsets.DurableService

open Hydra.Controller.JobsetRunRegistry (Registry Run)

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem pure_ok_iff {α : Type} (a b : α) (u v : Token) :
    (pure a : IO α) u = .ok b v ↔ a = b ∧ u = v := by
  constructor
  · intro h
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok h; vcgen <;> subst_vars <;> rfl
  · rintro ⟨rfl, rfl⟩
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    exact Triple.ok_of (by vcgen)

private theorem throw_ok_false {α : Type} (e : IO.Error) (b : α) (u v : Token) :
    (throw e : IO α) u = .ok b v → False := by
  intro h
  open Hydra.WP Std.WP in set_option experimental.vcgen true in
  apply Triple.of_ok h; vcgen

private theorem baseIO_lift_ok {α : Type} {x : BaseIO α} {a : α} {u v : Token}
    (h : (liftM x : IO α) u = .ok a v) : x u = .mk a v := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok h
  refine Triple.intro fun s hs => ?_
  subst hs
  have hwp := (Spec.lift_BaseIO_EIO (ε := IO.Error) x
    (fun r w => r = a → w = v → x s = .mk a v) (fun _ _ => True)).le_wp s
  rw [BaseIO.wp_apply_eq] at hwp
  apply hwp
  cases hx : x s with
  | mk a' v' => rintro h1 h2; simp [h1, h2]

private theorem baseIO_lift_mpr {α : Type} {x : BaseIO α} {a : α} {u v : Token}
    (h : x u = .mk a v) : (liftM x : IO α) u = .ok a v := by
  open Hydra.WP Std.WP in
  apply Triple.ok_of
  refine Triple.intro fun s hs => ?_
  subst hs
  have hwp := (Spec.lift_BaseIO_EIO (ε := IO.Error) x
    (fun r w => r = a ∧ w = v) (fun _ _ => False)).le_wp s
  rw [BaseIO.wp_apply_eq, h] at hwp
  exact hwp ⟨rfl, rfl⟩

variable {service : DurableService} {wake : DurableReceipt → BaseIO Bool}
  {project name token : String} {force replayed : Bool} {id : Nat} {s t : Token}

/-- The exact command returned a durable registration precisely when
registration accepted the checked receipt, its invocation number matched
and reconciliation was called on that receipt. Its Boolean is immaterial. -/
public theorem registered_iff (valid : ¬ token.trimAscii.isEmpty = true) :
    service.trigger wake project name force (some token) s = .ok (.registered id replayed) t ↔
      ∃ (r : Matched (project, name) token force) (u : Token),
        service.register (project, name) token force s = .ok (.accepted r.val replayed) u ∧
        r.val.attempt.invocation.toNat = id ∧ (wake r.val u).state = t := by
  simp only [trigger, Option.filter, valid, Bool.not_false, ↓reduceIte]
  constructor
  · intro ok
    have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
        (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    obtain ⟨r, u, call, done⟩ := step ok
    cases r with
    | accepted receipt flag =>
      by_cases eq : receipt.scope = (project,name) ∧ receipt.triggerId = token ∧ receipt.force = force
      · simp only [check, dite_eq_left eq] at done
        obtain ⟨_, w, hwake, hd⟩ := step done
        unfold discard at hwake
        obtain ⟨_, w', hwake', hunit⟩ := step hwake
        have hw' : w' = w := ((pure_ok_iff ..).mp hunit).2
        subst hw'
        have hw : (wake receipt u).state = w' :=
          congrArg ST.Out.state (baseIO_lift_ok hwake')
        obtain ⟨heq, rfl⟩ := (pure_ok_iff ..).mp hd
        cases heq
        exact ⟨⟨receipt, eq⟩, u, call, rfl, hw⟩
      · simp only [check, dite_eq_right eq] at done
        exact (throw_ok_false _ _ _ _ done).elim
    | _ =>
      cases (pure_ok_iff ..).mp done |>.1
  · rintro ⟨⟨receipt, eq⟩, u, call, rfl, rfl⟩
    rw [Hydra.WP.EIO.bind_of_ok _ call]
    simp only [check, dite_eq_left eq]
    cases hw : wake receipt u with
    | mk b st =>
      have hlift : (liftM (wake receipt) : IO Bool) u = .ok b st := baseIO_lift_mpr hw
      have hdisc : discard (liftM (wake receipt) : IO Bool) u = .ok () st := by
        have hd : ∀ {α} (x : IO α), discard x = x >>= fun _ => pure PUnit.unit := fun _ => rfl
        rw [hd, Hydra.WP.EIO.bind_of_ok _ hlift]
        exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩
      rw [Hydra.WP.EIO.bind_of_ok _ hdisc]
      exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩

/-- The existing authority returned this run at the configured project,
jobset and occurrence token, with the exact force request and successful
decoding. No fresh profile resolution or admission is assumed. -/
public def Retained (service : DurableService) (scope : Scope) (token : String) (force : Bool)
    (r : DurableReceipt) (s t : Token) : Prop :=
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
  rw [Hydra.WP.EIO.bind_of_ok _ lookup]
  simp only [ByteArray.ext same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [Hydra.WP.EIO.bind_of_ok _ decoded]
  exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩

/-- The underlying registry a service uses, independently of the
configured producer resolver or current jobset selection. -/
public def Uses (service : DurableService) (registry : Registry ByteArray ByteArray ByteArray ByteArray) :
    Prop := service.registry = registry

/-- Recover the actual registry used by the configured service. -/
public theorem opened {jobsets registry resolve}
    (opened : openDurable jobsets registry resolve s = .ok service t) :
    service.Uses registry := by
  unfold openDurable at opened
  split at opened
  case isTrue =>
    exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok opened; vcgen
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  obtain ⟨_, _, _, created⟩ := step opened
  have hok : service.registry = registry := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok created; vcgen; subst_vars; rfl
  exact hok

/-- The existing scope representation at the registry call. -/
public def scopeBytes (scope : Scope) : ByteArray := encode scope

/-- The existing trigger request representation at the registry call. -/
public def forceBytes (force : Bool) : ByteArray := encode force

/-- The selected configuration and exact result of the resolver call
between an empty lookup and a registration attempt. -/
public def Candidate (service : DurableService) (scope : Scope) (bytes : ByteArray)
    (s t : Token) : Prop :=
  ∃ jobset producer,
    service.jobsets.find? (fun j => (j.project, j.name) == scope) = some jobset ∧
    service.resolve jobset s = .ok producer t ∧
    service.candidate ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩ = .ok bytes

/-- Additional metadata does not wrap or redirect registry calls. -/
public theorem Uses.withField {registry} (uses : service.Uses registry) (name value validate) :
    (service.withField name value validate).Uses registry := uses

/-- A binding constructed from the service's selected jobset and actual resolver. -/
public def Resolved (service : DurableService) (scope : Scope) (binding : LaunchBinding)
    (s t : Token) : Prop :=
  ∃ jobset producer,
    service.jobsets.find? (fun j => (j.project, j.name) == scope) = some jobset ∧
    service.resolve jobset s = .ok producer t ∧
    binding = ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩

/-- Build the resolution premise from the exact jobset and resolver supplied at open. -/
public theorem opened_resolved {jobsets registry resolve scope jobset producer} {u v : Token}
    (opened : openDurable jobsets registry resolve s = .ok service t)
    (chosen : jobsets.find? (fun j => (j.project, j.name) == scope) = some jobset)
    (resolved : resolve jobset u = .ok producer v) :
    service.Resolved scope ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩ u v := by
  unfold openDurable at opened
  split at opened
  case isTrue =>
    exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok opened; vcgen
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  obtain ⟨_, _, _, created⟩ := step opened
  have hok : service.jobsets = jobsets ∧ service.resolve = resolve := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok created; vcgen <;> subst_vars <;> rfl
  exact ⟨_, _, hok.1 ▸ chosen, hok.2 ▸ resolved, rfl⟩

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
  have configured : (service.withField name value validate).extension = some (name, value, validate) := rfl
  have valid : producer.operation.all Evaluator.Profiles.validOperation = true := by
    by_contra bad
    simp [candidate, bad] at ok
    cases ok
  simp only [candidate, valid, ↓reduceIte, configured, bind, Except.bind] at ok
  split at ok
  · cases ok
  · rename_i fields original
    split at ok
    · cases ok
    · rename_i disjoint
      split at ok
      · cases ok
      · rename_i done checked
        cases done
        cases ok
        exact ⟨_, fields, ⟨jobset, producer, chosen, resolved, rfl⟩, original,
          by simpa using disjoint, checked, rfl⟩

/-- Registration refuses malformed operation tokens before submission, including
on extended services. The resolver itself is trusted to leave registration alone.
A disabled jobset can also stop before resolution. -/
public theorem invalid_operation {scope : Scope} {registry binding operation} {u v : Token}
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
  erw [Hydra.WP.EIO.bind_of_ok _ miss]
  simp only [found]
  split
  · left; open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
  · right
    erw [Hydra.WP.EIO.bind_of_ok _ resolved]
    split
    · open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.exists_error_of (by vcgen)
    · have hcand : service.candidate ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩ =
          .error "invalid retained evaluation operation token" := by
        simp [given, candidate, malformed]; rfl
      rw [hcand]
      open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.exists_error_of (by vcgen <;> simp_all)

/-- A positive trigger obtained its run by a scoped lookup or a scoped
Ensure after an empty lookup. Fresh replies must return the actual candidate.
A raced replay may return the binding from a different resolver. -/
@[expose] public def Recorded (service : DurableService) (registry : Registry ByteArray ByteArray ByteArray ByteArray)
    (scope : Scope) (token : String) (force replayed : Bool) (run : Run ByteArray ByteArray)
    (s t : Token) : Prop :=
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
  | none =>
    rw [text] at ok
    exact (throw_ok_false _ _ _ _ ok).elim
  | some str =>
    rw [text] at ok
    simp only at ok ⊢
    cases d : Lean.Json.parse str >>= Lean.fromJson? (α := α) with
    | error =>
      rw [d] at ok
      exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in
      apply Triple.of_ok ok; vcgen; simp_all
    | ok value =>
      rw [d] at ok
      have hok : value = x ∧ s = t := by
        open Hydra.WP Std.WP in set_option experimental.vcgen true in
        apply Triple.of_ok ok; vcgen <;> simp_all
      obtain ⟨rfl, rfl⟩ := hok
      refine ⟨rfl, fun _ => ?_⟩
      open Hydra.WP Std.WP in set_option experimental.vcgen true in
      exact Triple.ok_of (by vcgen <;> simp_all)

private theorem receipt_ok {scope : Scope} {r : DurableReceipt} {run}
    (ok : receipt scope token run s = .ok r t) : s = t ∧ Decodes scope token run r := by
  unfold receipt at ok
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  obtain ⟨request, _, decodedRequest, next⟩ := step ok
  obtain ⟨binding, _, decodedBinding, done⟩ := step next
  obtain ⟨rfl, req⟩ := decode_ok decodedRequest
  obtain ⟨rfl, data⟩ := decode_ok decodedBinding
  obtain ⟨hrec, rfl⟩ := (pure_ok_iff ..).mp done
  cases hrec
  refine ⟨rfl, rfl, fun u => ?_⟩
  unfold receipt
  rw [Hydra.WP.EIO.bind_of_ok _ (req u), Hydra.WP.EIO.bind_of_ok _ (data u)]
  exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩

private abbrev Returns {α} (act : IO α) (x : α) (s t : Token) := act s = .ok x t

/-- The registration attempt identifier is taken from the registry run. -/
public theorem Decodes.attempt {scope token run r} (ok : Decodes scope token run r) :
    r.attempt = run.attempt := ok.1

/-- Exact registry calls behind any successful durable registration. -/
public theorem register_recorded {scope : Scope} {r : DurableReceipt} {registry}
    (uses : service.Uses registry)
    (ok : service.register scope token force s = .ok (.accepted r replayed) t) :
    ∃ run, Recorded service registry scope token force replayed run s t ∧ Decodes scope token run r := by
  cases uses
  unfold register at ok
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  split at ok
  case isTrue =>
    obtain ⟨_, _, hthrow, _⟩ := step ok
    exact (throw_ok_false _ _ _ _ hthrow).elim
  obtain ⟨prior, u, lookup, rest⟩ := step ok
  cases prior with
  | some run =>
    simp only at rest
    split at rest
    case isTrue => cases (pure_ok_iff ..).mp rest |>.1
    rename_i agrees
    obtain ⟨_, _, read, done⟩ := step rest
    obtain ⟨hacc, rfl⟩ := (pure_ok_iff ..).mp done
    cases hacc
    obtain ⟨rfl, decodes⟩ := receipt_ok read
    exact ⟨run, ⟨by simpa [forceBytes] using agrees, .inl ⟨lookup, rfl⟩⟩, decodes⟩
  | none =>
    simp only at rest
    change Returns _ _ u t at rest
    split at rest
    case h_2 => exact (pure_ok_iff ..).mp rest |>.1 |> fun h => by cases h
    rename_i jobset found
    split at rest
    case isTrue => exact (pure_ok_iff ..).mp rest |>.1 |> fun h => by cases h
    obtain ⟨producer, resolved, resolve, afterResolve⟩ := step rest
    split at afterResolve
    case isTrue =>
      obtain ⟨_, _, hthrow, _⟩ := step afterResolve
      exact (throw_ok_false _ _ _ _ hthrow).elim
    split at afterResolve
    case isTrue =>
      obtain ⟨_, _, hthrow, _⟩ := step afterResolve
      exact (throw_ok_false _ _ _ _ hthrow).elim
    obtain ⟨proposal, z, prepared, submitted⟩ := step afterResolve
    have result : service.candidate ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩ = .ok proposal ∧ resolved = z := by
      cases h : service.candidate ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩ with
      | error msg =>
        rw [h] at prepared
        exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in
        apply Triple.of_ok prepared; vcgen; simp_all
      | ok bytes =>
        rw [h] at prepared
        open Hydra.WP Std.WP in set_option experimental.vcgen true in
        have hok : bytes = proposal ∧ resolved = z := by
          apply Triple.of_ok prepared; vcgen <;> simp_all
        exact ⟨congrArg Except.ok hok.1, hok.2⟩
    obtain ⟨matchesCandidate,rfl⟩ := result
    obtain ⟨recorded, v, ensure, post⟩ := step submitted
    cases recorded with
    | conflict | exhausted =>
      cases (pure_ok_iff ..).mp post |>.1
    | accepted run =>
      simp only at post
      split at post
      case isFalse =>
        obtain ⟨_, _, hthrow, _⟩ := step post
        exact (throw_ok_false _ _ _ _ hthrow).elim
      rename_i same
      simp at same
      obtain ⟨_, w2, read, done⟩ := step post
      obtain ⟨hacc, rfl⟩ := (pure_ok_iff ..).mp done
      cases hacc
      obtain ⟨rfl, decodes⟩ := receipt_ok read
      exact ⟨run, ⟨same.1, .inr ⟨u, resolved, _, lookup,
        ⟨jobset, producer, found, resolve, matchesCandidate⟩, ensure, fun _ => same.2⟩⟩, decodes⟩
    | replayed run =>
      simp only at post
      split at post
      case isFalse =>
        obtain ⟨_, _, hthrow, _⟩ := step post
        exact (throw_ok_false _ _ _ _ hthrow).elim
      rename_i same
      simp at same
      obtain ⟨_, w2, read, done⟩ := step post
      obtain ⟨hacc, rfl⟩ := (pure_ok_iff ..).mp done
      cases hacc
      obtain ⟨rfl, decodes⟩ := receipt_ok read
      exact ⟨run, ⟨same, .inr ⟨u, resolved, _, lookup,
        ⟨jobset, producer, found, resolve, matchesCandidate⟩, ensure, by simp⟩⟩, decodes⟩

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
    (lookup : registry.lookup (scopeBytes (project,name)) token.toUTF8 s = .ok (some run) t)
    (changed : run.request.data ≠ (forceBytes force).data) :
    service.trigger wake project name force (some token) s = .ok .triggerConflict t := by
  cases uses
  unfold scopeBytes at lookup
  have refused : service.register (project,name) token force s = .ok .conflict t := by
    simp only [register, valid, Bool.false_eq_true, ↓reduceIte]
    rw [Hydra.WP.EIO.bind_of_ok _ lookup]
    unfold forceBytes at changed
    simp only [bne_iff_ne, ne_eq, changed, not_false_eq_true, ↓reduceIte]
    exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩
  simp only [trigger, Option.filter, valid, Bool.not_false, ↓reduceIte]
  rw [Hydra.WP.EIO.bind_of_ok _ refused]
  open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)

end Hydra.Web.Jobsets.DurableService
