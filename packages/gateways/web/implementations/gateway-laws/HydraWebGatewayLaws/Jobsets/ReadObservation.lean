module

public import HydraWeb.Jobsets.Gateway
public import HydraWeb.Jobsets.ReadDetail
public import HydraFoundationProof.WP
public import HydraRegistryLaws.Protocol.JobsetRegistryRead
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraWebGatewayLaws.Jobsets.Remote
import all HydraJobsetApi.Service.Types
import all HydraRegistryApi.JobsetRunRegistry
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.Gateway
import all HydraWeb.Jobsets.ReadDetail
import all HydraWeb.Jobsets.Verdict

/-! Gateway registration, read-detail/history observations, and historical
reads in the direct reserved publication branch. -/

namespace Hydra.Web.Jobsets.DurableService

open Hydra.Controller.JobsetRunRegistry (Registry Run)
open Hydra.WP Std.WP

section Gateway

variable {service : DurableService} {wake : DurableReceipt → BaseIO Bool}
  {project name token : String} {force replayed : Bool} {id : Nat} {s t u : World}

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
    apply Triple.of_ok ok; simp only [check]; vcgen <;> simp_all only
    all_goals try contradiction
    have hchk := ‹(if h : _ then some _ else none) = some _›
    split at hchk
    · cases hchk; cases ‹Jobset.TriggerResult.registered _ _ = Jobset.TriggerResult.registered id replayed›
      exact ⟨⟨_, ‹_›⟩, _, rfl, rfl, by rw [‹wake _ _ = _›]⟩
    · cases hchk
  · rintro ⟨⟨receipt, eq⟩, u, call, rfl, rfl⟩
    rw [EIO.bind_of_ok _ call]; simp only [check, dite_eq_left eq]
    rw [EIO.bind_of_ok _ (EIO.discard_ok_iff.mpr ⟨(wake receipt u).val, EIO.lift_BaseIO_eq _ u⟩), EIO.pure_eq]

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
    (valid : ¬ token.trimAscii.isEmpty = true) (saved : service.Retained scope token force r s t) :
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
  apply Triple.of_ok opened; unfold openDurable; vcgen <;> simp_all <;> subst_vars <;> rfl

/-- Recover the actual registry used by the configured service. -/
public theorem opened {jobsets registry resolve}
    (opened : openDurable jobsets registry resolve s = .ok service t) : service.Uses registry :=
  (openDurable_fields opened).1

/-- The existing scope representation at the registry call. -/
public def scopeBytes (scope : Scope) : ByteArray := encode scope

/-- The existing trigger request representation at the registry call. -/
public def forceBytes (force : Bool) : ByteArray := encode force

/-- The selected configuration and exact result of the resolver call
between an empty lookup and a registration attempt. -/
public def Candidate (service : DurableService) (scope : Scope) (bytes : ByteArray) (s t : World) : Prop :=
  ∃ jobset producer,
    service.jobsets.find? (fun j => (j.project, j.name) == scope) = some jobset ∧
    service.resolve jobset s = .ok producer t ∧
    service.candidate ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩ = .ok bytes

/-- Additional metadata does not wrap or redirect registry calls. -/
public theorem Uses.withField {registry} (uses : service.Uses registry) (name value validate) :
    (service.withField name value validate).Uses registry := uses

/-- A binding constructed from the service's selected jobset and actual resolver. -/
public def Resolved (service : DurableService) (scope : Scope) (binding : LaunchBinding) (s t : World) : Prop :=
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
  have ⟨_, hj, hr⟩ := openDurable_fields opened; ⟨_, _, hj ▸ chosen, hr ▸ resolved, rfl⟩

/-- An extension does not change which jobset or resolver supplies the launch binding. -/
public theorem Resolved.withField {scope binding} (resolved : service.Resolved scope binding s t)
    (name value validate) : (service.withField name value validate).Resolved scope binding s t := resolved

open Lean in
/-- A candidate on a configured service adds exactly one disjoint field,
passes preflight on that object, and uses its entire encoding. -/
public theorem Candidate.withField {name value validate scope bytes}
    (prepared : (service.withField name value validate).Candidate scope bytes s t) :
    ∃ binding fields, service.Resolved scope binding s t ∧
      (toJson binding).getObj? = .ok fields ∧ fields.contains name = false ∧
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
        exact ⟨_, fields, ⟨jobset, producer, chosen, resolved, rfl⟩, original, by simp [disjoint], checked, rfl⟩

/-- Registration refuses malformed operation tokens before submission, including
on extended services. The resolver itself is trusted to leave registration alone.
A disabled jobset can also stop before resolution. -/
public theorem invalid_operation {scope : Scope} {registry binding operation} {u v : World}
    (uses : service.Uses registry) (valid : ¬ token.trimAscii.isEmpty = true)
    (miss : registry.lookup (scopeBytes scope) token.toUTF8 s = .ok none u)
    (resolved : service.Resolved scope binding u v) (given : binding.producer.operation = some operation)
    (malformed : Evaluator.Profiles.validOperation operation = false) :
    service.register scope token force s = .ok .disabled u ∨
    ∃ cause, service.register scope token force s = .error cause v := by
  cases uses; obtain ⟨jobset, producer, found, resolved, rfl⟩ := resolved
  change producer.operation = _ at given; unfold scopeBytes at miss
  simp only [register, valid, Bool.false_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ miss]; simp only [found]
  split
  · exact .inl (EIO.pure_eq _ _)
  · right; erw [EIO.bind_of_ok _ resolved]
    split; · exact ⟨_, EIO.bind_throw_eq _ _ _⟩
    split; · exact ⟨_, EIO.bind_throw_eq _ _ _⟩
    have hcand : service.candidate ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩ =
        .error "invalid retained evaluation operation token" := by simp [given, candidate, malformed]; rfl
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
  | some _ =>
    rw [text] at ok; simp only at ok ⊢; obtain ⟨d, rfl⟩ := IO.ofExcept_ok ok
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
    (uses : service.Uses registry) (ok : service.register scope token force s = .ok (.accepted r replayed) t) :
    ∃ run, Recorded service registry scope token force replayed run s t ∧ Decodes scope token run r := by
  cases uses; apply Triple.of_ok ok; unfold register; vcgen <;> subst_vars <;> simp_all [Bool.and_eq_true, beq_iff_eq]
  · obtain ⟨rfl, decodes⟩ := receipt_ok ‹receipt _ _ _ _ = _›
    exact ⟨_, ⟨‹_›, .inl ⟨‹service.registry.lookup _ _ _ = _›, rfl⟩⟩, decodes⟩
  all_goals
    have hnone := Option.eq_none_iff_forall_ne_some.mpr ‹∀ previous : Run ByteArray ByteArray, ¬ _ = some previous›
    have hlook := ‹service.registry.lookup _ _ _ = EST.Out.ok _ _›; rw [hnone] at hlook
    obtain ⟨rfl, decodes⟩ := receipt_ok ‹receipt _ _ _ _ = _›
    refine ⟨_, ⟨by unfold forceBytes; grind, .inr ⟨_, _, _, hlook,
      ⟨_, _, by assumption, by assumption, by assumption⟩, by assumption, fun _ => by grind⟩⟩, decodes⟩

end

/-- A subsequent lookup of that same raw run, possibly in a newly opened
service, reconstitutes the same decoded receipt. -/
public theorem retained_of_lookup {registry : Registry ByteArray ByteArray ByteArray ByteArray}
    {scope run r} (uses : service.Uses registry)
    (lookup : registry.lookup (scopeBytes scope) token.toUTF8 s = .ok (some run) t)
    (same : run.request.data = (forceBytes force).data) (decoded : Decodes scope token run r) :
    service.Retained scope token force r s t := by
  cases uses; exact ⟨run, t, lookup, same, decoded.2 t⟩

/-- A different request encoding conflicts on lookup alone, before decoding
the binding or consulting the current configuration. -/
public theorem conflict_of_lookup {registry : Registry ByteArray ByteArray ByteArray ByteArray}
    {run} (uses : service.Uses registry) (valid : ¬ token.trimAscii.isEmpty = true)
    (lookup : registry.lookup (scopeBytes (project, name)) token.toUTF8 s = .ok (some run) t)
    (changed : run.request.data ≠ (forceBytes force).data) :
    service.trigger wake project name force (some token) s = .ok .triggerConflict t := by
  cases uses; unfold scopeBytes at lookup; unfold forceBytes at changed
  simp only [trigger, Option.filter, valid, Bool.not_false, ↓reduceIte, register, Bool.false_eq_true]
  rw [bind_assoc, EIO.bind_of_ok _ lookup]; simp [bne_iff_ne, changed, EIO.pure_eq]

end Gateway

section Read

variable {service : DurableService} {scope : Scope} {run : Run ByteArray ByteArray}
  {s t u : World} {reader : (r : DurableReceipt) → IO (Displayed r)}

section
set_option experimental.vcgen true

/-- A missing detail cannot be a successful read of a configured scope. -/
public theorem absent {jobs p n} (miss : service.readDetail jobs reader p n s = .ok none t) :
    jobs.find? (fun j => (j.project, j.name) == (p, n)) = none := by
  apply Triple.of_ok miss; unfold readDetail
  cases jobs.find? (fun j => (j.project, j.name) == (p, n))
  · vcgen
  · simp only [Option.mapM, map_eq_pure_bind, bind_assoc, pure_bind]; vcgen <;> grind

/-- A present detail uses the exact run returned by the scoped latest read.
Re-reading the same encoded row preserves its source across reconfiguration. -/
public theorem detail_origin {registry jobs trigger p n detail}
    (uses : service.Uses registry) (raw : registry.latest (scopeBytes (p,n)) s = .ok (some (trigger, run)) u)
    (shown : service.readDetail jobs reader p n s = .ok (some detail) t) :
    ∃ shownRun, detail.latest = some shownRun ∧ shownRun.id = run.attempt.invocation.toNat ∧
      ∀ token original, trigger = String.toUTF8 token → Decodes (p,n) token run original →
        shownRun.source = original.binding.source := by
  cases uses; apply Triple.of_ok shown; unfold readDetail latest
  simp only [Option.mapM, map_eq_pure_bind, bind_assoc, pure_bind]; vcgen <;> subst_vars
  · unfold scopeBytes at raw; rw [raw] at *; cases ‹_ = EST.Out.ok none _›
  · unfold scopeBytes at raw
    have hlat := ‹service.registry.latest (encode (p, n)) s = EST.Out.ok (some (_, _)) _›
    rw [raw] at hlat; cases hlat
    have hhit := ‹readReceipt (p, n) (trigger, run) u = _›; unfold readReceipt at hhit; dsimp only at hhit
    cases same : String.fromUTF8? trigger with
    | none => rw [same] at hhit; exact (EIO.throw_ok_absurd hhit).elim
    | some tok =>
      rw [same] at hhit; have dec := (receipt_ok hhit).2
      let hr : { run : Jobset.Run // run.id = _ ∧ run.source = _ } := ‹_›; cases ‹some _ = some detail›
      refine ⟨_, rfl, hr.property.1.trans (congrArg (·.invocation.toNat) dec.attempt), fun token original eq old => ?_⟩
      subst trigger; obtain ⟨_, rfl⟩ := by simpa [String.fromUTF8?] using same
      cases (dec.2 u).symm.trans (old.2 u); exact hr.property.2
  · cases ‹none = some detail›

/-- Exact successful historical reads. The selected page, checked handle
and observation of the original receipt lead to one reply. The registry
still has to implement scoped pages and preserve its committed bindings. -/
public theorem history_iff {jobs p n epoch id detail} :
    service.readHistory jobs reader p n epoch id s = .ok (some detail) t ↔
      jobs.any (fun job => (job.project, job.name) == (p, n)) = true ∧ 0 < id ∧ id < UInt64.size ∧
      ∃ rows u receipt, ∃ (shown : Displayed receipt),
        service.inventoryPage (p, n) (id - 1).toUInt64 1 s = .ok rows u ∧
        rows[0]? = some receipt ∧ receipt.attempt.invocation.toNat = id ∧
        receipt.binding.producer.historyEpoch = some epoch ∧ reader receipt u = .ok shown t ∧
        detail = ⟨p, n, epoch, receipt.binding.selections, shown.val, restartParent receipt⟩ := by
  unfold readHistory; constructor
  · intro ok; apply Triple.of_ok ok; vcgen <;> simp_all [Bool.and_eq_true]; grind
  · rintro ⟨found, pos, bounded, rows, u, receipt, shown, page, first, number, handle, seen, rfl⟩
    simp only [found, pos, bounded, decide_true, Bool.and_self, ↓reduceIte]; rw [EIO.bind_of_ok _ page]
    simp only [first, number, handle, beq_self_eq_true, Bool.and_self, ↓reduceIte]; rw [EIO.bind_of_ok _ seen, EIO.pure_eq]

open Hydra.Jobset Hydra.Protocol.JobsetRegistryRead

/-- Opening the gateway checks the route's declared ceiling. Every
accepted history request retains its full width on this registry. -/
public theorem history_width {jobsets registry resolve}
    (opened : openDurable jobsets registry resolve s = .ok service t)
    {limit : Nat} (width : limit ≤ maxHistoryPageSize) :
    registry.pageCeiling.elim limit (fun cap => min limit cap.val) = limit := by
  apply Triple.of_ok opened; unfold openDurable; vcgen
  cases declared : registry.pageCeiling <;> simp_all; exact width.trans ‹_›

/-- At the effective width the registry model returns the exact prefix. -/
public theorem history_page_rows (view : Snapshot Scope String Bool LaunchBinding)
    (scope : Scope) (after : UInt64) (limit : Nat) :
    (observe view (.page scope after limit)).toList =
      ((view.rows scope).filter fun row => decide (after.toNat < invocation row)).take limit := by
  rw [observe, List.toList_toArray]; rfl

/-- The durable projection preserves the ordinary history page and its
final state. No run or build status follows from these registrations. -/
public theorem job_history {jobs : Array Jobset} {p n job cursor limit page}
    (visible : service.jobPage jobs p n job cursor limit s = .ok (.page page) t) :
    service.historyPage jobs p n cursor limit s = .ok (.page page.history) t ∧
      ∀ row ∈ page.rows, row.observation = none := by
  apply Triple.of_ok visible; unfold DurableService.jobPage
  vcgen <;> subst_vars <;> simp_all [DurableService.historyPage]
  · have member : jobs.any (fun j => (j.project, j.name) == (p, n)) = true := by
      rw [← Array.isSome_find?, ‹Array.find? (fun j => (j.project, j.name) == (p, n)) jobs = some _›]; rfl
    simp only [Array.any_iff_exists, beq_iff_eq, Prod.mk.injEq] at member
    rcases member with ⟨i, hi, _, _, hp, hn⟩
    rw [ite_eq_left ⟨i, hi, hp, hn⟩, map_eq_pure_bind,
      EIO.bind_of_ok _ ‹service.readPage _ _ _ _ _ = _›, EIO.pure_eq]
    cases ‹_ = page›; rfl
  · cases ‹_ = page›; rcases Array.mem_map.mp ‹_ ∈ rows› with ⟨_, _, rfl⟩; rfl

end

open Hydra.Jobset Hydra.Protocol.JobsetRegistryRead

/-- Given an exact page observation, resuming at a still observable upper
handle checks the same page as reading at the original cut. Later
registrations need only extend this jobset's history. The two registry
calls can see different states. -/
public theorem resume_at_cut {jobs : Array Jobset} {p n limit} (cursor : HistoryCursor)
    (before later : Snapshot Scope String Bool LaunchBinding) (cut : String × Run Bool LaunchBinding)
    (configured : jobs.any (fun job : Jobset => (job.project, job.name) == (p, n)) = true)
    (width : 0 < limit ∧ limit ≤ maxHistoryPageSize)
    (range : 0 < cursor.after ∧ cursor.after < cursor.through.id ∧ cursor.through.id < UInt64.size)
    (latest : observe before (.latest (p, n)) = some cut)
    (bound : cursor.through = ⟨cut.2.binding.producer.historyEpoch, invocation cut⟩)
    (extendsScope : before.rows (p, n) <+: later.rows (p, n))
    {anchor rows : Array DurableReceipt} {receipt}
    (recheck : service.inventoryPage (p, n) (cursor.through.id - 1).toUInt64 1 s = .ok anchor u)
    (first : anchor[0]? = some receipt) (same : handle receipt = cursor.through)
    (read : service.inventoryPage (p, n) cursor.after.toUInt64 limit u = .ok rows t)
    (exactPage : rows.toList.map (fun r => (r.triggerId, (⟨r.force, r.binding, r.attempt⟩ :
      Run Bool LaunchBinding))) = (observe later (.page (p, n) cursor.after.toUInt64 limit)).toList) :
    service.historyPage jobs p n (some cursor) limit s =
      historySlice p n (some cursor) limit cursor.through
        ((observe before (.page (p, n) cursor.after.toUInt64 limit)).toList.map
          (fun x => ⟨x.2.binding.producer.historyEpoch, invocation x⟩)).toArray t := by
  have cutPage := page_at_cut before later (p, n) cursor.after.toUInt64 limit cut latest extendsScope
  rw [← exactPage, List.takeWhile_map] at cutPage
  simp only [historyPage, readPage, width.1, width.2, configured, range.1, range.2.1, range.2.2,
    decide_true, Bool.and_self, ↓reduceIte]
  rw [bind_assoc, EIO.bind_of_ok _ recheck]
  have sameHandle : (cursor.through == cursor.through) = true := by
    rcases cursor.through with ⟨e, i⟩; change ((e == e) && (i == i)) = true; simp
  simp only [first, Option.map_some, same, Option.filter, sameHandle, ↓reduceIte, pure_bind, Option.elim]
  rw [bind_assoc, EIO.bind_of_ok _ read]
  have eqLhs :
      (List.map (fun x => ⟨x.2.binding.producer.historyEpoch, invocation x⟩)
        (observe before (.page (p, n) cursor.after.toUInt64 limit)).toList).toArray =
      ((rows.toList.takeWhile fun r => r.attempt.invocation.toNat ≤ invocation cut).map handle).toArray := by
    rw [← cutPage]; unfold handle; simp only [List.map_map, Function.comp_def, invocation]; rfl
  rw [eqLhs, bound, bind_assoc]
  cases hs : historySlice p n (some cursor) limit ⟨cut.2.binding.producer.historyEpoch, invocation cut⟩
    ((rows.toList.takeWhile fun r => r.attempt.invocation.toNat ≤ invocation cut).map handle).toArray t <;>
    first | rw [EIO.bind_of_error _ hs] | (rw [EIO.bind_of_ok _ hs, pure_bind, EIO.pure_eq])

end Read

end Hydra.Web.Jobsets.DurableService

namespace Hydra.Web.Jobsets.Publication

open Hydra.Jobset (Build RunDetail)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Completion (Key)
open Hydra.Controller.RealizationInventory (mapped)
open scoped Hydra.Controller.RealizationInventory
open Hydra.WP

/-- The key, ordinal, segmented name, output, reported path and store
descriptor come from this particular intent and its decoded evidence. -/
public def FromIntent (store : String) (row : SelectedIntent × Key) (request : Request) : Prop :=
  ∃ evidence a b, WorkEvidence.decode row.1 a = .ok evidence b ∧ request.key = row.2 ∧
    request.work = ⟨evidence.derivationPath, evidence.originStore.getD store, row.1.ordinal,
      row.1.origin.name, row.1.origin.selection,
      (evidence.outputs.find? (·.1 == row.1.origin.selection)).bind Prod.snd⟩ ∧
    request.outputs = evidence.outputs

/-- The map used by the reserved branch. Its local cache only supplies
activity and a possible earlier result. -/
public def requestFor (store : String) (observed : Option RunObservation) (row : SelectedIntent × Key) :
    IO Request := do
  let evidence ← WorkEvidence.decode row.1
  let localWork := observed.bind (fun run => (RunObservation.builds run)[buildKey row.2]?)
  return { key := row.2, work := sharedWork store row.1 evidence, outputs := evidence.outputs
           active := localWork.any Hydra.Web.Jobsets.BuildObservation.active,
           cached := localWork.bind Hydra.Web.Jobsets.BuildObservation.result }

private theorem finished {deadline : Nat} {xs ys : Array Build} {s t : World}
    (done : (xs.map fun build => ({ finish := fun _ => pure build } : NamedPublication.Pending)).mapM
      (fun finish => (liftM (finish.finish deadline) : IO Build)) s = .ok ys t) : xs = ys := by
  have pairs := mapped done; rw [Array.toList_map, List.forall₂_map_left_iff] at pairs
  apply Array.toList_inj.mp; apply List.ext_get pairs.length_eq
  intro i left right; obtain ⟨_, _, same⟩ := pairs.get left right
  exact (BaseIO.pure_mk_iff.mp (EIO.lift_BaseIO_ok same)).1

variable {service : RemoteService} {reserved : Hydra.Web.Jobsets.ReservedPublication} {s t : World}

/-- Recover the actual receiving read and every ordered request behind
the historical response. The original registry and destination still
require independent provider observations. -/
public theorem selected_history {project jobset epoch : String} {id : Nat} {detail : RunDetail}
    (direct : RemoteService.scheduled service = none)
    (installed : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = some reserved)
    (read : (RemoteService.durable service).readHistory (RemoteService.targets service)
      (Hydra.Web.Jobsets.RemoteService.readRun service) project jobset epoch id s = .ok (some detail) t) :
    ∃ rows r receipt shown all u v started runtime store a b observed requests c d,
      (RemoteService.durable service).inventoryPage (project, jobset) (id - 1).toUInt64 1 s = .ok rows r ∧
      rows[0]? = some receipt ∧ receipt.attempt.invocation.toNat = id ∧
      receipt.binding.producer.historyEpoch = some epoch ∧
      Hydra.Web.Jobsets.RemoteService.readRun service receipt r = .ok shown t ∧
      detail = ⟨project, jobset, epoch, receipt.binding.selections, shown.val, DurableService.restartParent receipt⟩ ∧
      (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
      (liftM IO.monoMsNow : IO Nat) v = .ok started a ∧
      RemoteService.dispatcher service a = .ok (runtime, store) b ∧
      (all.filter (·.1.origin.attempt == receipt.attempt)).mapM (requestFor store observed) b =
        .ok requests c ∧
      List.Forall₂ (FromIntent store)
        (all.filter (·.1.origin.attempt == receipt.attempt)).toList requests.toList ∧
      (Hydra.Web.Jobsets.ReservedPublication.destination reserved).readSelected (Hydra.Web.Jobsets.ReservedPublication.pool reserved)
        receipt.binding.selections requests c = .ok detail.run.builds d := by
  obtain ⟨_, _, _, rows, r, receipt, shown, page, firstPage, inv, epoch, seen, rfl⟩ := DurableService.history_iff.mp read
  have observedRun := seen
  obtain ⟨observed, all, u, v, started, a, _, _, _, _, read, clock, hbranch, hfin⟩ :=
    RemoteService.readRun_unscheduled_builds direct seen
  unfold readUnscheduledPending at hbranch; rw [installed] at hbranch
  obtain ⟨⟨runtime, store⟩, b, opened, hbranch⟩ := EIO.bind_ok hbranch
  obtain ⟨requests, c, mappedRequests, hbranch⟩ := EIO.bind_ok hbranch
  obtain ⟨builds, d, selected, done⟩ := EIO.bind_ok hbranch
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  refine ⟨rows, r, receipt, shown, all, u, v, started, runtime, store, a, b, observed, requests, c, d,
    page, firstPage, inv, epoch, observedRun, rfl, read, clock, opened, mappedRequests, ?_, ?_⟩
  · apply (mapped mappedRequests).imp; rintro ⟨intent, key⟩ request ⟨x, y, call⟩
    obtain ⟨evidence, z, parsed, ok⟩ := EIO.bind_ok call; obtain ⟨hreq, _⟩ := EIO.pure_ok ok
    exact ⟨_, _, _, parsed, hreq ▸ rfl, hreq ▸ rfl, hreq ▸ rfl⟩
  · rwa [finished hfin] at selected

end Hydra.Web.Jobsets.Publication
