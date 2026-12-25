module

public import HydraWorkerSession.Protocol.WorkerControl
public import HydraWorker.Control
public import HydraWorker.ReservationScope.Core
import all HydraAuthority.WorkerExecution

/-!
Workers can cache the same dispatch handle in independent reservation
histories. Route a command through the cache of one worker, recording the
ledger to which its observation or release is attributed. The scope used
for RPC correlation can change on activation. The cache's ledger lineage
must remain fixed throughout its use.

The model assumes one history per lineage and a truthful observation of
the actual cache owner. It does not model a fork sharing a copied identity.
-/

namespace Hydra.Protocol.WorkerControl.Scoped

open Hydra.Agent
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.ExecutionAuthority (Handle)
open Hydra.WorkerExecution (Phase)
open Cslib

/-- A handle identifies an execution only relative to a ledger history. -/
public abbrev OriginOf (Op Claimant Descriptor : Type) := String × Handle Op Claimant Descriptor

/-- A handle identifies an execution only relative to a ledger history. -/
public abbrev Origin := OriginOf UInt64 UInt64 String

/-- One delivery with the exact same handle at all three boundaries. -/
public structure RouteOf (Op Claimant Descriptor : Type) where
  /-- Immutable dispatch supplied by the caller. -/
  handle : Handle Op Claimant Descriptor
  /-- The lineage under which the worker acquired its local state. -/
  pinned : String
  /-- The ledger identity read during authorization. -/
  observed : String
  /-- Where an observation is used or a mutation takes effect. -/
  destination : String
  /-- Current optional RPC correlation token read alongside the identity. -/
  retained : Option String
  /-- Claimant allowed to use an activated route. -/
  allowed : Claimant
  /-- Token submitted by the caller. -/
  submitted : String

/-- One delivery with the exact same dispatch handle at all three boundaries. -/
public abbrev Route := RouteOf UInt64 UInt64 String

/-- Source of a cached worker transition. -/
@[expose] public def RouteOf.cache {Op Claimant Descriptor : Type}
    (r : RouteOf Op Claimant Descriptor) : OriginOf Op Claimant Descriptor :=
  (r.pinned, r.handle)

/-- Origin to which the caller or effect attributes the transition. -/
@[expose] public def RouteOf.target {Op Claimant Descriptor : Type}
    (r : RouteOf Op Claimant Descriptor) : OriginOf Op Claimant Descriptor :=
  (r.destination, r.handle)

/-- A successful local command and its phase observation. In particular
a transition from quiescent to settled directs release at the target. -/
public structure DeliveryOf (Op Claimant Descriptor : Type) where
  /-- How the command reached the worker and its destination. -/
  route : RouteOf Op Claimant Descriptor
  /-- The operation performed. -/
  command : Command
  /-- Phase at the local observation before the operation. -/
  before : Phase
  /-- Phase established by the worker. -/
  after : Phase

/-- A successful local command and its phase observation for concrete dispatch routes. -/
public abbrev Delivery := DeliveryOf UInt64 UInt64 String

/-- Interleaved local execution states, one for each distinct origin. -/
public abbrev StateOf (Op Claimant Descriptor : Type) := OriginOf Op Claimant Descriptor → Phase

/-- Interleaved local execution states, one for each distinct concrete origin. -/
public abbrev State := StateOf UInt64 UInt64 String

/-- Only the worker performing the command advances its cached phase. -/
@[expose] public def DeliveryOf.apply {Op Claimant Descriptor : Type}
    [DecidableEq Op] [DecidableEq Claimant] [DecidableEq Descriptor]
    (d : DeliveryOf Op Claimant Descriptor) (state : StateOf Op Claimant Descriptor) :
    StateOf Op Claimant Descriptor :=
  fun origin => if origin = d.route.cache then d.after else state origin

/-- Accepting a route exposes a worker step from its actual cache. The
destination need not agree with that cache for an arbitrary policy. -/
@[expose] public def session {Op Claimant Descriptor : Type}
    [DecidableEq Op] [DecidableEq Claimant] [DecidableEq Descriptor]
    (accept : RouteOf Op Claimant Descriptor → Prop)
    (verified : OriginOf Op Claimant Descriptor → Prop) :
    LTS (StateOf Op Claimant Descriptor) (DeliveryOf Op Claimant Descriptor) :=
  ⟨fun state d next => accept d.route ∧ state d.route.cache = d.before ∧
    Step (verified d.route.cache) d.before d.command d.after ∧ next = DeliveryOf.apply d state⟩

/-- Keep commands by destination, independently of the state used by the worker. -/
@[expose] public def DeliveryOf.commandFor {Op Claimant Descriptor : Type}
    [DecidableEq Op] [DecidableEq Claimant] [DecidableEq Descriptor]
    (origin : OriginOf Op Claimant Descriptor) (d : DeliveryOf Op Claimant Descriptor) :
    Option Command :=
  if d.route.target = origin then some d.command else none

/-- A policy never routes an observation or release between different origins. -/
@[expose] public def Aligned {Op Claimant Descriptor : Type}
    (accept : RouteOf Op Claimant Descriptor → Prop) : Prop :=
  ∀ r, accept r → r.cache = r.target

section Polymorphic

variable {Op Claimant Descriptor : Type}
  [DecidableEq Op] [DecidableEq Claimant] [DecidableEq Descriptor]
  {accept : RouteOf Op Claimant Descriptor → Prop}
  {verified : OriginOf Op Claimant Descriptor → Prop}
  {state final : StateOf Op Claimant Descriptor}
  {events : List (DeliveryOf Op Claimant Descriptor)} {d : DeliveryOf Op Claimant Descriptor}

/-- Every destination sees a legal single-worker session even when other
workers with identical handles act between its commands. -/
public theorem project_trace (aligned : Aligned accept) (origin : OriginOf Op Claimant Descriptor)
    (trace : (session accept verified).MTr state events final) :
    Trace (verified origin) (state origin) (events.filterMap (DeliveryOf.commandFor origin)) (final origin) := by
  induction trace with
  | refl => exact .nil _
  | @stepL s event next rest t first _ ih =>
    obtain ⟨granted, seen, action, rfl⟩ := first
    have same := aligned _ granted
    by_cases here : event.route.target = origin
    · subst origin
      rw [same] at action seen
      simp only [DeliveryOf.apply, same, ↓reduceIte] at ih
      simp only [List.filterMap_cons, DeliveryOf.commandFor, ↓reduceIte, seen]
      exact .cons action ih
    · simp only [List.filterMap_cons, DeliveryOf.commandFor, here, ↓reduceIte]
      simpa only [DeliveryOf.apply, same, Ne.symm here, ↓reduceIte] using ih

/-- Removing the observation authority for one origin suffices to protect
its live hold. Other workers may have positive quiescence evidence. -/
public theorem live_protected (aligned : Aligned accept) (origin : OriginOf Op Claimant Descriptor)
    (unknown : ¬ verified origin) (live : (state origin).live)
    (trace : (session accept verified).MTr state events final) :
    (final origin).live ∧ (final origin).holds := by
  have localTrace := project_trace aligned origin trace
  rw [eq_false unknown] at localTrace
  exact live_without_quiescence localTrace live

/-- A delivered phase observation is about the target at this step. -/
public theorem observed_at_target (aligned : Aligned accept)
    (step : (session accept verified).Tr state d final) :
    state d.route.target = d.before ∧ final d.route.target = d.after := by
  obtain ⟨granted, seen, _, rfl⟩ := step
  rw [← aligned _ granted]
  exact ⟨seen, by simp [DeliveryOf.apply]⟩

/-- If a policy admits a cross-origin delivery, an unused revoked permission
can supply a release against a different, active execution. Both incoming
phases are reachable from fresh holds without a physical attestation. -/
public theorem substituted_release (r : RouteOf Op Claimant Descriptor) (accepted : accept r) (wrong : r.cache ≠ r.target) :
    Trace False .held [.bind, .revoke] .quiescent ∧
    Trace False .held [.bind, .start] .active ∧
    ∃ initial final, (session accept (fun _ => False)).Tr initial
      ⟨r, .settle, .quiescent, .settled⟩ final ∧
      initial r.target = .active ∧ final r.target = .active := by
  refine ⟨.cons .bound (.cons (.revoked _) (.nil _)),
    .cons .bound (.cons (.started _) (.nil _)), ?_⟩
  let initial : StateOf Op Claimant Descriptor := fun origin => if origin = r.cache then .quiescent else .active
  refine ⟨initial, _, ⟨accepted, by simp [initial], .released _ rfl, rfl⟩, ?_, ?_⟩ <;>
    simp [DeliveryOf.apply, initial, Ne.symm wrong]

/-- Origin agreement is exactly what a route-only filter must enforce to
exclude a positive release against an active destination in every state. -/
public theorem aligned_iff_no_false_release :
    Aligned accept ↔ ∀ {s t : StateOf Op Claimant Descriptor} {r : RouteOf Op Claimant Descriptor},
      (session accept (fun _ => False)).Tr s ⟨r, .settle, .quiescent, .settled⟩ t →
      s r.target ≠ .active := by
  constructor
  · intro aligned s t r step
    have seen : s r.target = .quiescent := (observed_at_target aligned step).1
    simp [seen]
  · intro excludes r allowed
    by_contra wrong
    obtain ⟨_, _, _, _, step, active, _⟩ := substituted_release r allowed wrong
    exact excludes step active

/-- A trace from live work cannot even contain a positive release directed
at that identity without its own physical evidence. -/
public theorem no_live_release (aligned : Aligned accept) (r : RouteOf Op Claimant Descriptor)
    (unknown : ¬ verified r.target) (live : (state r.target).live)
    (trace : (session accept verified).MTr state events final) :
    ⟨r, .settle, .quiescent, .settled⟩ ∉ events := by
  intro occurs
  obtain ⟨before, after, rfl⟩ := List.append_of_mem occurs
  obtain ⟨middle, prior, rest⟩ := (LTS.MTr.append_iff _).mp trace
  obtain ⟨_, step, _⟩ := LTS.MTr.cons_iff.mp rest
  have active := (live_protected aligned r.target unknown live prior).1
  have quiet : middle r.target = .quiescent := (observed_at_target aligned step).1
  rw [quiet] at active
  exact active

end Polymorphic

section ReservationScope

variable {accept : Route → Prop}

/-- Check a correlation token and claimant against the ledger read for
this call, independently of the lifetime of the worker. -/
@[expose] public def Route.correlated (r : Route) : Prop :=
  ReservationScope.permits r.retained r.allowed r.handle.dispatch.claimant r.submitted = true

/-- Apply the worker's actual guard for a provisioned ledger lineage. -/
@[expose] public def Route.permitted (r : Route) : Prop :=
  ReservationScope.permitsWorker (some r.pinned) (some r.observed) r.retained
    r.allowed r.handle.dispatch.claimant r.submitted = true

/-- The guard enforces the cache side of the relation. Under that guard
the remaining requirement is precisely continuity from read to effect. -/
public theorem aligned_iff_stable (checked : ∀ r, accept r → r.permitted) :
    Aligned accept ↔ ∀ r, accept r → r.observed = r.destination := by
  have pinned (r : Route) (ok : accept r) : r.pinned = r.observed :=
    Option.some.inj (ReservationScope.permitsWorker_iff.mp (checked r ok)).1
  constructor
  · intro aligned r ok
    exact (pinned r ok).symm.trans (congrArg Prod.fst (aligned r ok))
  · intro stable r ok
    exact Prod.ext ((pinned r ok).trans (stable r ok)) rfl

/-- An activated, stable delivery preserves origin, token and claimant.
Activation tokens need not be ledger identities. -/
public theorem origin_exact {r : Route} {token : String} (active : r.retained = some token)
    (checked : r.permitted) (stable : r.observed = r.destination) :
    r.cache = r.target ∧ token = r.submitted ∧ r.allowed = r.handle.dispatch.claimant := by
  obtain ⟨same, authorized⟩ := ReservationScope.permitsWorker_iff.mp checked
  rw [active] at authorized
  exact ⟨Prod.ext ((Option.some.inj same).trans stable) rfl,
    ReservationScope.permits_scoped_iff.mp authorized⟩

/-- Substitution before the read passes the token and claimant check even
with an activated route. The cache check rejects this delivery. -/
public theorem cache_substitution (handle : DispatchHandle) (token a b : String) (different : a ≠ b) :
    let r : Route := ⟨handle, a, b, b, some token, handle.dispatch.claimant, token⟩
    r.correlated ∧ ¬ r.permitted ∧ r.cache ≠ r.target := by
  intro r
  have mismatch : r.cache ≠ r.target := fun same => different (congrArg Prod.fst same)
  exact ⟨ReservationScope.permits_scoped_iff.mpr ⟨rfl, rfl⟩,
    fun checked => mismatch (origin_exact (token := token) rfl checked rfl).1, mismatch⟩

/-- Substitution after authorization can pass the worker guard itself.
This is why protecting the read through the effect is a separate obligation. -/
public theorem effect_substitution (handle : DispatchHandle) (token a b : String) (different : a ≠ b) :
    let r : Route := ⟨handle, a, a, b, some token, handle.dispatch.claimant, token⟩
    r.permitted ∧ r.cache ≠ r.target := by
  intro r
  exact ⟨ReservationScope.permitsWorker_iff.mpr
      ⟨rfl, ReservationScope.permits_scoped_iff.mpr ⟨rfl, rfl⟩⟩,
    fun same => different (congrArg Prod.fst same)⟩

end ReservationScope

end Hydra.Protocol.WorkerControl.Scoped
