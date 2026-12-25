module

public import HydraNixExecution.LaunchScope.Footprint
public import HydraQueueNix.Planning.WorkerLocality
public import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
public import HydraStoreNixLaws.DerivationFootprint
public import HydraQueueNixLaws.DurableQueue.RealizationEligibility
public import HydraQueueNixLaws.Planning.WorkerLocality
public import HydraFoundationProof.WP
import HydraSystemLaws.Store.PublicationRefinement
import all HydraStoreNixLaws.DerivationFootprint
import all HydraQueueNix.DurableQueue.RealizationEligibility
import all HydraNixExecution.LaunchScope.Footprint
import all HydraNixExecution.LaunchScope.Preparation
import all HydraNixExecution.LaunchScope
import Std.Data.TreeMap.Lemmas

/-! The worker measures and stages under the same provisioning. These
observations do not assert unchanged contents or a particular wire cost. -/

namespace Hydra.Controller.Planning.WorkerLocality

open Hydra.Agent Hydra.Agent.LaunchScope Hydra.Agent.LaunchScope.Preparation
open Hydra.Controller.DurableQueue.RealizationEligibility (same_selection)
open Hydra.Protocol.NamedAuthority (Staged)
open Hydra.WP Std.WP
local notation "Profiles" => Std.HashMap String ProvisionedScope

variable {offers : Capture} {policy : DurableQueue.RealizationEligibility.Policy}
    {x : Target offers policy} {nix : System.FilePath} {scopes : Profiles}
    {s t : World} {bytes : Nat}

/-- A successful worker observation selects a provisioned profile using
the captured offer's work and estimates exactly its derivation. -/
@[expose] public def Target.Measured (x : Target offers policy) (nix : System.FilePath)
    (scopes : Profiles) (worker : ProvisionedScope) (bytes : Nat) (s t : World) : Prop :=
  scopeFor scopes x.selection.work = some worker ∧ worker.supportsFootprint = true ∧
  (∃ launch : Launch worker.launch x.selection.expected,
    LaunchScope.resolve worker.launch x.selection.work = .ok ⟨x.selection.expected, launch⟩) ∧
  Store.DerivationFootprint.estimate nix (worker.cache.getD worker.launch.origin)
    worker.launch.target worker.launch.storeDir x.selection.expected.derivationPath s =
      .ok (some bytes) t

/-- Recover the exact operator route from the callback registered with
the footprint service. The selection and worker resolve the same work. -/
private theorem Target.measured
    (ok : footprint nix scopes x.grant.val.request.descriptor s = .ok (some bytes) t) :
    ∃ worker, x.Measured nix scopes worker bytes s t := by
  unfold footprint footprintSelection at ok; rw [x.selection.decoded] at ok
  cases dynamic : scopeFor scopes x.selection.work <;> simp [Except.toOption, dynamic] at ok
  · cases (EIO.pure_ok ok).1
  · rename_i worker
    by_cases good : worker.supportsFootprint = true <;> simp [good, guard] at ok
    · cases found : resolve worker.launch x.selection.work <;> simp [found] at ok
      · cases (EIO.pure_ok ok).1
      · rename_i res; obtain ⟨expected, launch⟩ := res
        obtain rfl := same_selection x.selection.decoded found; exact ⟨worker, dynamic, good, ⟨launch, found⟩, ok⟩
    · cases (EIO.pure_ok ok).1

variable {scope : Scope} {cache : Store.Nix.Client}

/-- For direct staging the measured target and the receiving origin use
one selector. Both agree with the route in the captured offer. -/
public theorem Target.Measured.direct
    (measured : x.Measured nix scopes ⟨scope, .direct cache⟩ bytes s t) :
    x.selection.scope.origin.store = scope.origin.store ∧
    x.selection.scope.target.store = scope.target.store ∧
    x.selection.scope.storeDir = scope.storeDir ∧
    scope.origin.store = scope.target.store ∧
    Store.DerivationFootprint.estimate nix cache scope.target scope.storeDir
      x.selection.expected.derivationPath s = .ok (some bytes) t := by
  obtain ⟨_, good, ⟨launch, _⟩, read⟩ := measured
  simp only [ProvisionedScope.supportsFootprint, directStores, Bool.and_eq_true, beq_iff_eq] at good
  obtain ⟨origin, target, directory, _⟩ := x.selection.launch.same_work launch
  exact ⟨origin, target, directory, good.2.1.1, read⟩

open Hydra.Agent.NamedAuthority (openNix)
open Hydra.Protocol.NamedAuthority (Delivered)
open Hydra.Store.DerivationReplica (stage_trace)

private theorem Target.selected_work {h : Control.DispatchHandle} {assignment : Nat}
    (assigned : h = ⟨x.grant.val.key, ⟨x.grant.val.operation, x.grant.val.request.claimant,
      assignment, x.grant.val.request.descriptor⟩⟩) :
    ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) = .ok x.selection.work := by
  rw [assigned]; dsimp only; rw [x.selection.decoded]; rfl

/-- If the measured offer became this dispatch and the same provisioned
worker configuration gives a fresh Start, the copy request used the measured cache
and derivation. Its destination and the measured target share a selector.
The instance claim and handoff still concern the exact assigned dispatch. -/
private theorem Target.Measured.staged_start
    {opened installed p q start finish : World} {i : WorkerInstance}
    {route : NamedAuthority.Route} {call : NamedAuthority.Call}
    {resolveWork : String → IO ExecutionAuthority.NixSelection} {trust : Bool}
    {observer : Option (ExecutionAuthority.NixObserver UInt64 UInt64 String)}
    {worker configured : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle}
    {h : Control.DispatchHandle} {assignment : Nat}
    (measured : x.Measured nix scopes ⟨scope, .direct cache⟩ bytes s t)
    (assigned : h = ⟨x.grant.val.key, ⟨x.grant.val.operation, x.grant.val.request.claimant,
      assignment, x.grant.val.request.descriptor⟩⟩)
    (created : openNix route call nix resolveWork trust (.bound i) observer opened = .ok worker installed)
    (checked : checkLaunches worker nix scopes
      (fun encoded => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret encoded) p = .ok configured q)
    (started : configured.start h start = .ok .started finish) :
    scope.origin.store = scope.target.store ∧
    Store.DerivationFootprint.estimate nix cache scope.target scope.storeDir
      x.selection.expected.derivationPath s = .ok (some bytes) t ∧
    ∃ a b c u v, worker.Probed h start a b ∧
      Delivered call a b (route, .current h) (.current true) ∧
      Staged nix scope cache x.selection.work h b c ∧
      (∃ root table j k, Store.PublicationEvidence.advertiseAt nix cache
        (endpoints scope cache h).1.scope x.selection.expected.derivationPath b =
          .ok (root, table) j ∧
        cache.copyDerivationTo nix scope.origin x.selection.expected.derivationPath j = .ok () k) ∧
      worker.Rechecked h c u ∧
      Delivered call u v (route, .claimAt h i) (.claim .acquired) ∧
      configured.Handoff h start u v finish := by
  obtain ⟨a, b, c, u, v, probe, current, staged, pending, claim, handoff⟩ :=
    Hydra.Protocol.NamedAuthority.staged_start created checked (Target.selected_work assigned) measured.1 started
  obtain ⟨_, _, _, same, estimate⟩ := measured.direct
  refine ⟨same, estimate, a, b, c, u, v, probe, current, staged, ?_, pending, claim, handoff⟩
  obtain ⟨_, _, _, _, _, _, found, copied, _⟩ := staged
  obtain rfl := same_selection x.selection.decoded found
  obtain ⟨_, _, j, k, ad, transfer, _⟩ := stage_trace copied; exact ⟨_, _, j, k, ad, transfer⟩

open Hydra.Store
open Hydra.Store.PublicationEvidence (Table sameMetadata)

/-- Total weight of entries satisfying `pred`. -/
private def weightedCount {α : Type} (rows : List α) (weight : α → Nat) (pred : α → Bool) : Nat :=
  ((rows.filter pred).map weight).sum

/-- Generic telescoping balance over any finite key/row list, weight function,
and pair of presence predicates: missing in `q` plus newly present in `q`
equals missing in `p` plus newly absent in `q`. -/
private theorem weighted_balance {α : Type} (rows : List α) (weight : α → Nat)
    (p q : α → Bool) :
    weightedCount rows weight (fun r => !q r) + weightedCount rows weight (fun r => !p r && q r) =
    weightedCount rows weight (fun r => !p r) + weightedCount rows weight (fun r => !q r && p r) := by
  induction rows with
  | nil => simp [weightedCount]
  | cons r rs ih =>
    cases hp : p r <;> cases hq : q r <;>
      simp only [weightedCount, List.filter_cons, hp, hq, Bool.not_true, Bool.not_false,
        Bool.and_self, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons] at ih ⊢ <;> omega

/-- Logical NAR length of selected paths absent in the earlier inventory
and present in the later one. Test addresses only, using closure sizes. -/
public def registered (closure earlier later : Table) : Nat :=
  weightedCount closure.toList (·.2.narSize) fun row => earlier[row.1]?.isNone && later[row.1]?.isSome

/-- Compare two successful measurements on the same closure. A path
warmed between them reduces the gap, and an eviction increases it.
The completed closure accounts for every remaining absence. -/
private theorem registration_balance {closure plan entry : Table} {quoted fresh : Nat}
    (planned : DerivationFootprint.missing plan closure.toList = some quoted)
    (current : DerivationFootprint.missing entry closure.toList = some fresh) :
    fresh = registered closure entry closure ∧
    fresh + registered closure plan entry = quoted + registered closure entry plan := by
  rw [((DerivationFootprint.missing_eq_some_iff ..).mp current).2,
      ((DerivationFootprint.missing_eq_some_iff ..).mp planned).2]
  constructor
  · have all : ∀ row ∈ closure.toList, closure[row.1]?.isSome = true := fun ⟨key, val⟩ mem => by
      simp [Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem]
    unfold registered weightedCount; congr 2
    exact List.filter_congr fun row mem => by simp [all row mem]
  · have isSome_not {β : Type} (o : Option β) : (!o.isSome) = o.isNone := by cases o <;> rfl
    have h := weighted_balance closure.toList (·.2.narSize)
      (fun row => plan[row.1]?.isSome) (fun row => entry[row.1]?.isSome)
    simpa only [registered, weightedCount, isSome_not] using h

/-- Follow the paths of one verified closure through successive receiver
inventories. Check the opening inventory separately with the quote. Reject
conflicting later metadata and an incomplete final inventory.
The result counts additions and losses separately, at logical NAR sizes. -/
public def movements (closure current : Table) : List Table → Option (Nat × Nat)
  | [] => do
    guard (closure.toList.all fun row => decide (current[row.1]? = some row.2))
    return (0, 0)
  | next :: rest => do
    let _ ← DerivationFootprint.missing next closure.toList
    let (added, lost) ← movements closure next rest
    return (registered closure current next + added, registered closure next current + lost)

/-- A complete inventory trace recovers the opening quote plus the bytes
lost along the way. Repeated observations alone cannot add any bytes. -/
public theorem movements_balance {closure current : Table} {cuts : List Table}
    {quoted added lost : Nat}
    (planned : DerivationFootprint.missing current closure.toList = some quoted)
    (trace : movements closure current cuts = some (added, lost)) :
    added = quoted + lost := by
  induction cuts generalizing current quoted added lost with
  | nil =>
    simp only [movements, guard] at trace; split at trace
    · rename_i complete
      have noneMissing : (closure.toList.filter fun row => current[row.1]?.isNone) = [] :=
        List.filter_eq_nil_iff.mpr fun row mem => by simp [of_decide_eq_true (List.all_eq_true.mp complete row mem)]
      rw [((DerivationFootprint.missing_eq_some_iff ..).mp planned).2, noneMissing]; simp at trace ⊢; omega
    · simp at trace
  | cons next rest ih =>
    simp [movements, Option.bind_eq_some_iff] at trace
    obtain ⟨⟨_, fresh⟩, a, b, nextTrace, rfl, rfl⟩ := trace
    have := (registration_balance planned fresh).2; have := ih fresh nextTrace; omega

/-- The two tables consulted for this offer within the worker deadline.
The scope identifies the selector, not a persistent store incarnation. -/
public def Target.Inventory (x : Target offers policy) (nix : System.FilePath)
    (scope : Scope) (cache : Store.Nix.Client) (cost : Nat)
    (s t : World) (source localRows : Table) : Prop :=
  ∃ start a c finish,
    (liftM IO.monoMsNow : IO Nat) s = .ok start a ∧
    DerivationFootprint.Queried nix cache scope.target scope.storeDir
      #[x.selection.expected.derivationPath] (start + 2000) source localRows a c ∧
    DerivationFootprint.missing localRows source.toList = some cost ∧
    (liftM IO.monoMsNow : IO Nat) c = .ok finish t ∧ finish < start + 2000

private theorem Target.Measured.inventory
    (measured : x.Measured nix scopes ⟨scope, .direct cache⟩ bytes s t) :
    ∃ source localRows, x.Inventory nix scope cache bytes s t source localRows := by
  obtain ⟨start, a, source, localRows, c, finish, began, queried, _, counted, _, ended, timely⟩ :=
    DerivationFootprint.estimateGroup_trace measured.direct.2.2.2.2
  exact ⟨source, localRows, start, a, c, finish, began, queried, counted, ended, timely⟩

/-- A managed Start using the retained-input preflight stages the quoted
derivation and offers the verified receiver receipt to the registry under
this very dispatch before claiming it. Comparing registration cuts still
requires matching metadata and independently ordered physical observations. -/
public theorem Target.retained_inventory
    {start finish : World} {Decision : Type} {owner : InputRetention}
    {initial : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {journal claims} {h : Control.DispatchHandle} {assignment : Nat}
    (quote : footprint nix scopes x.grant.val.request.descriptor s = .ok (some bytes) t)
    (dynamic : scopeFor scopes x.selection.work = some ⟨scope, .direct cache⟩)
    (assigned : h = ⟨x.grant.val.key, ⟨x.grant.val.operation, x.grant.val.request.claimant,
      assignment, x.grant.val.request.descriptor⟩⟩)
    (route : initial.ManagedLaunch journal claims (owner.managed nix scopes))
    (started : (initial.withLaunchCheck (owner.preflight nix scopes)).start h start = .ok .started finish) :
    let pair := endpoints scope cache h
    scope.origin.store = scope.target.store ∧
    ∃ quoted plan, ∃ launch : Launch scope x.selection.expected,
    ∃ a b j k c d e f u v receipt registry authority pin prepared,
      x.Inventory nix scope cache bytes s t quoted plan ∧
      initial.Probed h start a b ∧
      DerivationReplica.stageAdvertised nix pair.1 pair.2 launch.request b = .ok receipt c ∧
      DerivationReplica.Observed nix pair.1 x.selection.expected.derivationPath receipt.advertised
        #["store", "verify", "--no-contents", "--stdin"] b j ∧
      cache.copyDerivationTo nix scope.origin x.selection.expected.derivationPath j = .ok () k ∧
      DerivationReplica.Observed nix pair.2 x.selection.expected.derivationPath receipt.destination.table
        #["store", "verify", "--stdin"] k c ∧
      owner.registry nix scope c = .ok (registry, authority) d ∧
      registry.ensure (owner.boundary.occurrence h) receipt.destination (some (owner.attachment h)) d =
        .ok pin e ∧
      (∃ p q, PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, receipt.destination.scope.observation, registry.storeDir⟩
        pin.observation.roots (some pin.original) p = .ok pin.observation q) ∧
      launch.prepare nix e = .ok prepared f ∧ initial.Rechecked h f u ∧
      claims.claim h.key h.dispatch (owner.boundary.identity h) u = .ok .acquired v ∧
      (initial.withLaunchCheck (owner.preflight nix scopes)).Handoff h start u v finish ∧
      (sameMetadata quoted receipt.advertised = true →
       sameMetadata receipt.destination.table pin.original = true →
       ∀ cuts added lost, movements pin.observation.table plan cuts = some (added, lost) →
         added = bytes + lost) := by
  obtain ⟨worker, measured⟩ := Target.measured (x := x) quote
  cases Option.some.inj (measured.1.symm.trans dynamic); obtain ⟨quoted, plan, inventory⟩ := measured.inventory
  obtain ⟨_, launch, a, b, c, d, e, f, u, v, receipt, registry, authority, pin, prepared,
      probe, found, staged, opened, ensured, ready, pending, claimed, handoff⟩ :=
    Hydra.Protocol.NamedAuthority.retained_start route (Target.selected_work assigned) dynamic started
  obtain rfl := same_selection x.selection.decoded found
  obtain ⟨_, _, j, k, source, copy, target⟩ := DerivationReplica.stage_checks staged
  refine ⟨measured.direct.2.2.2.1, quoted, plan, launch, a, b, j, k, c, d, e, f, u, v, receipt,
    registry, authority, pin, prepared, inventory, probe, staged, source, copy, target, opened,
    ensured, Store.NamedReceipt.Handoff.ensure_capture ensured, ready, pending, claimed, handoff,
    fun stable bound cuts added lost trace => ?_⟩
  obtain ⟨_, _, _, _, _, _, planned, _⟩ := inventory
  have verified := receipt.agrees; have retained := pin.exactMetadata
  unfold sameMetadata at stable verified bound retained
  rw [of_decide_eq_true stable, of_decide_eq_true verified, of_decide_eq_true bound, of_decide_eq_true retained] at planned
  exact movements_balance planned trace

end Hydra.Controller.Planning.WorkerLocality

namespace Hydra.Controller.Planning.WorkerLocality

open Hydra.Agent Hydra.Agent.LaunchScope Hydra.Agent.LaunchScope.Preparation
open Hydra.Store
open Hydra.Store.PublicationEvidence (Table sameMetadata)
open Hydra.WP
local notation "Profiles" => Std.HashMap String ProvisionedScope

/-- Compose locality measurement, direct-store alignment, retained-input
staging, registry capture, inventory movement balance, and closure
registration balance instantiated on the retained observation table and
planned inventory across a fresh managed `Start`. -/
public theorem correspondence
    {offers : Capture} {policy : DurableQueue.RealizationEligibility.Policy}
    {x : Target offers policy} {nix : System.FilePath} {scopes : Profiles}
    {scope : LaunchScope.Scope} {cache : Store.Nix.Client} {bytes : Nat}
    {s t start finish : World} {Decision : Type} {owner : InputRetention}
    {initial : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {journal claims} {h : Control.DispatchHandle} {assignment : Nat}
    (quote : footprint nix scopes x.grant.val.request.descriptor s = .ok (some bytes) t)
    (dynamic : scopeFor scopes x.selection.work = some ⟨scope, .direct cache⟩)
    (assigned : h = ⟨x.grant.val.key, ⟨x.grant.val.operation, x.grant.val.request.claimant,
      assignment, x.grant.val.request.descriptor⟩⟩)
    (route : initial.ManagedLaunch journal claims (owner.managed nix scopes))
    (started : (initial.withLaunchCheck (owner.preflight nix scopes)).start h start = .ok .started finish) :
    let pair := endpoints scope cache h
    (x.selection.scope.origin.store = scope.origin.store ∧
      x.selection.scope.target.store = scope.target.store ∧
      x.selection.scope.storeDir = scope.storeDir ∧
      scope.origin.store = scope.target.store ∧
      Store.DerivationFootprint.estimate nix cache scope.target scope.storeDir
        x.selection.expected.derivationPath s = .ok (some bytes) t) ∧
    (∃ quoted plan, ∃ launch : Launch scope x.selection.expected,
     ∃ a b j k c d e f u v receipt registry authority pin prepared,
       x.Inventory nix scope cache bytes s t quoted plan ∧
       initial.Probed h start a b ∧
       DerivationReplica.stageAdvertised nix pair.1 pair.2 launch.request b = .ok receipt c ∧
       DerivationReplica.Observed nix pair.1 x.selection.expected.derivationPath receipt.advertised
         #["store", "verify", "--no-contents", "--stdin"] b j ∧
       cache.copyDerivationTo nix scope.origin x.selection.expected.derivationPath j = .ok () k ∧
       DerivationReplica.Observed nix pair.2 x.selection.expected.derivationPath receipt.destination.table
         #["store", "verify", "--stdin"] k c ∧
       owner.registry nix scope c = .ok (registry, authority) d ∧
       registry.ensure (owner.boundary.occurrence h) receipt.destination (some (owner.attachment h)) d =
         .ok pin e ∧
       (∃ p q, PublicationEvidence.capture registry.nix registry.client
         ⟨registry.destination, receipt.destination.scope.observation, registry.storeDir⟩
         pin.observation.roots (some pin.original) p = .ok pin.observation q) ∧
       launch.prepare nix e = .ok prepared f ∧ initial.Rechecked h f u ∧
       claims.claim h.key h.dispatch (owner.boundary.identity h) u = .ok .acquired v ∧
       (initial.withLaunchCheck (owner.preflight nix scopes)).Handoff h start u v finish ∧
       (∀ fresh, DerivationFootprint.missing pin.observation.table quoted.toList = some fresh →
         fresh = registered quoted pin.observation.table quoted ∧
         fresh + registered quoted plan pin.observation.table =
           bytes + registered quoted pin.observation.table plan) ∧
       (sameMetadata quoted receipt.advertised = true →
        sameMetadata receipt.destination.table pin.original = true →
        ∀ cuts added lost, movements pin.observation.table plan cuts = some (added, lost) →
          added = bytes + lost)) := by
  obtain ⟨worker, measured⟩ := Target.measured (x := x) quote
  cases Option.some.inj (measured.1.symm.trans dynamic)
  obtain ⟨_, quoted, plan, launch, a, b, j, k, c, d, e, f, u, v, receipt,
    registry, authority, pin, prepared, inventory, probe, staged, source, copy, target,
    opened, ensured, captured, ready, pending, claimed, handoff, moveBal⟩ :=
    Target.retained_inventory quote dynamic assigned route started
  refine ⟨measured.direct, quoted, plan, launch, a, b, j, k, c, d, e, f, u, v, receipt,
    registry, authority, pin, prepared, inventory, probe, staged, source, copy, target,
    opened, ensured, captured, ready, pending, claimed, handoff, fun fresh hfresh => ?_, moveBal⟩
  obtain ⟨_, _, _, _, _, _, planned, _⟩ := inventory
  exact registration_balance planned hfresh

end Hydra.Controller.Planning.WorkerLocality
