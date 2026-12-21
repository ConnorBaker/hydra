module

public import HydraNixExecution.LaunchDescriptor
public import HydraNixExecution.LaunchScope
public import HydraNixExecution.NamedAuthority
public import HydraNixExecution.ExecutionAuthority
public import HydraNixExecution.LaunchScope.InputRetention
public import HydraNixExecution.LaunchScope.InputRetention.Managed
public import HydraWorker.NamedAuthority.Completion
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraWorkerLaws.Protocol.NamedAuthority
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraStoreNixLaws.DerivationReplica
public import HydraStoreNixLaws.RealizationRefinement.Invocation
public import HydraFoundationProof.WP
import all HydraNixExecution.LaunchDescriptor
import all HydraNixExecution.LaunchScope
import all HydraNixExecution.NamedAuthority
import all HydraNixExecution.ExecutionAuthority
import all HydraNixExecution.LaunchScope.Preparation
import all HydraNixExecution.LaunchScope.InputRetention
import all HydraNixExecution.LaunchScope.InputRetention.Managed
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorker.NamedAuthority.Worker
import all HydraWorkerLaws.ExecutionAuthority.Launch

/-! Workers inspect the grant before staging a dynamic derivation.
Only a later claim can authorize submission of the realization. -/

namespace Hydra.Agent.LaunchDescriptor
open Hydra.Agent.ExecutionAuthority

/-- An exact descriptor can select only the configured realization at its
bound alias and only when every specified part of the request agrees. -/
public theorem resolve_exact {lookup : String → Option NixSelection} {value : String}
    {expected : Expected} {selection : NixSelection}
    (decoded : decode value = .ok (.exact expected)) (accepted : resolve lookup value = some selection) :
    lookup expected.profile = some selection ∧ expected.derivationPath = selection.job.drvPath ∧
      expected.outputName = selection.output ∧
      (∀ path, expected.storeDir = some path → path = selection.storeDir.toString) ∧
      (∀ store, expected.originStore = some store → store = selection.origin.store) ∧
      (∀ store, expected.targetStore = some store → store = selection.target.store) ∧
      (∀ path, expected.outputPath = some path →
        (selection.job.outputs.find? (·.1 == expected.outputName)).bind Prod.snd = some path) := by
  obtain ⟨found, agrees⟩ := Option.filter_eq_some_iff.mp (by simpa only [resolve, decoded, Except.toOption] using accepted)
  simp only [Expected.matches, Bool.and_eq_true, Option.all_eq_true, beq_iff_eq, and_assoc] at agrees; exact ⟨found, agrees⟩

end Hydra.Agent.LaunchDescriptor

namespace Hydra.Agent.LaunchScope
open Hydra.Agent.ExecutionAuthority (NixSelection)
open Hydra.Agent.LaunchDescriptor (Expected)
open Hydra.Evaluator

/-- On acceptance, the launch's expected work is exactly what the retained
descriptor decodes to. -/
public theorem resolve_exact {scope : Scope} {descriptor : String} {expected : Expected}
    {launch : Launch scope expected} (accepted : resolve scope descriptor = .ok ⟨expected, launch⟩) :
    LaunchDescriptor.decode descriptor = .ok (.exact expected) := by
  unfold resolve resolveExact at accepted
  cases decoded : LaunchDescriptor.decode descriptor <;> simp [decoded, Bind.bind, Except.bind] at accepted
  rename_i v; cases v <;> simp at accepted; split at accepted <;> simp_all [Pure.pure, Except.pure]

/-- Even across different scope policies, accepting the same descriptor
preserves the same store addresses, derivation, and selected output. The
deployment supplies the pinned Nix executables and physical store identity. -/
public theorem Launch.same_work {first second : Scope} {expected : Expected}
    (left : Launch first expected) (right : Launch second expected) :
    left.selection.origin.store = right.selection.origin.store ∧
    left.selection.target.store = right.selection.target.store ∧
    left.selection.storeDir = right.selection.storeDir ∧
    left.selection.job = right.selection.job ∧ left.selection.output = right.selection.output :=
  ⟨Option.some.inj (left.route.2.1.symm.trans right.route.2.1),
   Option.some.inj (left.route.2.2.1.symm.trans right.route.2.2.1),
   congrArg System.FilePath.mk (Option.some.inj (left.route.2.2.2.symm.trans right.route.2.2.2)), rfl, rfl⟩

end Hydra.Agent.LaunchScope

namespace Hydra.Agent.NamedAuthority
open Hydra.Agent.ExecutionAuthority Hydra.WP

variable {route : Route} {call : Call} {nix : System.FilePath}
    {resolve : String → IO NixSelection} {trust : Bool} {source : ClaimSource}
    {observe : Option (NixObserver UInt64 UInt64 String)}
    {worker : Worker UInt64 UInt64 String Store.Realization.Bundle} {s t : World}

/-- The Nix worker uses the configured direct claim source. -/
public theorem openNix_uses_journal
    (opened : openNix route call nix resolve trust source observe s = .ok worker t) :
    UsesJournal worker route call source := by
  unfold openNix at opened; exact openWorker_uses_journal opened

/-- Nix realization changes the selected local action and retains the
dispatch-specific guard used for completion. -/
public theorem openNix_uses_execution
    (opened : openNix route call nix resolve trust source observe s = .ok worker t) (h : Control.DispatchHandle) :
    worker.UsesExecutionAt h (route.execution call h) := by
  unfold openNix at opened; exact openWorker_uses_execution opened h

end Hydra.Agent.NamedAuthority

namespace Hydra.Protocol.NamedAuthority
open Hydra.Agent Hydra.Agent.LaunchScope Hydra.Agent.LaunchScope.Preparation
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority Hydra.WP Std.WP
open Hydra.Agent.Recovery (ExecutionIdentity Journal ManagedCursor)

local notation "WorkerB" => ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle

section
set_option experimental.vcgen true

variable {nix : System.FilePath} {h : DispatchHandle} {descriptor : String}
  {scope : Scope} {cache : Store.Nix.Client} {scopes : Std.HashMap String ProvisionedScope}
  {s t a b c : World}

/-- The exact descriptor resolved, staging returned a receiving receipt
and the origin passed the launch's system and output checks. -/
@[expose] public def Staged (nix : System.FilePath) (scope : Scope) (cache : Store.Nix.Client)
    (descriptor : String) (h : DispatchHandle) (b c : World) : Prop :=
  let pair := endpoints scope cache h
  ∃ expected, ∃ launch : Launch scope expected, ∃ receipt prepared z,
    LaunchDescriptor.decode descriptor = .ok (.exact expected) ∧
    resolve scope descriptor = .ok ⟨expected, launch⟩ ∧
    Store.DerivationReplica.stageAdvertised nix pair.1 pair.2 launch.request b = .ok receipt z ∧
    launch.prepare nix z = .ok prepared c

private theorem prepared (ok : prepareLaunch ⟨scope, .direct cache⟩ descriptor nix h b = .ok () c) :
    Staged nix scope cache descriptor h b c := by
  (apply Triple.of_ok ok; unfold prepareLaunch; vcgen); simp_all; exact ⟨_, _, _, _, _, resolve_exact ‹_›, ‹_›, ‹_›, ‹_›⟩

private theorem staged_preflight
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) = .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (ready : preflight nix scopes (fun d => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret d) h b = .ok true c) :
    Staged nix scope cache descriptor h b c := by
  unfold preflight at ready; simp only [selected, IO.ofExcept_ok_eq, pure_bind, dynamic] at ready
  (apply Triple.of_ok ready; vcgen); simp_all; cases ‹PUnit›; exact prepared ‹_›

private theorem checkLaunches_eq {Decision : Type} {x y : World}
    {initial configured : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    (checked : checkLaunches initial nix scopes (fun d => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret d) x = .ok configured y)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩) :
    configured = initial.withLaunchCheck (preflight nix scopes (fun d => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret d)) := by
  unfold checkLaunches at checked; split at checked
  · rename_i empty; simp [scopeFor, empty] at dynamic
  exact (EIO.pure_ok checked).1.symm

variable {worker : WorkerB} {route : Route} {call : Call}

private theorem current (uses : worker.UsesExecutionAt h (route.execution call h))
    (probe : worker.Probed h s a b) : Delivered call a b (route, .current h) (.current true) := by
  obtain ⟨_, _, _, dispatch⟩ := probe; rw [uses] at dispatch; simp only [Route.execution, ↓reduceIte] at dispatch
  obtain ⟨reply, _, called, done⟩ := EIO.bind_ok dispatch
  cases reply with
  | current value =>
    cases value <;> simp only [Bool.false_eq_true, ↓reduceIte] at done
    · cases (EIO.pure_ok done).1
    · obtain ⟨_, rfl⟩ := EIO.pure_ok done; exact exchange_iff.mpr ⟨called, rfl⟩
  | _ => exact (EIO.throw_ok_absurd done).elim

/-- On a named worker configured for a direct cache, a fresh Start observed
the dispatch as current, staged its exact work and passed the launch check
before acquiring the instance-bound permission and posting the task. -/
public theorem staged_start {opened installed x y z : World} {i : WorkerInstance}
    {resolveWork : String → IO ExecutionAuthority.NixSelection} {trust : Bool}
    {observer : Option (ExecutionAuthority.NixObserver UInt64 UInt64 String)} {configured : WorkerB}
    (created : NamedAuthority.openNix route call nix resolveWork trust (.bound i) observer opened = .ok worker installed)
    (checked : checkLaunches worker nix scopes (fun encoded => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret encoded) x = .ok configured y)
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) = .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩) (started : configured.start h z = .ok .started t) :
    ∃ a b c u v, worker.Probed h z a b ∧ Delivered call a b (route, .current h) (.current true) ∧
      Staged nix scope cache descriptor h b c ∧ worker.Rechecked h c u ∧
      Delivered call u v (route, .claimAt h i) (.claim .acquired) ∧ configured.Handoff h z u v t := by
  have used := NamedAuthority.openNix_uses_journal created; have guard := NamedAuthority.openNix_uses_execution created h
  have hcfg := checkLaunches_eq checked dynamic; subst hcfg
  obtain ⟨u, v, delivered, handoff⟩ := start_claim (used.withLaunchCheck _) started
  obtain ⟨a, b, c, probe, ready, pending⟩ := handoff.checked
  exact ⟨a, b, c, u, v, probe, current guard probe, staged_preflight selected dynamic ready, pending, delivered, handoff⟩

/-- A managed boundary may use the same advertised transfer when origin
and execution share a store. The exact dispatch is probed and prepared
before its occurrence can acquire the managed launch permission. -/
public theorem managed_staged_start {Decision : Type} {x y z : World}
    {initial configured : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {journal claims boundary} (route : initial.ManagedLaunch journal claims boundary)
    (checked : checkLaunches initial nix scopes (fun d => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret d) x = .ok configured y)
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) = .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩) (started : configured.start h z = .ok .started t) :
    ∃ a b c u v, initial.Probed h z a b ∧ Staged nix scope cache descriptor h b c ∧
      initial.Rechecked h c u ∧ claims.claim h.key h.dispatch (boundary.identity h) u = .ok .acquired v ∧
      configured.Handoff h z u v t := by
  have hcfg := checkLaunches_eq checked dynamic; subst hcfg
  obtain ⟨u, v, claim, handoff⟩ := (route.withLaunchCheck _).start started
  obtain ⟨a, b, c, probe, ready, pending⟩ := handoff.checked
  exact ⟨a, b, c, u, v, probe, staged_preflight selected dynamic ready, pending, claim, handoff⟩

/-- The guarded claim belongs to the very occurrence whose receiving
receipt was rooted. The store must remain protected through execution. -/
public theorem retained_start {Decision : Type} {owner : InputRetention}
    {initial : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {journal claims} (route : initial.ManagedLaunch journal claims (owner.managed nix scopes))
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) = .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (started : (initial.withLaunchCheck (owner.preflight nix scopes)).start h s = .ok .started t) :
    let pair := endpoints scope cache h
    ∃ expected, ∃ launch : Launch scope expected, ∃ a b c d e f u v receipt registry authority pin prepared,
      initial.Probed h s a b ∧ resolve scope descriptor = .ok ⟨expected, launch⟩ ∧
      Store.DerivationReplica.stageAdvertised nix pair.1 pair.2 launch.request b = .ok receipt c ∧
      owner.registry nix scope c = .ok (registry, authority) d ∧
      registry.ensure (owner.boundary.occurrence h) receipt.destination (some (owner.attachment h)) d = .ok pin e ∧
      launch.prepare nix e = .ok prepared f ∧ initial.Rechecked h f u ∧
      claims.claim h.key h.dispatch (owner.boundary.identity h) u = .ok .acquired v ∧
      (initial.withLaunchCheck (owner.preflight nix scopes)).Handoff h s u v t := by
  obtain ⟨u, v, claim, handoff⟩ := (route.withLaunchCheck _).start started
  obtain ⟨a, b, f, probe, ready, pending⟩ := handoff.checked
  unfold InputRetention.preflight InputRetention.work at ready
  simp only [selected, IO.ofExcept_ok_eq, pure_bind, dynamic] at ready; (apply Triple.of_ok ready; vcgen); subst_vars
  exact ⟨_, _, a, b, _, _, _, _, u, v, _, _, _, _, _, probe, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, pending, claim, handoff⟩

/-- Retirement for an advertised profile passes through the original
boundary's whole-attempt check, then the exact attached release. -/
public theorem retained_quiet {owner : InputRetention} {quiet}
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) = .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (joined : owner.quiesce nix scopes (owner.boundary.identity h) h s = .ok (some (quiet, .ok ())) t) :
    quiet.identity = owner.boundary.identity h ∧ ∃ a b registry authority,
      owner.boundary.quiesce (owner.boundary.identity h) h s = .ok (some quiet) a ∧
      owner.registry nix scope a = .ok (registry, authority) b ∧
      authority.tryReleaseAttached (owner.boundary.occurrence h) (owner.attachment h) b = .ok .released t := by
  unfold InputRetention.quiesce InputRetention.work InputRetention.cleanup at joined
  simp only [selected, dynamic] at joined; (apply Triple.of_ok joined; vcgen) <;> simp_all

/-- A cleanup error after a verified join is reported independently.
The worker receives the original evidence even if diagnostic IO fails. -/
public theorem cleanup_failed {owner : InputRetention} {quiet id} {error : IO.Error}
    (joined : owner.quiesce nix scopes id h s = .ok (some (quiet, .error error)) t) :
    ∃ u, (owner.managed nix scopes).quiesce id h s = .ok (some quiet) u := by
  unfold InputRetention.managed; dsimp only
  refine ⟨((IO.eprintln s!"managed inputs {id.occurrence}: {error}").toBaseIO t).state, ?_⟩
  rw [EIO.bind_of_ok _ joined]; dsimp only
  rw [EIO.bind_of_ok _ (EIO.discard_ok_iff.mpr ⟨_, EIO.lift_BaseIO_eq _ t⟩)]; exact EIO.pure_eq _ _

/-- Retirement excluded the occurrence permanently, or this same retired
claim already carries the worker's positive physical disposition. -/
public def InputClosed (journal : Journal UInt64 UInt64 String) (h : DispatchHandle)
    (id : ExecutionIdentity) (s t : World) : Prop :=
  journal.read h.key h.dispatch s = .ok .retiredUnused t ∨
  ∃ a managed permission, journal.read h.key h.dispatch s = .ok .retiredClaimed a ∧
    journal.managed = some managed ∧ managed.read h.key h.dispatch a = .ok (some permission) t ∧
    permission.identity = id ∧ (permission.quiescence = some "whole-action-joined" ∨ permission.quiescence = some "prevented-before-launch")

public theorem input_finished {journal : Journal UInt64 UInt64 String} {id : ExecutionIdentity}
    (ready : InputRetention.finished journal h id s = .ok true t) : InputClosed journal h id s t := by
  (apply Triple.of_ok ready; unfold InputRetention.finished; vcgen) <;> simp_all
  · exact .inl ‹_›
  · exact .inr ⟨_, _, _, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- A failed advertised transfer ends this fresh Start at the failure's
IO state, before the locked claim. It grants no authority to release. -/
public theorem staging_failed {Decision : Type} {x y : World} {error : IO.Error}
    {initial configured : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {expected : LaunchDescriptor.Expected} {launch : Launch scope expected}
    (checked : checkLaunches initial nix scopes (fun d => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret d) x = .ok configured y)
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) = .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (resolved : resolve scope descriptor = .ok ⟨expected, launch⟩) (probe : initial.Probed h s a b)
    (failed : Store.DerivationReplica.stageAdvertised nix (endpoints scope cache h).1
      (endpoints scope cache h).2 launch.request b = .error error t) :
    configured.start h s = .error error t := by
  rw [checkLaunches_eq checked dynamic]; apply probe.failed
  unfold preflight prepareLaunch; simp only [selected, IO.ofExcept_ok_eq, pure_bind, dynamic, resolved]
  (apply Triple.error_of; vcgen) <;> simp_all

/-- A transfer failure in the retaining launch check ends Start at that same
IO state, before the registry is opened or the managed claim is attempted. -/
public theorem retained_staging_failed {Decision : Type} {owner : InputRetention} {error : IO.Error}
    {initial : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {expected : LaunchDescriptor.Expected} {launch : Launch scope expected}
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) = .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (resolved : resolve scope descriptor = .ok ⟨expected, launch⟩) (probe : initial.Probed h s a b)
    (failed : Store.DerivationReplica.stageAdvertised nix (endpoints scope cache h).1
      (endpoints scope cache h).2 launch.request b = .error error t) :
    (initial.withLaunchCheck (owner.preflight nix scopes)).start h s = .error error t := by
  apply probe.failed; unfold InputRetention.preflight InputRetention.work
  simp only [selected, IO.ofExcept_ok_eq, pure_bind, dynamic, resolved]; (apply Triple.error_of; vcgen) <;> simp_all

open Hydra.Store.DerivationReplica
open Hydra.Store.PublicationEvidence (Coherent)

/-- With the origin also serving as target, the selected derivation has
a usable closure in any coherent interpretation of this receiving observation.
The observation precedes the launch check and grants no retention lease. -/
public theorem Staged.at_target (staged : Staged nix scope cache descriptor h b c)
    (same : scope.origin.store = scope.target.store) :
    let pair := endpoints scope cache h
    ∃ expected, ∃ launch : Launch scope expected, ∃ receipt prepared z,
      LaunchDescriptor.decode descriptor = .ok (.exact expected) ∧
      stageAdvertised nix pair.1 pair.2 launch.request b = .ok receipt z ∧
      launch.prepare nix z = .ok prepared c ∧ prepared.observed.observation.derivation.system ∈ scope.systems ∧
      receipt.root.path = expected.derivationPath ∧ receipt.destination.selector = scope.target.store ∧
      Store.DerivationFootprint.missing receipt.destination.table receipt.advertised.toList = some 0 ∧
      ∀ declared resolution accepted, Coherent receipt.destination.table declared resolution accepted →
        resolution expected.derivationPath = some receipt.root ∧
        AddressedClosure.usable declared resolution accepted {receipt.root} := by
  obtain ⟨expected, launch, r, prepared, z, decoded, _, stage, checked⟩ := staged
  exact ⟨expected, launch, r, prepared, z, decoded, stage, checked, prepared.eligible,
    r.reported, r.received.trans same, r.none_missing, fun _ _ _ coherent => stage_confirms stage coherent⟩

open Hydra.Agent.ExecutionAuthority

/-- The IO action submitted by this Start, independently of whether the
task runtime ever evaluates it. The action remains private to the worker. -/
public def Submitted (worker : WorkerB) (h : DispatchHandle) (action : IO Store.Realization.Bundle)
    (s u v t : World) : Prop := worker.Handoff h s u v t ∧ worker.execute h = action

/-- The action posted on the exact worker cache entry. -/
public theorem Submitted.handoff {u v : World} {action}
    (posted : Submitted worker h action s u v t) : worker.Handoff h s u v t := posted.1

/-- The configured action at these IO boundaries. Attribution to a
particular posted task is a runtime premise. -/
public def Returned (worker : WorkerB) (h : DispatchHandle) (x : World)
    (out : EST.Out IO.Error IO.RealWorld Store.Realization.Bundle) : Prop := worker.execute h x = out

/-- Relate the private action to the supplied operation on every return,
including failures. This equation does not expose a worker launch method. -/
public theorem Submitted.returned_iff {u v x : World} {action out}
    (posted : Submitted worker h action s u v t) : Returned worker h x out ↔ action x = out := by
  unfold Returned; rw [posted.2]

/-- If the posted action actually returns a bundle, the same bundle came
from the configured realization call. Activity capture can perform
additional IO both before and after that call. -/
public theorem Submitted.realized {u v : World} {job : NixSelection} {observer}
    (posted : Submitted worker h (job.run nix h observer) s u v t)
    {result : Store.Realization.Bundle} {x y : World} (ran : Returned worker h x (.ok result y)) :
    ∃ trace a b, Agent.realizeFrom nix job.origin job.target job.storeDir job.job job.output
      trace a = .ok result b ∧ trace.isSome = observer.isSome := by
  (apply Triple.of_ok (posted.returned_iff.mp ran); unfold NixSelection.run NixSelection.runObserved; vcgen) <;>
    (subst_vars; first | exact ⟨none, _, _, ‹_›, rfl⟩ | exact ⟨some _, _, _, ‹_›, rfl⟩)

/-- After selection, an IO error from the submitted action is the same
error returned by realization. It leaves physical effects uncertain. -/
public theorem Submitted.failed {u v : World} {job : NixSelection} {observer}
    (posted : Submitted worker h (job.run nix h observer) s u v t)
    {error : IO.Error} {x y : World} (ran : Returned worker h x (.error error y)) :
    ∃ trace a, Agent.realizeFrom nix job.origin job.target job.storeDir job.job job.output
      trace a = .error error y ∧ trace.isSome = observer.isSome := by
  (apply Triple.of_error (posted.returned_iff.mp ran); unfold NixSelection.run NixSelection.runObserved; vcgen) <;>
    (subst_vars; first | exact ⟨none, _, ‹_›, rfl⟩ | exact ⟨some _, _, ‹_›, rfl⟩)

/-- Classify the returned action of this named dispatch. The command
observation is internal to the worker. Posting alone supplies no return. -/
public theorem Submitted.invocation {u v : World} {job : NixSelection} {observer}
    (posted : Submitted worker h (job.run nix h observer) s u v t)
    {x : World} {out : EST.Out IO.Error IO.RealWorld Store.Realization.Bundle} (ran : Returned worker h x out) :
    ∃ trace : Option Store.Realization.Observer, trace.isSome = observer.isSome ∧
      match out with
      | .ok result _ => ∃ a b, NixInvocation.Built nix job.origin job.target job.storeDir job.job job.output trace a b result
      | .error err y => ∃ a, NixInvocation.Rejected nix job.origin job.target job.storeDir job.job job.output trace a y err := by
  cases out with
  | ok _ _ => obtain ⟨tr, a, b, got, same⟩ := posted.realized ran; exact ⟨tr, same, a, b, NixInvocation.realized got⟩
  | error _ _ => obtain ⟨tr, a, bad, same⟩ := posted.failed ran; exact ⟨tr, same, a, NixInvocation.rejected bad⟩

/-- Recover the activity buffer allocated for this call and the exact
callback on success. A trace may be absent or present with zero rows. -/
public theorem Submitted.observed {u v : World} {job : NixSelection} {publish}
    (posted : Submitted worker h (job.run nix h (some publish)) s u v t)
    {x y : World} {result : Store.Realization.Bundle} (ran : Returned worker h x (.ok result y)) :
    ∃ (seen : IO.Ref (Option (Array Store.Realization.Activity))), ∃ a b c rows,
      (IO.mkRef none : IO (IO.Ref (Option (Array Store.Realization.Activity)))) x = .ok seen a ∧
      let trace := some ((fun data => seen.set (some data)) : Store.Realization.Observer)
      NixInvocation.Built nix job.origin job.target job.storeDir job.job job.output trace a b result ∧
      (seen.get : IO _) b = .ok rows c ∧
      match rows with | some data => (publish h result data : IO Unit) c = .ok () y | none => c = y := by
  (apply Triple.of_ok (posted.returned_iff.mp ran); unfold NixSelection.run NixSelection.runObserved; vcgen)
  · subst_vars; exact ⟨_, _, _, _, some _, (EIO.lift_BaseIO_eq _ _).trans (by rw [‹IO.mkRef none x = _›]),
      NixInvocation.realized ‹_›, ST.Ref.get_IO_eq_ok.mpr ‹_›, (EIO.lift_BaseIO_eq _ _).trans (by rw [‹publish _ _ _ _ = _›])⟩
  · subst_vars; obtain rfl : ‹Option (Array Store.Realization.Activity)› = none := by cases ‹Option _› <;> simp_all
    exact ⟨_, _, _, _, none, (EIO.lift_BaseIO_eq _ _).trans (by rw [‹IO.mkRef none x = _›]),
      NixInvocation.realized ‹_›, ST.Ref.get_IO_eq_ok.mpr ‹_›, rfl⟩

/-- The worker service's pure selector chooses this same launch. Even
an overlapping static profile cannot override a dynamic match. -/
public theorem select_dynamic {profiles : Std.HashMap String NixSelection}
    {encoded : String} {work : String → Except String String}
    {route : ProvisionedScope} {expected : LaunchDescriptor.Expected} {launch : Launch route.launch expected}
    (selected : work encoded = .ok descriptor) (dynamic : scopeFor scopes descriptor = some route)
    (resolved : resolve route.launch descriptor = .ok ⟨expected, launch⟩) :
    selectWork profiles scopes work encoded = some launch.selection := by
  simp [selectWork, selected, Except.toOption, dynamic, resolved]

/-- The named worker's successful Start submits exactly the action for
the launch selected during preparation. Its claim names the original
dispatch and instance even if the outer Start reply is subsequently lost.
No scheduling or completion of the submitted task is assumed. -/
public theorem staged_task {opened installed x y z : World} {i : WorkerInstance}
    {trust : Bool} {observer : Option (NixObserver UInt64 UInt64 String)}
    {profiles : Std.HashMap String NixSelection} {failure : IO.Error} {configured : WorkerB}
    (created : NamedAuthority.openNix route call nix (fun encoded => do
      let some job := selectWork profiles scopes
        (fun value => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret value) encoded | throw failure
      return job) trust (.bound i) observer opened = .ok worker installed)
    (checked : checkLaunches worker nix scopes (fun encoded => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret encoded) x = .ok configured y)
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) = .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩) (started : configured.start h z = .ok .started t) :
    ∃ a b c u v expected, ∃ launch : Launch scope expected, ∃ receipt prepared j,
      worker.Probed h z a b ∧ Delivered call a b (route, .current h) (.current true) ∧
      resolve scope descriptor = .ok ⟨expected, launch⟩ ∧
      Store.DerivationReplica.stageAdvertised nix (endpoints scope cache h).1
        (endpoints scope cache h).2 launch.request b = .ok receipt j ∧
      launch.prepare nix j = .ok prepared c ∧ worker.Rechecked h c u ∧
      Delivered call u v (route, .claimAt h i) (.claim .acquired) ∧
      Submitted configured h (launch.selection.run nix h observer) z u v t := by
  obtain ⟨a, b, c, u, v, probe, currentCall, staged, rechecked, claim, posted⟩ := staged_start created checked selected dynamic started
  obtain ⟨expected, launch, receipt, prepared, j, _, resolved, copied, ready⟩ := staged
  refine ⟨a, b, c, u, v, expected, launch, receipt, prepared, j,
    probe, currentCall, resolved, copied, ready, rechecked, claim, posted, ?_⟩
  have choice := select_dynamic (profiles := profiles) (encoded := h.dispatch.descriptor)
    (work := fun value => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret value) selected dynamic resolved
  have hcfg := checkLaunches_eq checked dynamic; subst hcfg
  unfold NamedAuthority.openNix NamedAuthority.openWorker openDirectWorker at created
  obtain ⟨_, _, _, rest⟩ := EIO.bind_ok created; obtain ⟨_, _, _, done⟩ := EIO.bind_ok rest
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok done; simp only [Worker.withLaunchCheck, choice, pure_bind]

/-- A successful maintenance call used the requested cursor and owner
to reconstruct the exact attachment checked at release. -/
public theorem retry_closed {journal : Journal UInt64 UInt64 String}
    {directory : System.FilePath} {profile : ProvisionedScope} {route : Route}
    {history : String} {cursor : ManagedCursor}
    (released : InputRetention.retry directory nix profile route history journal cursor s = .ok .released t) :
    ∃ h : DispatchHandle, ∃ id : ExecutionIdentity, ∃ registry authority lineage root x y a b c,
      journal.lineage = some lineage ∧ lineage.identity = history ∧
      Store.Retention.Registry.tryReadSingleAttachment registry id.occurrence x =
        .ok (some (InputRetention.encode route.history route.scope id h, root)) y ∧
      h.key = cursor.key ∧ h.dispatch.assignment = cursor.assignment ∧
      h.dispatch.claimant = route.claimant ∧ InputClosed journal h id a b ∧
      Store.Retention.ReleaseAuthority.tryReleaseAttached authority id.occurrence
        (InputRetention.encode route.history route.scope id h) c = .ok .released t := by
  (apply Triple.of_ok released; unfold InputRetention.retry; vcgen; all_goals try contradiction)
  cases ‹Option _› with
  | none => contradiction
  | some pair =>
    subst_vars; simp_all only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq]
    obtain ⟨address, attached⟩ := (by assumption : _ = _ ∧ _ = _)
    exact ⟨h, id, registry, authority, _, _, _, _, _, _, _, rfl, ‹_›,
      by rw [address, attached]; exact ‹Store.Retention.Registry.tryReadSingleAttachment _ _ _ = _›,
      rfl, rfl, rfl, input_finished ‹_›,
      by rw [address, attached]; exact ‹Store.Retention.ReleaseAuthority.tryReleaseAttached _ _ _ _ = _›⟩

end
end Hydra.Protocol.NamedAuthority
