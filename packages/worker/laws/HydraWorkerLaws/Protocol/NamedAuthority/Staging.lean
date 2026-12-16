module

public import HydraWorkerLaws.ExecutionAuthority.Prelaunch
public import HydraNixExecution.LaunchScope.InputRetention
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraNixExecution.NamedAuthority
public import HydraWorkerLaws.Protocol.NamedAuthority
public import HydraStoreLaws.DerivationReplica.Advertised
public import HydraStoreLaws.RealizationRefinement.Invocation
import all HydraNixExecution.LaunchScope
import all HydraNixExecution.NamedAuthority
import all HydraNixExecution.ExecutionAuthority
import HydraFoundation.EST
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Prelaunch
import all HydraNixExecution.LaunchScope.Preparation
import all HydraNixExecution.LaunchScope.InputRetention
import all HydraWorker.NamedAuthority.Worker
import all Init.System.IO
import all Init.System.ST

/-! Workers inspect the grant before staging a dynamic derivation.
Only a later claim can authorize submission of the realization. -/

namespace Hydra.Protocol.NamedAuthority

open Hydra.Agent Hydra.Agent.LaunchScope Hydra.Agent.LaunchScope.Preparation
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {nix : System.FilePath} {h : DispatchHandle} {descriptor : String}
  {scope : Scope} {cache : Store.Nix.Client} {scopes : Std.HashMap String ProvisionedScope}
  {s t a b c : Token}

/-- The exact descriptor resolved, staging returned a receiving receipt
and the origin passed the launch's system and output checks. -/
@[expose] public def Staged (nix : System.FilePath) (scope : Scope) (cache : Store.Nix.Client)
    (descriptor : String) (h : DispatchHandle) (b c : Token) : Prop :=
  let pair := endpoints scope cache h
  ∃ expected, ∃ launch : Launch scope expected, ∃ receipt prepared z,
    LaunchDescriptor.decode descriptor = .ok (.exact expected) ∧
    resolve scope descriptor = .ok ⟨expected, launch⟩ ∧
    Store.DerivationReplica.stageAdvertised nix pair.1 pair.2 launch.request b = .ok receipt z ∧
    launch.prepare nix z = .ok prepared c

private theorem discarded {α : Type} {action : IO α}
    (ok : discard action s = .ok () t) : ∃ x, action s = .ok x t := by
  change (do let _ ← action; pure () : IO Unit) s = _ at ok
  obtain ⟨x, _, got, done⟩ := EST.bind_ok.mp ok
  cases done
  exact ⟨x, got⟩

private theorem prepared
    (ok : prepareLaunch ⟨scope, .direct cache⟩ descriptor nix h b = .ok () c) :
    Staged nix scope cache descriptor h b c := by
  unfold prepareLaunch at ok
  obtain ⟨⟨expected, launch⟩, u, got, rest⟩ := EST.bind_ok.mp ok
  have eq : resolve scope descriptor = .ok ⟨expected, launch⟩ ∧ b = u := by
    change IO.ofExcept (resolve scope descriptor) b = _ at got
    cases result : resolve scope descriptor <;> rw [result] at got <;> cases got
    exact ⟨rfl, rfl⟩
  obtain ⟨resolved, rfl⟩ := eq
  dsimp only [endpoints] at rest
  obtain ⟨_, z, copied, checked⟩ := EST.bind_ok.mp rest
  obtain ⟨receipt, copied⟩ := discarded copied
  obtain ⟨prepared, checked⟩ := discarded checked
  exact ⟨expected, launch, receipt, prepared, z, resolve_exact resolved, resolved, copied, checked⟩

private theorem staged_preflight
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) =
      .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (ready : preflight nix scopes (fun d => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret d)
      h b = .ok true c) :
    Staged nix scope cache descriptor h b c := by
  unfold preflight at ready
  obtain ⟨details, d, work, rest⟩ := EST.bind_ok.mp ready
  simp only [selected] at work
  change EST.Out.ok descriptor b = EST.Out.ok details d at work
  cases work
  rw [dynamic] at rest
  obtain ⟨_, _, ran, done⟩ := EST.bind_ok.mp rest
  cases done
  exact prepared ran

variable {worker : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle}
  {route : Route} {call : Call}

private theorem current
    (uses : worker.UsesExecutionAt h (route.execution call h))
    (probe : worker.Probed h s a b) :
    Delivered call a b (route, .current h) (.current true) := by
  obtain ⟨_, _, _, dispatch⟩ := probe
  unfold ExecutionAuthority.Worker.UsesExecutionAt at uses
  rw [uses] at dispatch
  simp only [Route.execution, ↓reduceIte] at dispatch
  obtain ⟨reply, _, called, done⟩ := EST.bind_ok.mp dispatch
  cases reply with
  | current value =>
    cases value <;> cases done
    exact exchange_iff.mpr ⟨called, rfl⟩
  | _ => cases done

/-- On a named worker configured for a direct cache, a fresh Start observed
the dispatch as current, staged its exact work and passed the launch check
before acquiring the instance-bound permission and posting the task. -/
public theorem staged_start {opened installed x y z : Token} {i : WorkerInstance}
    {resolveWork : String → IO ExecutionAuthority.NixSelection} {trust : Bool}
    {observer : Option (ExecutionAuthority.NixObserver UInt64 UInt64 String)}
    {configured : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle}
    (created : NamedAuthority.openNix route call nix resolveWork trust (.bound i) observer opened =
      .ok worker installed)
    (checked : checkLaunches worker nix scopes
      (fun encoded => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret encoded) x =
      .ok configured y)
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) =
      .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (started : configured.start h z = .ok .started t) :
    ∃ a b c u v, worker.Probed h z a b ∧
      Delivered call a b (route, .current h) (.current true) ∧
      Staged nix scope cache descriptor h b c ∧ worker.Rechecked h c u ∧
      Delivered call u v (route, .claimAt h i) (.claim .acquired) ∧
      configured.Handoff h z u v t := by
  have used := NamedAuthority.openNix_uses_journal created
  have guard := NamedAuthority.openNix_uses_execution created h
  unfold checkLaunches at checked
  split at checked
  · rename_i empty
    simp [scopeFor, empty] at dynamic
  cases checked
  obtain ⟨u, v, delivered, handoff⟩ := start_claim (used.withLaunchCheck _) started
  obtain ⟨a, b, c, probe, ready, pending⟩ := handoff.checked
  refine ⟨a, b, c, u, v, probe, current guard probe, ?_, pending, delivered, handoff⟩
  exact staged_preflight selected dynamic ready

/-- A managed boundary may use the same advertised transfer when origin
and execution share a store. The exact dispatch is probed and prepared
before its occurrence can acquire the managed launch permission. -/
public theorem managed_staged_start {Decision : Type} {x y z : Token}
    {initial configured : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {journal claims boundary}
    (route : initial.ManagedLaunch journal claims boundary)
    (checked : checkLaunches initial nix scopes
      (fun d => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret d) x = .ok configured y)
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) =
      .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (started : configured.start h z = .ok .started t) :
    ∃ a b c u v, initial.Probed h z a b ∧
      Staged nix scope cache descriptor h b c ∧ initial.Rechecked h c u ∧
      claims.claim h.key h.dispatch (boundary.identity h) u = .ok .acquired v ∧
      configured.Handoff h z u v t := by
  unfold checkLaunches at checked
  split at checked
  · rename_i empty
    simp [scopeFor, empty] at dynamic
  cases checked
  obtain ⟨u, v, claim, handoff⟩ := (route.withLaunchCheck _).start started
  obtain ⟨a, b, c, probe, ready, pending⟩ := handoff.checked
  exact ⟨a, b, c, u, v, probe, staged_preflight selected dynamic ready, pending, claim, handoff⟩

/-- The guarded claim belongs to the very occurrence whose receiving
receipt was rooted. The store must remain protected through execution. -/
public theorem retained_start {Decision : Type} {owner : InputRetention}
    {initial : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {journal claims}
    (route : initial.ManagedLaunch journal claims (owner.managed nix scopes))
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) =
      .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (started : (initial.withLaunchCheck (owner.preflight nix scopes)).start h s = .ok .started t) :
    let pair := endpoints scope cache h
    ∃ expected, ∃ launch : Launch scope expected, ∃ a b c d e f u v receipt registry authority pin prepared,
      initial.Probed h s a b ∧ resolve scope descriptor = .ok ⟨expected, launch⟩ ∧
      Store.DerivationReplica.stageAdvertised nix pair.1 pair.2 launch.request b = .ok receipt c ∧
      owner.registry nix scope c = .ok (registry, authority) d ∧
      registry.ensure (owner.boundary.occurrence h) receipt.destination (some (owner.attachment h)) d =
        .ok pin e ∧ launch.prepare nix e = .ok prepared f ∧ initial.Rechecked h f u ∧
      claims.claim h.key h.dispatch (owner.boundary.identity h) u = .ok .acquired v ∧
      (initial.withLaunchCheck (owner.preflight nix scopes)).Handoff h s u v t := by
  obtain ⟨u, v, claim, handoff⟩ := (route.withLaunchCheck _).start started
  obtain ⟨a, b, f, probe, ready, pending⟩ := handoff.checked
  unfold InputRetention.preflight InputRetention.work at ready
  obtain ⟨details, x, work, rest⟩ := EST.bind_ok.mp ready
  simp only [selected] at work
  change EST.Out.ok descriptor b = EST.Out.ok details x at work
  cases work
  rw [dynamic] at rest
  dsimp only at rest
  obtain ⟨⟨expected, launch⟩, y, got, rest⟩ := EST.bind_ok.mp rest
  have eq : resolve scope descriptor = .ok ⟨expected, launch⟩ ∧ b = y := by
    change IO.ofExcept (resolve scope descriptor) b = _ at got
    cases result : resolve scope descriptor <;> rw [result] at got <;> cases got
    exact ⟨rfl, rfl⟩
  obtain ⟨resolved, rfl⟩ := eq
  obtain ⟨receipt, c, staged, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨⟨registry, authority⟩, d, opened, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨pin, e, rooted, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨prepared, _, checked, done⟩ := EST.bind_ok.mp rest
  cases done
  exact ⟨expected, launch, a, b, c, d, e, _, u, v, receipt, registry, authority, pin, prepared,
    probe, resolved, staged, opened, rooted, checked, pending, claim, handoff⟩

/-- Retirement for an advertised profile passes through the original
boundary's whole-attempt check, then the exact attached release. -/
public theorem retained_quiet {owner : InputRetention} {quiet}
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) =
      .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (joined : owner.quiesce nix scopes (owner.boundary.identity h) h s =
      .ok (some (quiet, .ok ())) t) :
    quiet.identity = owner.boundary.identity h ∧
    ∃ a b registry authority,
      owner.boundary.quiesce (owner.boundary.identity h) h s = .ok (some quiet) a ∧
      owner.registry nix scope a = .ok (registry, authority) b ∧
      authority.tryReleaseAttached (owner.boundary.occurrence h) (owner.attachment h) b =
        .ok .released t := by
  unfold InputRetention.quiesce InputRetention.work at joined
  obtain ⟨outcome, a, drained, rest⟩ := EST.bind_ok.mp joined
  cases outcome with
  | none => cases rest
  | some receipt =>
    dsimp only at rest
    split at rest
    · rename_i same
      simp only [BEq.rfl, Bool.true_and, beq_iff_eq] at same
      simp only [selected, dynamic] at rest
      obtain ⟨result, u, ran, done⟩ := EST.bind_ok.mp rest
      cases done
      have cleaned : owner.cleanup nix scope h a = .ok () t := by
        change BaseIO.toEIO (owner.cleanup nix scope h).toBaseIO a = _ at ran
        unfold BaseIO.toEIO EIO.toBaseIO at ran
        cases eq : owner.cleanup nix scope h a <;> rw [eq] at ran <;> cases ran
        rfl
      unfold InputRetention.cleanup at cleaned
      obtain ⟨⟨registry, authority⟩, b, opened, rest⟩ := EST.bind_ok.mp cleaned
      obtain ⟨result, _, released, done⟩ := EST.bind_ok.mp rest
      cases result <;> cases done
      exact ⟨same, a, b, registry, authority, drained, opened, released⟩
    · cases rest

/-- A cleanup error after a verified join is reported independently.
The worker receives the original evidence even if diagnostic IO fails. -/
public theorem cleanup_failed {owner : InputRetention} {quiet id} {error : IO.Error}
    (joined : owner.quiesce nix scopes id h s = .ok (some (quiet, .error error)) t) :
    ∃ u, (owner.managed nix scopes).quiesce id h s = .ok (some quiet) u := by
  unfold InputRetention.managed
  let report := IO.eprintln s!"managed inputs {id.occurrence}: {error}"
  exact ⟨(report.toBaseIO t).state, EST.bind_ok.mpr ⟨_, _, joined, rfl⟩⟩

open Hydra.Agent.Recovery (ExecutionIdentity Journal ManagedCursor)

/-- Retirement excluded the occurrence permanently, or this same retired
claim already carries the worker's positive physical disposition. -/
public def InputClosed (journal : Journal UInt64 UInt64 String) (h : DispatchHandle)
    (id : ExecutionIdentity) (s t : Token) : Prop :=
  journal.read h.key h.dispatch s = .ok .retiredUnused t ∨
  ∃ a managed permission,
    journal.read h.key h.dispatch s = .ok .retiredClaimed a ∧
    journal.managed = some managed ∧ managed.read h.key h.dispatch a = .ok (some permission) t ∧
    permission.identity = id ∧ (permission.quiescence = some "whole-action-joined" ∨
      permission.quiescence = some "prevented-before-launch")

public theorem input_finished {journal : Journal UInt64 UInt64 String} {id : ExecutionIdentity}
    (ready : InputRetention.finished journal h id s = .ok true t) :
    InputClosed journal h id s t := by
  unfold InputRetention.finished at ready
  obtain ⟨status, u, read, ready⟩ := EST.bind_ok.mp ready
  cases status <;> try cases ready
  case retiredUnused => exact .inl read
  cases observed : journal.managed with
  | none => rw [observed] at ready; cases ready
  | some managed =>
    rw [observed] at ready
    obtain ⟨receipt, v, closed, done⟩ := EST.bind_ok.mp ready
    cases receipt with
    | none => cases done
    | some receipt =>
      change EST.Out.ok _ v = EST.Out.ok true t at done
      injection done with ok eq
      subst v
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
      exact .inr ⟨u, managed, receipt, read, observed, closed, ok⟩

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
  unfold InputRetention.retry at released
  cases policy : profile.cache <;> rw [policy] at released <;> try cases released
  cases pin : journal.lineage <;> rw [pin] at released <;> try cases released
  dsimp only at released
  split at released
  case isFalse => cases released
  rename_i native
  obtain ⟨boundary, _, _, released⟩ := EST.bind_ok.mp released
  obtain ⟨_, _, _, released⟩ := EST.bind_ok.mp released
  obtain ⟨present, _, _, released⟩ := EST.bind_ok.mp released
  cases present
  · cases released
  obtain ⟨⟨registry, authority⟩, x, _, released⟩ := EST.bind_ok.mp released
  obtain ⟨attachment, y, loaded, released⟩ := EST.bind_ok.mp released
  cases attachment with
  | none => cases released
  | some pair =>
    obtain ⟨bytes, root⟩ := pair
    obtain ⟨json, _, _, released⟩ := EST.bind_ok.mp released
    obtain ⟨operation, _, _, released⟩ := EST.bind_ok.mp released
    obtain ⟨descriptor, _, _, released⟩ := EST.bind_ok.mp released
    dsimp only at released
    split at released
    case isFalse => cases released
    rename_i same
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨_, _, _, released⟩ := EST.bind_ok.mp released
    obtain ⟨⟨expected, launch⟩, _, _, released⟩ := EST.bind_ok.mp released
    dsimp only at released
    split at released
    case isFalse => cases released
    obtain ⟨_, a, _, released⟩ := EST.bind_ok.mp released
    obtain ⟨passed, b, checked, released⟩ := EST.bind_ok.mp released
    cases passed
    · cases released
    obtain ⟨_, c, _, released⟩ := EST.bind_ok.mp released
    obtain ⟨address, attached⟩ := same
    refine ⟨_, _, registry, authority, _, root, x, y, a, b, c, rfl, beq_iff_eq.mp native,
      ?_, rfl, rfl, rfl, input_finished checked, ?_⟩
    · rw [address, attached]
      exact loaded
    · rw [address, attached]
      exact released

/-- A failed advertised transfer ends this fresh Start at the failure's
IO state, before the locked claim. It grants no authority to release. -/
public theorem staging_failed {Decision : Type} {x y : Token} {error : IO.Error}
    {initial configured : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {expected : LaunchDescriptor.Expected} {launch : Launch scope expected}
    (checked : checkLaunches initial nix scopes
      (fun d => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret d) x = .ok configured y)
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) =
      .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (resolved : resolve scope descriptor = .ok ⟨expected, launch⟩)
    (probe : initial.Probed h s a b)
    (failed : Store.DerivationReplica.stageAdvertised nix (endpoints scope cache h).1
      (endpoints scope cache h).2 launch.request b = .error error t) :
    configured.start h s = .error error t := by
  unfold checkLaunches at checked
  split at checked
  · rename_i empty
    simp [scopeFor, empty] at dynamic
  cases checked
  apply probe.failed
  unfold preflight
  refine EST.bind_error.mpr (.inr ⟨descriptor, b, ?_, ?_⟩)
  · simp only [selected]
    rfl
  rw [dynamic]
  apply EST.bind_error.mpr
  left
  unfold prepareLaunch
  refine EST.bind_error.mpr (.inr ⟨⟨expected, launch⟩, b, ?_, ?_⟩)
  · rw [resolved]
    rfl
  dsimp only
  exact EST.bind_error.mpr (.inl (EST.bind_error.mpr (.inl failed)))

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
      launch.prepare nix z = .ok prepared c ∧
      prepared.observed.observation.derivation.system ∈ scope.systems ∧
      receipt.root.path = expected.derivationPath ∧
      receipt.destination.selector = scope.target.store ∧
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
public def Submitted (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (h : DispatchHandle) (action : IO Store.Realization.Bundle) (s u v t : Token) : Prop :=
  worker.Handoff h s u v t ∧ worker.execute h = action

/-- The action posted on the exact worker cache entry. -/
public theorem Submitted.handoff {u v : Token} {action}
    (posted : Submitted worker h action s u v t) : worker.Handoff h s u v t :=
  posted.1

/-- The configured action at these IO boundaries. Attribution to a
particular posted task is a runtime premise. -/
public def Returned (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (h : DispatchHandle) (x : Token) (out : EST.Out IO.Error IO.RealWorld Store.Realization.Bundle) :
    Prop := worker.execute h x = out

/-- Relate the private action to the supplied operation on every return,
including failures. This equation does not expose a worker launch method. -/
public theorem Submitted.returned_iff {u v x : Token} {action out}
    (posted : Submitted worker h action s u v t) :
    Returned worker h x out ↔ action x = out := by
  unfold Returned
  rw [posted.2]

/-- If the posted action actually returns a bundle, the same bundle came
from the configured realization call. Activity capture can perform
additional IO both before and after that call. -/
public theorem Submitted.realized {u v : Token} {job : NixSelection} {observer}
    (posted : Submitted worker h (job.run nix h observer) s u v t)
    {result : Store.Realization.Bundle} {x y : Token}
    (ran : Returned worker h x (.ok result y)) :
    ∃ trace a b, Agent.realizeFrom nix job.origin job.target job.storeDir job.job job.output
      trace a = .ok result b ∧ trace.isSome = observer.isSome := by
  have ran := posted.returned_iff.mp ran
  unfold NixSelection.run NixSelection.runObserved at ran
  cases observer with
  | none =>
    obtain ⟨_, _, read, rest⟩ := EST.bind_ok.mp ran
    cases rest
    exact ⟨none, _, _, read, rfl⟩
  | some callback =>
    obtain ⟨_, _, _, restRead⟩ := EST.bind_ok.mp ran
    obtain ⟨_, _, found, finish⟩ := EST.bind_ok.mp restRead
    obtain ⟨_, _, _, done⟩ := EST.bind_ok.mp finish
    split at done
    · obtain ⟨_, _, _, ret⟩ := EST.bind_ok.mp done
      cases ret
      exact ⟨_, _, _, found, rfl⟩
    · cases done
      exact ⟨_, _, _, found, rfl⟩

/-- After selection, an IO error from the submitted action is the same
error returned by realization. It leaves physical effects uncertain. -/
public theorem Submitted.failed {u v : Token} {job : NixSelection} {observer}
    (posted : Submitted worker h (job.run nix h observer) s u v t)
    {error : IO.Error} {x y : Token}
    (ran : Returned worker h x (.error error y)) :
    ∃ trace a, Agent.realizeFrom nix job.origin job.target job.storeDir job.job job.output
      trace a = .error error y ∧ trace.isSome = observer.isSome := by
  have ran := posted.returned_iff.mp ran
  unfold NixSelection.run NixSelection.runObserved at ran
  cases observer with
  | none =>
    rcases EST.bind_error.mp ran with failed | ⟨_, _, _, done⟩
    · exact ⟨none, x, failed, rfl⟩
    · cases done
  | some callback =>
    rcases EST.bind_error.mp ran with failed | ⟨_, _, _, next⟩
    · cases failed
    rcases EST.bind_error.mp next with failed | ⟨_, _, _, finish⟩
    · exact ⟨_, _, failed, rfl⟩
    rcases EST.bind_error.mp finish with failed | ⟨_, _, _, done⟩
    · cases failed
    split at done
    · rcases EST.bind_error.mp done with failed | ⟨_, _, _, done⟩
      · cases failed
      · cases done
    · cases done

/-- Classify the returned action of this named dispatch. The command
observation is internal to the worker. Posting alone supplies no return. -/
public theorem Submitted.invocation {u v : Token} {job : NixSelection} {observer}
    (posted : Submitted worker h (job.run nix h observer) s u v t)
    {x : Token} {out : EST.Out IO.Error IO.RealWorld Store.Realization.Bundle}
    (ran : Returned worker h x out) :
    ∃ trace : Option Store.Realization.Observer, trace.isSome = observer.isSome ∧
      match out with
      | .ok result _ => ∃ a b, NixInvocation.Built nix job.origin job.target job.storeDir
          job.job job.output trace a b result
      | .error err y => ∃ a, NixInvocation.Rejected nix job.origin job.target job.storeDir
          job.job job.output trace a y err := by
  cases out with
  | ok result y =>
    obtain ⟨trace, a, b, got, same⟩ := posted.realized ran
    exact ⟨trace, same, a, b, NixInvocation.realized got⟩
  | error err y =>
    obtain ⟨trace, a, bad, same⟩ := posted.failed ran
    exact ⟨trace, same, a, NixInvocation.rejected bad⟩

/-- Recover the activity buffer allocated for this call and the exact
callback on success. A trace may be absent or present with zero rows. -/
public theorem Submitted.observed {u v : Token} {job : NixSelection} {publish}
    (posted : Submitted worker h (job.run nix h (some publish)) s u v t)
    {x y : Token} {result : Store.Realization.Bundle}
    (ran : Returned worker h x (.ok result y)) :
    ∃ (seen : IO.Ref (Option (Array Store.Realization.Activity))), ∃ a b c rows,
      (IO.mkRef none : IO (IO.Ref (Option (Array Store.Realization.Activity)))) x = .ok seen a ∧
      let trace := some ((fun data => seen.set (some data)) : Store.Realization.Observer)
      NixInvocation.Built nix job.origin job.target job.storeDir job.job job.output trace a b result ∧
      (seen.get : IO _) b = .ok rows c ∧
      match rows with
      | some data => (publish h result data : IO Unit) c = .ok () y
      | none => c = y := by
  have ran := posted.returned_iff.mp ran
  unfold NixSelection.run NixSelection.runObserved at ran
  obtain ⟨seen, a, allocated, rest⟩ := EST.bind_ok.mp ran
  obtain ⟨_, b, built, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨rows, c, read, rest⟩ := EST.bind_ok.mp rest
  cases rows with
  | none =>
    obtain ⟨_, _, pair, done⟩ := EST.bind_ok.mp rest
    cases pair
    cases done
    exact ⟨seen, a, b, _, none, allocated, NixInvocation.realized built, read, rfl⟩
  | some data =>
    obtain ⟨⟨⟩, _, called, rest⟩ := EST.bind_ok.mp rest
    obtain ⟨_, _, pair, done⟩ := EST.bind_ok.mp rest
    cases pair
    cases done
    exact ⟨seen, a, b, c, some data, allocated, NixInvocation.realized built, read, called⟩

/-- The worker service's pure selector chooses this same launch. Even
an overlapping static profile cannot override a dynamic match. -/
public theorem select_dynamic {profiles : Std.HashMap String NixSelection}
    {encoded : String} {work : String → Except String String}
    {route : ProvisionedScope} {expected : LaunchDescriptor.Expected}
    {launch : Launch route.launch expected}
    (selected : work encoded = .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some route)
    (resolved : resolve route.launch descriptor = .ok ⟨expected, launch⟩) :
    selectWork profiles scopes work encoded = some launch.selection := by
  simp [selectWork, selected, Except.toOption, dynamic, resolved]

/-- The named worker's successful Start submits exactly the action for
the launch selected during preparation. Its claim names the original
dispatch and instance even if the outer Start reply is subsequently lost.
No scheduling or completion of the submitted task is assumed. -/
public theorem staged_task {opened installed x y z : Token} {i : WorkerInstance}
    {trust : Bool} {observer : Option (NixObserver UInt64 UInt64 String)}
    {profiles : Std.HashMap String NixSelection} {failure : IO.Error}
    {configured : Worker UInt64 UInt64 String Store.Realization.Bundle}
    (created : NamedAuthority.openNix route call nix (fun encoded => do
      let some job := selectWork profiles scopes
        (fun value => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret value) encoded
        | throw failure
      return job) trust (.bound i) observer opened = .ok worker installed)
    (checked : checkLaunches worker nix scopes
      (fun encoded => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret encoded) x =
      .ok configured y)
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) =
      .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (started : configured.start h z = .ok .started t) :
    ∃ a b c u v expected, ∃ launch : Launch scope expected, ∃ receipt prepared j,
      worker.Probed h z a b ∧ Delivered call a b (route, .current h) (.current true) ∧
      resolve scope descriptor = .ok ⟨expected, launch⟩ ∧
      Store.DerivationReplica.stageAdvertised nix (endpoints scope cache h).1
        (endpoints scope cache h).2 launch.request b = .ok receipt j ∧
      launch.prepare nix j = .ok prepared c ∧ worker.Rechecked h c u ∧
      Delivered call u v (route, .claimAt h i) (.claim .acquired) ∧
      Submitted configured h (launch.selection.run nix h observer) z u v t := by
  obtain ⟨a, b, c, u, v, probe, currentCall, staged, rechecked, claim, posted⟩ :=
    staged_start created checked selected dynamic started
  obtain ⟨expected, launch, receipt, prepared, j, _, resolved, copied, ready⟩ := staged
  refine ⟨a, b, c, u, v, expected, launch, receipt, prepared, j,
    probe, currentCall, resolved, copied, ready, rechecked, claim, posted, ?_⟩
  have choice := select_dynamic (profiles := profiles) (encoded := h.dispatch.descriptor)
    (work := fun value => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret value)
    selected dynamic (launch := launch) resolved
  unfold checkLaunches at checked
  split at checked
  · rename_i empty
    simp [scopeFor, empty] at dynamic
  cases checked
  unfold NamedAuthority.openNix NamedAuthority.openWorker openDirectWorker at created
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp created
  obtain ⟨_, _, _, done⟩ := EST.bind_ok.mp rest
  cases done
  simp only [Worker.withLaunchCheck, choice]
  rfl

end Hydra.Protocol.NamedAuthority
