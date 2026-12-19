module

public import HydraWorkerLaws.ExecutionAuthority.Prelaunch
public import HydraNixExecution.LaunchScope.InputRetention.Managed
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraNixExecution.NamedAuthority
public import HydraWorkerLaws.Protocol.NamedAuthority
public import HydraStoreNixLaws.DerivationReplica.Advertised
public import HydraStoreNixLaws.RealizationRefinement.Invocation
import all HydraNixExecution.LaunchScope
import all HydraNixExecution.NamedAuthority
import all HydraNixExecution.ExecutionAuthority
import HydraFoundationProof.WP
import all Init.System.ST
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Prelaunch
import all HydraNixExecution.LaunchScope.Preparation
import all HydraNixExecution.LaunchScope.InputRetention.Managed
import all HydraWorker.NamedAuthority.Worker
public import HydraWorkerLaws.ExecutionAuthority.Completion
public import HydraNixExecutionLaws.NamedAuthority
public import HydraNixExecutionLaws.LaunchScope

/-! Workers inspect the grant before staging a dynamic derivation.
Only a later claim can authorize submission of the realization. -/

namespace Hydra.Protocol.NamedAuthority

open Hydra.Agent Hydra.Agent.LaunchScope Hydra.Agent.LaunchScope.Preparation
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_bind_error {α β : Type} {x : IO α} {f : α → IO β}
    {e : IO.Error} {s t : Token} (err : (x >>= f) s = .error e t) :
    x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t := by
  apply Triple.of_error err
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error err' v => subst hu; intro he ht; subst he ht; exact .inl hxs
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok => trivial
    | error err' v => intro he ht; subst he ht; exact .inr ⟨a, u, ha, hfa⟩

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_pure {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem eio_pure_error_absurd {α : Type} {a : α} {e : IO.Error} {s t : Token}
    (h : (pure a : IO α) s = .error e t) : False :=
  Triple.of_error h (Triple.pure a fun _ _ => trivial)

private theorem eio_lift_baseio_error_absurd {α : Type} {x : BaseIO α} {e : IO.Error} {s t : Token}
    (h : (liftM x : IO α) s = .error e t) : False :=
  Triple.of_error h (Triple.intro fun _ _ =>
    (Spec.lift_BaseIO_EIO (ε := IO.Error) x (fun _ _ => True)
      (fun err u => err = e → u = t → False)).le_wp _
      (by rw [BaseIO.wp_apply_eq]; cases x _; trivial))

private theorem eio_throw_absurd {α : Type} {e : IO.Error} {a : α} {s t : Token}
    (h : (throw e : IO α) s = .ok a t) : False := by
  have hwp := (Spec.throw_EIO (ε := IO.Error) (α := α) e
    (fun _ _ => False) (fun _ _ => True)).le_wp s trivial
  rw [EIO.wp_apply_eq] at hwp
  dsimp only [throw, MonadExcept.throw, throwThe] at h
  rw [h] at hwp
  exact hwp

private theorem decoded {α : Type} {a : α} {raw : Except String α} {s t : Token}
    (ok : IO.ofExcept raw s = .ok a t) : raw = .ok a ∧ s = t := by
  have hwp := (Spec.ofExcept_IO raw
    (fun r u => r = a → u = t → raw = .ok a ∧ s = t)
    (fun _ _ => True)).le_wp s ⟨fun _ he hr hu => by subst hr hu; exact ⟨he, rfl⟩, fun _ _ => trivial⟩
  rw [EIO.wp_apply_eq, ok] at hwp
  exact hwp rfl rfl

private theorem ofExcept_ok_eq {ε α : Type} [ToString ε] (a : α) (s : Token) :
    (IO.ofExcept (Except.ok a : Except ε α)) s = .ok a s := by
  apply Triple.ok_of (Triple.intro fun w hw => ?_)
  rw [hw]
  exact (Spec.ofExcept_IO (.ok a : Except ε α) (fun r u => r = a ∧ u = s) (fun _ _ => False)).le_wp s
    ⟨fun _ h => by cases h; exact ⟨rfl, rfl⟩, fun _ h => by cases h⟩

private theorem lift_toBaseIO_ok {α : Type} {x : IO α} {a : α} {s t : Token}
    (h : (liftM x.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok a) t) :
    x s = .ok a t := by
  have hwp := (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x.toBaseIO
    (fun r u => r = .ok a → u = t → x s = .ok a t) (fun _ _ => True)).le_wp s
    ((Spec.toBaseIO_EIO x (fun r u => r = .ok a → u = t → x s = .ok a t) estack⟨⟩).le_wp s (by
      rw [EIO.wp_apply_eq]
      cases hx : x s with
      | ok _ _ => intro h1 h2; cases h1; subst h2; rfl
      | error _ _ => intro h1; cases h1))
  change (MonadLift.monadLift x.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok a) t at h
  rw [EIO.wp_apply_eq, h] at hwp
  exact hwp rfl rfl

private theorem lift_baseIO_eq {α : Type} (x : BaseIO α) (s : Token) :
    (liftM x : IO α) s = .ok (x s).val (x s).state := by
  apply Triple.ok_of (Triple.intro fun w hw => ?_)
  rw [hw]
  exact (Spec.monadLift_BaseIO_EIO (ε := IO.Error) x
    (fun r u => r = (x s).val ∧ u = (x s).state) (fun _ _ => False)).le_wp s
    (by rw [BaseIO.wp_apply_eq]; exact ⟨rfl, rfl⟩)

private theorem eio_map_of_ok {α β : Type} (f : α → β) {x : IO α} {a : α}
    {s t : Token} (hx : x s = .ok a t) :
    (f <$> x) s = .ok (f a) t := by
  rw [map_eq_pure_bind, EIO.bind_of_ok _ hx]
  exact eio_pure (f a) t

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
  obtain ⟨x, _, got, done⟩ := eio_bind_ok ok
  obtain ⟨_, rfl⟩ := eio_pure_ok done
  exact ⟨x, got⟩

private theorem prepared
    (ok : prepareLaunch ⟨scope, .direct cache⟩ descriptor nix h b = .ok () c) :
    Staged nix scope cache descriptor h b c := by
  unfold prepareLaunch at ok
  obtain ⟨⟨expected, launch⟩, u, got, rest⟩ := eio_bind_ok ok
  obtain ⟨resolved, rfl⟩ := decoded got
  dsimp only [endpoints] at rest
  obtain ⟨_, z, copied, checked⟩ := eio_bind_ok rest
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
  obtain ⟨details, d, work, rest⟩ := eio_bind_ok ready
  simp only [selected] at work
  obtain ⟨hdet, rfl⟩ := decoded work
  cases hdet
  rw [dynamic] at rest
  obtain ⟨_, _, ran, done⟩ := eio_bind_ok rest
  obtain ⟨_, rfl⟩ := eio_pure_ok done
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
  obtain ⟨reply, _, called, done⟩ := eio_bind_ok dispatch
  cases reply with
  | current value =>
    cases value
    · dsimp only at done
      simp only [Bool.false_eq_true, ↓reduceIte] at done
      cases (eio_pure_ok done).1
    · dsimp only at done
      simp only [↓reduceIte] at done
      obtain ⟨_, rfl⟩ := eio_pure_ok done
      exact exchange_iff.mpr ⟨called, rfl⟩
  | _ =>
    dsimp only at done
    exact False.elim (eio_throw_absurd done)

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
  obtain ⟨rfl, rfl⟩ := eio_pure_ok checked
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
  obtain ⟨rfl, rfl⟩ := eio_pure_ok checked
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
  obtain ⟨details, x, work, rest⟩ := eio_bind_ok ready
  simp only [selected] at work
  obtain ⟨hdet, rfl⟩ := decoded work
  cases hdet
  rw [dynamic] at rest
  dsimp only at rest
  obtain ⟨⟨expected, launch⟩, y, got, rest⟩ := eio_bind_ok rest
  obtain ⟨resolved, rfl⟩ := decoded got
  obtain ⟨receipt, c, staged, rest⟩ := eio_bind_ok rest
  obtain ⟨⟨registry, authority⟩, d, opened, rest⟩ := eio_bind_ok rest
  obtain ⟨pin, e, rooted, rest⟩ := eio_bind_ok rest
  obtain ⟨prepared, _, checked, done⟩ := eio_bind_ok rest
  obtain ⟨_, rfl⟩ := eio_pure_ok done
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
  obtain ⟨outcome, a, drained, rest⟩ := eio_bind_ok joined
  cases outcome with
  | none => cases (eio_pure_ok rest).1
  | some receipt =>
    dsimp only at rest
    split at rest
    · rename_i same
      simp only [BEq.rfl, Bool.true_and, beq_iff_eq] at same
      simp only [selected, dynamic] at rest
      obtain ⟨result, u, ran, done⟩ := eio_bind_ok rest
      obtain ⟨hret, hut⟩ := eio_pure_ok done
      subst u
      cases hret
      have cleaned : owner.cleanup nix scope h a = .ok () t :=
        lift_toBaseIO_ok ran
      unfold InputRetention.cleanup at cleaned
      obtain ⟨⟨registry, authority⟩, b, opened, rest⟩ := eio_bind_ok cleaned
      obtain ⟨result, _, released, done⟩ := eio_bind_ok rest
      cases result with
      | released =>
        obtain ⟨_, rfl⟩ := eio_pure_ok done
        exact ⟨same, a, b, registry, authority, drained, opened, released⟩
      | _ => exact False.elim (eio_throw_absurd done)
    · cases (eio_pure_ok rest).1

/-- A cleanup error after a verified join is reported independently.
The worker receives the original evidence even if diagnostic IO fails. -/
public theorem cleanup_failed {owner : InputRetention} {quiet id} {error : IO.Error}
    (joined : owner.quiesce nix scopes id h s = .ok (some (quiet, .error error)) t) :
    ∃ u, (owner.managed nix scopes).quiesce id h s = .ok (some quiet) u := by
  unfold InputRetention.managed
  dsimp only
  let report := IO.eprintln s!"managed inputs {id.occurrence}: {error}"
  refine ⟨(report.toBaseIO t).state, ?_⟩
  rw [EIO.bind_of_ok _ joined]
  dsimp only
  rw [EIO.bind_of_ok _ (by
    change (discard (liftM report.toBaseIO : IO (Except IO.Error Unit)) : IO PUnit) t = _
    rw [Functor.discard]
    exact eio_map_of_ok _ (lift_baseIO_eq report.toBaseIO t))]
  exact eio_pure (some quiet) _

open Hydra.Agent.Recovery (ExecutionIdentity Journal)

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
  obtain ⟨status, u, read, ready⟩ := eio_bind_ok ready
  cases status with
  | retiredUnused =>
    obtain ⟨_, rfl⟩ := eio_pure_ok ready
    exact .inl read
  | retiredClaimed =>
    cases observed : journal.managed with
    | none => rw [observed] at ready; cases (eio_pure_ok ready).1
    | some managed =>
      rw [observed] at ready
      obtain ⟨receipt, v, closed, done⟩ := eio_bind_ok ready
      cases receipt with
      | none => cases (eio_pure_ok done).1
      | some receipt =>
        obtain ⟨ok, eq⟩ := eio_pure_ok done
        subst v
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
        exact .inr ⟨u, managed, receipt, read, observed, closed, ok⟩
  | _ => cases (eio_pure_ok ready).1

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
  obtain ⟨rfl, rfl⟩ := eio_pure_ok checked
  apply probe.failed
  unfold preflight
  rw [EIO.bind_of_ok _ (by simp only [selected]; exact ofExcept_ok_eq descriptor b)]
  rw [dynamic]
  dsimp only
  rw [EIO.bind_of_error _ ?_]
  unfold prepareLaunch
  rw [EIO.bind_of_ok _ (by rw [resolved]; exact ofExcept_ok_eq (ε := String) (⟨expected, launch⟩ : Sigma (Launch scope)) b)]
  dsimp only
  exact EIO.bind_of_error _ (EIO.bind_of_error _ failed)

/-- A transfer failure in the retaining launch check ends Start at that same
IO state, before the registry is opened or the managed claim is attempted. -/
public theorem retained_staging_failed {Decision : Type} {owner : InputRetention} {error : IO.Error}
    {initial : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {expected : LaunchDescriptor.Expected} {launch : Launch scope expected}
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) =
      .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (resolved : resolve scope descriptor = .ok ⟨expected, launch⟩)
    (probe : initial.Probed h s a b)
    (failed : Store.DerivationReplica.stageAdvertised nix (endpoints scope cache h).1
      (endpoints scope cache h).2 launch.request b = .error error t) :
    (initial.withLaunchCheck (owner.preflight nix scopes)).start h s = .error error t := by
  apply probe.failed
  unfold InputRetention.preflight InputRetention.work
  rw [EIO.bind_of_ok _ (by simp only [selected]; exact ofExcept_ok_eq descriptor b)]
  rw [dynamic]
  dsimp only
  rw [EIO.bind_of_ok _ (by rw [resolved]; exact ofExcept_ok_eq (ε := String) (⟨expected, launch⟩ : Sigma (Launch scope)) b)]
  dsimp only
  exact EIO.bind_of_error _ failed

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
    obtain ⟨_, _, read, rest⟩ := eio_bind_ok ran
    simp only [pure_bind] at rest
    obtain ⟨rfl, rfl⟩ := eio_pure_ok rest
    exact ⟨none, _, _, read, rfl⟩
  | some callback =>
    obtain ⟨_, _, _, restRead⟩ := eio_bind_ok ran
    obtain ⟨_, _, found, finish⟩ := eio_bind_ok restRead
    obtain ⟨_, _, _, done⟩ := eio_bind_ok finish
    simp only [pure_bind] at done
    split at done
    · obtain ⟨_, _, _, ret⟩ := eio_bind_ok done
      obtain ⟨rfl, rfl⟩ := eio_pure_ok ret
      exact ⟨_, _, _, found, rfl⟩
    · obtain ⟨rfl, rfl⟩ := eio_pure_ok done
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
    rcases eio_bind_error ran with failed | ⟨_, _, _, done⟩
    · exact ⟨none, x, failed, rfl⟩
    · simp only [pure_bind] at done
      exact False.elim (eio_pure_error_absurd done)
  | some callback =>
    rcases eio_bind_error ran with failed | ⟨_, _, _, next⟩
    · exact False.elim (eio_lift_baseio_error_absurd failed)
    rcases eio_bind_error next with failed | ⟨_, _, _, finish⟩
    · exact ⟨_, _, failed, rfl⟩
    rcases eio_bind_error finish with failed | ⟨_, _, _, done⟩
    · exact False.elim (by dsimp only [ST.Ref.get] at failed; exact eio_lift_baseio_error_absurd failed)
    simp only [pure_bind] at done
    split at done
    · rcases eio_bind_error done with failed | ⟨_, _, _, done⟩
      · exact False.elim (eio_lift_baseio_error_absurd failed)
      · exact False.elim (eio_pure_error_absurd done)
    · exact False.elim (eio_pure_error_absurd done)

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
  obtain ⟨seen, a, allocated, rest⟩ := eio_bind_ok ran
  obtain ⟨_, b, built, rest⟩ := eio_bind_ok rest
  obtain ⟨rows, c, read, rest⟩ := eio_bind_ok rest
  cases rows with
  | none =>
    obtain ⟨_, _, pair, done⟩ := eio_bind_ok rest
    obtain ⟨hpair, rfl⟩ := eio_pure_ok pair
    cases hpair
    obtain ⟨rfl, rfl⟩ := eio_pure_ok done
    exact ⟨seen, a, b, _, none, allocated, NixInvocation.realized (by dsimp only at built; exact built), read, rfl⟩
  | some data =>
    obtain ⟨⟨⟩, _, called, rest⟩ := eio_bind_ok rest
    obtain ⟨_, _, pair, done⟩ := eio_bind_ok rest
    obtain ⟨hpair, rfl⟩ := eio_pure_ok pair
    cases hpair
    obtain ⟨rfl, rfl⟩ := eio_pure_ok done
    exact ⟨seen, a, b, c, some data, allocated, NixInvocation.realized (by dsimp only at built; exact built), read, called⟩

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
  obtain ⟨rfl, rfl⟩ := eio_pure_ok checked
  unfold NamedAuthority.openNix NamedAuthority.openWorker openDirectWorker at created
  obtain ⟨_, _, _, rest⟩ := eio_bind_ok created
  obtain ⟨_, _, _, done⟩ := eio_bind_ok rest
  obtain ⟨rfl, rfl⟩ := eio_pure_ok done
  simp only [Worker.withLaunchCheck, choice]
  rfl

end Hydra.Protocol.NamedAuthority
