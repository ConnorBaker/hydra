module
public import HydraNixExecutionLaws.NixExecutionBoundary.Service
public import HydraNixExecution.NixExecutionBoundary.Admitted
import all HydraNixExecutionLaws.NixExecutionBoundary.Service
import all HydraNixExecutionRecovery.Boundary
import all HydraNixExecution.NixExecutionBoundary.Core
import all HydraNixExecution.NixExecutionBoundary.Admitted
import HydraFoundationProof.WP

namespace Hydra.Agent.NixExecutionBoundary

open Lean Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary Hydra.WP Std.WP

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

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_throw_absurd {α : Type} {e : IO.Error} {a : α} {s t : Token}
    (h : (throw e : IO α) s = .ok a t) : False := by
  have hwp := (Spec.throw_EIO (ε := IO.Error) (α := α) e
    (fun _ _ => False) (fun _ _ => True)).le_wp s trivial
  rw [EIO.wp_apply_eq] at hwp
  dsimp only [throw, MonadExcept.throw, throwThe] at h
  rw [h] at hwp
  exact hwp

private theorem eio_bind_throw_absurd {α β : Type} {e : IO.Error} {k : α → IO β} {b : β} {s t : Token}
    (h : ((throw e : IO α) >>= k) s = .ok b t) : False := by
  obtain ⟨_, _, herr, _⟩ := eio_bind_ok h
  exact eio_throw_absurd herr

/-- Connect the detached request to its protected payload, worker instance
and exact occurrence. -/
public def AdmittedInput (request payload : String) (worker : WorkerInstance)
    (occurrence : Recovery.ExecutionIdentity) (route : LaunchLedger) : Prop :=
  ∃ (json : Json) (input : AdmittedHandoff LaunchLedger),
    Json.parse request = .ok json ∧ fromJson? json = .ok input ∧
    WorkerInstance.parse input.workerInstance = .ok worker ∧
    payload = (toJson input.execution).compress ∧ occurrence = input.execution.handoff.identity ∧
    input.execution.handoff.configuration.launches = route

/-- A positive managed read belongs to the requested instance, route and
execution. It carries no observation of local quiescence. -/
public def AdmittedRead (remote : RemoteReader) (endpoint : AdmissionEndpoint)
    (worker : WorkerInstance) (occurrence : Recovery.ExecutionIdentity) : Prop :=
  ∀ {history scope host : String} {claimant : UInt64} {port timeoutMs : Nat}
    {grant : Handle UInt64 UInt64 String} {claim : Recovery.ManagedPermission} {s t : Token},
    remote history scope claimant host port timeoutMs grant s = .ok (some claim) t →
      (∃ observed, (endpoint host port.toUInt16 timeoutMs).readLaunchableAt ⟨history, scope, claimant⟩
          worker grant occurrence s = .ok (some observed) t) ∧
        claim.identity = occurrence ∧ claim.quiescence = none

private theorem admitted_readback (worker : WorkerInstance) (occurrence : Recovery.ExecutionIdentity)
    (endpoint : AdmissionEndpoint) : AdmittedRead (admittedRead worker occurrence endpoint)
      endpoint worker occurrence := by
  intro history scope host claimant port timeoutMs grant claim s t read
  unfold admittedRead at read
  obtain ⟨observed, _, called, returned⟩ := eio_bind_ok read
  cases observed with
  | none => cases (eio_pure_ok returned).1
  | some value =>
    obtain ⟨hval, rfl⟩ := eio_pure_ok returned
    cases hval
    exact ⟨⟨value, called⟩, value.property, rfl⟩

/-- For the remote route of the decoded execution payload, the entry trace
includes the actual managed admission call and ties it to the local decision. -/
public theorem AdmittedRead.port
    {remote : RemoteReader} {endpoint : AdmissionEndpoint} {worker : WorkerInstance}
    {occurrence : Recovery.ExecutionIdentity} {payload report : String} {config : Configuration}
    {dir : Boundary} {binding : Binding} {rooted : Bool} {b t : Token}
    {history scope host : String} {claimant : UInt64} {port timeoutMs : Nat}
    (readback : AdmittedRead remote endpoint worker occurrence)
    (joined : ClaimedJoin payload config dir binding report rooted b t remote)
    (route : config.launches = .remoteNamed history scope claimant host port timeoutMs) :
    occurrence = dir.identity binding ∧ rooted = true ∧
      ∃ u v observed,
        (endpoint host port.toUInt16 timeoutMs).readLaunchableAt ⟨history, scope, claimant⟩
          worker ⟨binding.key, binding.dispatch⟩ occurrence u = .ok (some observed) v := by
  obtain ⟨_, _, _, _, _, v, _, _, read, matched, _, _, _⟩ := joined.entry
  rw [route] at read
  obtain ⟨_, _, isRooted, u, got⟩ := read.remote
  obtain ⟨⟨observed, called⟩, same, _⟩ := readback got
  exact ⟨same.symm.trans matched, isRooted, u, v, observed, called⟩

/-- A detached managed invocation returning a completed report followed the
ordinary exclusive entry and completed join for the instance-bound reader. -/
public theorem completed_admitted_entry {request report : String} {s t : Token}
    {endpoint : AdmissionEndpoint} (done : executeAdmitted request endpoint s = .ok (.completed report) t) :
    ∃ (payload : String) (worker : WorkerInstance) (occurrence : Recovery.ExecutionIdentity)
      (remote : RemoteReader) (config : Configuration) (dir : Boundary)
      (binding : Binding) (rooted : Bool) (b : Token)
      (history scope host : String) (claimant : UInt64) (port timeoutMs : Nat),
      AdmittedInput request payload worker occurrence (.remoteNamed history scope claimant host port timeoutMs) ∧
      AdmittedRead remote endpoint worker occurrence ∧
      ClaimedJoin payload config dir binding report rooted b t remote := by
  unfold executeAdmitted at done
  obtain ⟨json, _, parsed, done⟩ := eio_bind_ok done
  obtain ⟨input, _, decodedInput, done⟩ := eio_bind_ok done
  split at done
  case isFalse => exact False.elim (eio_bind_throw_absurd done)
  obtain ⟨worker, _, parsedWorker, done⟩ := eio_bind_ok done
  cases mode : input.execution.handoff.configuration.launches <;> simp only [mode] at done
  case remoteNamed history scope claimant host port timeoutMs =>
    obtain ⟨config, _, binding, _, _, link, _, _, _, _, b, dir, _, _, trace, _⟩ :=
      completed_admission_with_reader done
    exact ⟨_, worker, _, _, config, dir, binding, link.isSome, b, history, scope, host, claimant, port, timeoutMs,
      ⟨json, input, (IO.ofExcept_ok parsed).1, (IO.ofExcept_ok decodedInput).1, (IO.ofExcept_ok parsedWorker).1, rfl, rfl, mode⟩,
      admitted_readback _ _ _, trace⟩
  all_goals exact False.elim (eio_throw_absurd done)

namespace Admitted

/-- The original route and instance in the slim endpoint's envelope. -/
public def Input (request payload : String) (worker : WorkerInstance)
    (occurrence : Recovery.ExecutionIdentity) (route : Ledger) (binding : Binding) : Prop :=
  ∃ (json : Json) (input : AdmittedHandoff Ledger),
    Json.parse request = .ok json ∧ fromJson? json = .ok input ∧ (toJson input == json) = true ∧
    WorkerInstance.parse input.workerInstance = .ok worker ∧
    payload = (toJson input.execution).compress ∧ occurrence = input.execution.handoff.identity ∧
    input.execution.handoff.configuration.launches = route ∧
    binding = ⟨input.execution.handoff.handle.key, input.execution.handoff.handle.dispatch⟩

/-- The route and full dispatch from the handoff decoded by the shared executor. -/
public def PayloadInput (payload : String) (route : Ledger) (binding : Binding) : Prop :=
  ∃ (json : Json) (handoff : Handoff Ledger),
    Json.parse payload = .ok json ∧ handed json handoff ∧ handoff.configuration.launches = route ∧
    binding = ⟨handoff.handle.key, handoff.handle.dispatch⟩

/-- A completed detached executor carries one effect chain from the
instance-qualified read through publication and root reservation to the
configured manager call. Specialize to `.scoped` for the Pod provider.
The public envelope and the redecoded payload remain separate witnesses. -/
public theorem ordered_entry {manager : ProcessManager} {request report : String} {s t : Token} {endpoint : AdmissionEndpoint}
    (done : execute request endpoint manager s = .ok (.completed report) t) :
    ∃ (payload : String) (worker : WorkerInstance) (occurrence : Recovery.ExecutionIdentity)
      (originalRoute : Ledger) (originalBinding : Binding) (dir : Boundary)
      (binding : Binding) (path : System.FilePath)
      (a b c : Token) (history scope host : String) (claimant : UInt64) (port timeoutMs : Nat)
      (observed : { observed : Recovery.ExecutionIdentity // observed = occurrence })
      (config : Configuration) (installable : String) (buildMode : BuildMode)
      (root : System.FilePath) (result : CommandExit) (u v : Token),
      Input request payload worker occurrence originalRoute originalBinding ∧ occurrence = dir.identity binding ∧
      PayloadInput payload (.remoteNamed history scope claimant host port timeoutMs) binding ∧
      (endpoint host port.toUInt16 timeoutMs).readLaunchableAt ⟨history, scope, claimant⟩
        worker ⟨binding.key, binding.dispatch⟩ occurrence a = .ok (some observed) b ∧
      DecisionTarget dir binding b path c ∧ Linked dir binding path c ∧
      JoinedWrite dir binding report true t ∧
      config.launches = .remoteNamed history scope claimant host port timeoutMs ∧
      BuildEntry config buildMode (some root) u dir binding path c ∧
      ManagerReply config (buildUnitName occurrence) installable buildMode (some root) result u v manager ∧
      result.exitCode = 0 ∧ result.report = report := by
  unfold execute at done
  obtain ⟨json, _, parsed, done⟩ := eio_bind_ok done
  obtain ⟨input, _, decodedInput, done⟩ := eio_bind_ok done
  split at done
  case isFalse => exact False.elim (eio_bind_throw_absurd done)
  rename_i canonical
  obtain ⟨worker, _, parsedWorker, done⟩ := eio_bind_ok done
  obtain ⟨cw⟩ := completed_admission_using done
  rcases cw with ⟨config, scope, binding, installable, buildMode, link, result, u, v, _, _, dir,
    _, sameScope, trace, reply, zero, reportEq⟩
  obtain ⟨jsonPayload, handoff, origin, claim, path, _, e, b, c, w, derivation,
    parsedPayload, handedPayload, configEq, _, _, bindingEq, _,
    read, matched, decision, entry, joined⟩ := trace
  cases mode : config.launches with
  | remoteNamed history scope claimant host port timeoutMs =>
    simp only [mode, operations, observeNamed] at read
    split at read
    case isFalse =>
      obtain ⟨_, _, impossible, _⟩ := eio_bind_ok read
      exact False.elim (eio_throw_absurd impossible)
    rename_i pinned
    obtain ⟨_, _, queried, done⟩ := eio_bind_ok read
    obtain ⟨heq, hw⟩ := eio_pure_ok done
    cases heq
    rw [hw] at queried
    obtain ⟨⟨observed, called⟩, same, _⟩ := admitted_readback _ _ _ queried
    have rooted : link.isSome = true := (Bool.and_eq_true_iff.mp pinned).2
    rw [rooted] at joined
    obtain _ | root := link
    · cases rooted
    rw [← sameScope] at reply
    have sameOccurrence := same.symm.trans matched
    refine ⟨_, worker, _, _, _, dir, binding, path, e, b, c, history, scope, host, claimant,
      port, timeoutMs, observed, config, installable, buildMode, root, result, u, v,
      ⟨json, input, (IO.ofExcept_ok parsed).1, (IO.ofExcept_ok decodedInput).1, canonical,
        (IO.ofExcept_ok parsedWorker).1, rfl, rfl, rfl, rfl⟩,
      same.symm.trans matched,
      ⟨jsonPayload, handoff, parsedPayload, handedPayload,
        (congrArg ExecutionConfig.launches configEq).trans mode, bindingEq⟩,
      called, decision, entry.linked,
      ⟨path, b, c, w, handoff.work, derivation, decision, joined⟩, mode, entry, ?_⟩
    rw [sameOccurrence]
    exact ⟨reply, zero, reportEq⟩

/-- The slim invocation reads admission for its decoded route and original
actor. The matched occurrence enters the shared local decision and writes
a protected join. -/
public theorem completed_entry {request report : String} {s t : Token} {endpoint : AdmissionEndpoint}
    (done : execute request endpoint .systemd s = .ok (.completed report) t) :
    ∃ (payload : String) (worker : WorkerInstance) (occurrence : Recovery.ExecutionIdentity)
      (originalRoute : Ledger) (originalBinding : Binding) (dir : Boundary)
      (binding : Binding) (path : System.FilePath)
      (a b c : Token) (history scope host : String) (claimant : UInt64) (port timeoutMs : Nat)
      (observed : { observed : Recovery.ExecutionIdentity // observed = occurrence }),
      Input request payload worker occurrence originalRoute originalBinding ∧ occurrence = dir.identity binding ∧
      PayloadInput payload (.remoteNamed history scope claimant host port timeoutMs) binding ∧
      (endpoint host port.toUInt16 timeoutMs).readLaunchableAt ⟨history, scope, claimant⟩
        worker ⟨binding.key, binding.dispatch⟩ occurrence a = .ok (some observed) b ∧
      DecisionTarget dir binding b path c ∧ Linked dir binding path c ∧
      JoinedWrite dir binding report true t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    input, same, payload, read, target, linked, joined, _⟩ := ordered_entry done
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, input, same, payload, read, target,
    linked, joined⟩

end Admitted

end Hydra.Agent.NixExecutionBoundary
