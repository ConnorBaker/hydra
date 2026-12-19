module

public import HydraDirectoryScheduler.ExecutorDirectory.Kubernetes.Command
public import HydraQueue.Directory.ExecutorDirectory
public import HydraElasticityKubernetes.Directory.ExecutorDirectory
public import HydraElasticityKubernetesLaws.Directory.ExecutorDirectory
public import HydraElasticityKubernetesLaws.WarmPool.Readiness
public import HydraDirectoryScheduler.ExecutorDirectory.Admission
public import HydraDirectoryScheduler.ExecutorDirectory.Command
public import HydraElasticityScheduler.WarmPool.Config
public import HydraDirectoryPostgresLaws.ExecutorDirectory.Registration
public import HydraDirectorySession.Protocol.ExecutorRegistration
import HydraFoundationProof.WP
import all HydraDirectoryScheduler.ExecutorDirectory.Kubernetes.Command
import all HydraElasticityKubernetes.Directory.ExecutorDirectory
import all HydraDirectoryPostgres.ExecutorDirectory
import all HydraQueue.Directory.ExecutorDirectory
import all HydraElasticityScheduler.WarmPool.Config
import all HydraDirectoryPostgresLaws.ExecutorDirectory.Registration
import all HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraDirectoryLaws.Protocol.ExecutorRegistration
public import HydraQueueLaws.Directory.ExecutorDirectory

/-! Follow one directory refresh from queue and pool selection through
the checked comparison and the scheduler's output call. -/

namespace Hydra.Controller.ExecutorDirectory.Kubernetes.Command

open Lean (Json fromJson? toJson)
open Hydra.Agent (WorkerInstance)
open WarmPool.Kubernetes
open Hydra.Protocol.ExecutorRegistration (submit)
open Hydra.Controller.ExecutorDirectory.Command (listed)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {s t : Token}

section
set_option experimental.vcgen true

private theorem eioBindOk {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  vcgen
  subst_vars
  rename_i a u hx _ _ hf
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {ε α : Type} {a b : α} {s t : Token}
    (ok : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hu ha ht => ⟨ha, hu.symm.trans ht⟩)

private theorem eioThrowAbsurd {ε α : Type} {e : ε} {a : α} {s t : Token} {P : Prop}
    (ok : (throw e : EIO ε α) s = .ok a t) : P := by
  apply Triple.of_ok ok
  vcgen

private theorem lifted {α} {e : Except String α} {a : α}
    (result : IO.ofExcept e s = .ok a t) : e = .ok a ∧ s = t := by
  apply Triple.of_ok result
  vcgen
  all_goals grind

end

section
set_option experimental.vcgen true

private theorem selected {pool ledger : System.FilePath} {history scope : String}
    {claimant : UInt64} {cluster : Config} {target : Target}
    (read : WarmPool.readTarget pool ledger history scope claimant s = .ok (cluster, target) t) :
    target.claimant = claimant := by
  apply Triple.of_ok read
  unfold WarmPool.readTarget
  vcgen
  subst_vars
  rename_i h eq
  cases eq
  have ok := Array.find?_some h
  exact eq_of_beq ok

end

/-- Inputs retained from this particular invocation. -/
public structure Invocation where
  /-- History and activation read from the queue. -/
  id : Identity
  /-- Pinned Kubernetes connection. -/
  cluster : Config
  /-- Deployment selected for the requested claimant. -/
  target : Target
  /-- Worker addresses parsed from this queue file. -/
  fixed : Std.HashMap Role Address
  /-- Address in the realization roster. -/
  expected : Address
  /-- Provider opened for these pins. -/
  directory : Provider Address

/-- Queue, identity, roster and pool selection at the command boundary. -/
@[expose] public def Invocation.Selected (i : Invocation) (queue pool : System.FilePath)
    (owner : String) (s t : Token) : Prop :=
  ∃ text json psql config a b c,
    ExecutorDirectory.Command.claimant owner = .ok i.target.claimant ∧
    IO.FS.readFile queue s = .ok text a ∧ Json.parse text = .ok json ∧
    Admission.psql json = .ok (some psql) ∧ Admission.roster json = .ok i.fixed ∧
    i.fixed[Role.realization i.target.claimant]? = some i.expected ∧
    fromJson? json = .ok config ∧ DurableQueue.Pins.read config a = .ok i.id b ∧
    WarmPool.readTarget pool config.ledger i.id.history i.id.scope i.target.claimant b =
      .ok (i.cluster, i.target) c ∧
    Postgres.openProvider psql i.id c = .ok i.directory t

/-- The conditional registration uses a provider that checks the route
on the actual directory read, including any repeat comparison read. -/
public def Invocation.observe (i : Invocation) :=
  refresh i.cluster i.id i.target
    (checked i.directory (.realization i.target.claimant) i.expected)

/-- Output call made by the scheduler. A comparison conflict fails the command. -/
@[expose] public def Printed (result : Result Address) (s t : Token) : Prop :=
  match result with
  | .disabled => IO.println (Json.mkObj [("status", "disabled")]).compress s = .ok () t
  | .unavailable => IO.println (Json.mkObj [("status", "unavailable")]).compress s = .ok () t
  | .conflict => False
  | .ready worker route => IO.println (Json.mkObj [("status", "ready"), ("instance", toJson worker.text),
      ("host", toJson route.host), ("port", toJson route.port)]).compress s = .ok () t

/-- Success supplies a typed refresh result. Exit status alone also
allows an unavailable or disabled worker. -/
public theorem run_observed {queue pool : System.FilePath} {owner : String}
    (done : runFile queue pool owner s = .ok 0 t) :
    ∃ i : Invocation, ∃ result a b, i.Selected queue pool owner s a ∧
      i.observe a = .ok result b ∧ Printed result b t := by
  unfold runFile at done
  obtain ⟨claimant, _, parse, rest⟩ := eioBindOk done
  obtain ⟨ownerOk, rfl⟩ := lifted parse
  obtain ⟨text, a, read, rest⟩ := eioBindOk rest
  obtain ⟨json, _, parsed, rest⟩ := eioBindOk rest
  obtain ⟨jsonOk, rfl⟩ := lifted parsed
  obtain ⟨psql, _, pg, rest⟩ := eioBindOk rest
  obtain ⟨pgOk, rfl⟩ := lifted pg
  cases psql
  · exact eioThrowAbsurd rest
  dsimp only at rest
  obtain ⟨fixed, _, roster, rest⟩ := eioBindOk rest
  obtain ⟨fixedOk, rfl⟩ := lifted roster
  cases listed : fixed[Role.realization claimant]? with
  | none => rw [listed] at rest; exact eioThrowAbsurd rest
  | some expected =>
    rw [listed] at rest
    dsimp only at rest
    obtain ⟨config, _, queueCfg, rest⟩ := eioBindOk rest
    obtain ⟨queueOk, rfl⟩ := lifted queueCfg
    obtain ⟨id, b, pins, rest⟩ := eioBindOk rest
    obtain ⟨⟨cluster, target⟩, c, picked, rest⟩ := eioBindOk rest
    have same := selected picked
    subst claimant
    dsimp only at rest
    obtain ⟨directory, x, opened, rest⟩ := eioBindOk rest
    obtain ⟨result, y, observed, rest⟩ := eioBindOk rest
    refine ⟨⟨id, cluster, target, fixed, expected, directory⟩, result, x, y,
      ⟨text, json, _, config, a, b, c, ownerOk, read, jsonOk, pgOk, fixedOk,
        listed, queueOk, pins, picked, opened⟩, observed, ?_⟩
    cases result
    · obtain ⟨_, _, printed, tail⟩ := eioBindOk rest
      obtain ⟨rfl, rfl⟩ := eioPureEq printed
      obtain ⟨⟨⟩, _, log, ret⟩ := eioBindOk tail
      obtain ⟨_, rfl⟩ := eioPureEq ret
      exact log
    · obtain ⟨_, _, printed, tail⟩ := eioBindOk rest
      obtain ⟨rfl, rfl⟩ := eioPureEq printed
      obtain ⟨⟨⟩, _, log, ret⟩ := eioBindOk tail
      obtain ⟨_, rfl⟩ := eioPureEq ret
      exact log
    · obtain ⟨_, _, printed, _⟩ := eioBindOk rest
      exact eioThrowAbsurd printed
    · obtain ⟨_, _, printed, tail⟩ := eioBindOk rest
      obtain ⟨rfl, rfl⟩ := eioPureEq printed
      obtain ⟨⟨⟩, _, log, ret⟩ := eioBindOk tail
      obtain ⟨_, rfl⟩ := eioPureEq ret
      exact log

section
set_option experimental.vcgen true

private theorem original {directory : Provider Address} {expected : Address}
    {role : Role} {snapshot : Snapshot Address}
    (read : (checked directory role expected).read s = .ok snapshot t) :
    directory.read s = .ok snapshot t ∧
      ∀ entry, snapshot.lookup role = some entry → entry.route = expected := by
  apply Triple.of_ok read
  simp only [checked]
  vcgen
  all_goals grind

end

/-- A ready result binds the configured route to the eligible Pod and the
actual provider's revision comparison. Each branch is suitable for the
directory readback law. No continued availability is implied. -/
public theorem Invocation.ready {i : Invocation} {worker : WorkerInstance} {route : Address}
    {queue pool : System.FilePath} {owner : String} {start : Token}
    (setup : i.Selected queue pool owner start s)
    (ok : i.observe s = .ok (.ready worker route) t) :
    let role := Role.realization i.target.claimant
    route = i.expected ∧
    ∃ initial entry p view x y z deployment revision list,
      i.directory.read s = .ok initial x ∧ initial.identity = i.id ∧
      initial.lookup role = some entry ∧ entry.draining = false ∧ entry.route = route ∧
      provider i.cluster i.id.history i.id.scope i.target x = .ok p y ∧
      Reads i.cluster i.target deployment list revision y z ∧
      decode i.cluster i.id.history i.id.scope i.target deployment revision (some list) = .ok view ∧
      view.serving = some worker ∧ Eligible i.cluster i.target list worker ∧
      Confirmed i.directory i.id role (initial.revision role) entry worker z t ∧
      (entry.worker ≠ worker →
        submit (listed i.fixed) i.directory
          ⟨i.id, role, initial.revision role, .register worker route⟩ z = .ok true t) := by
  obtain ⟨initial, entry, p, view, x, y, z, deployment, revision, list, first, pinned, lookup,
    enabled, address, opened, reads, decoded, serving, eligible, confirmed⟩ := refresh_ready ok
  obtain ⟨read, same⟩ := original first
  have expected := address.symm.trans (same entry lookup)
  refine ⟨expected, initial, entry, p, view, x, y, z,
    deployment, revision, list, read, pinned, lookup, enabled, address, opened, reads, decoded,
    serving, eligible, ?_, ?_⟩
  · rcases confirmed with ⟨unchanged, current, again, scope, rev⟩ | replaced
    · exact .inl ⟨unchanged, current, (original again).1, scope, rev⟩
    · exact .inr replaced
  · intro changed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, fixed, _⟩ := setup
    obtain ⟨_, ack⟩ := confirmed.resolve_left (fun r => changed r.1)
    rw [address] at ack
    rw [← expected] at fixed
    simp only [submit, listed, fixed, decide_true, ite_true]
    exact ack

end Hydra.Controller.ExecutorDirectory.Kubernetes.Command
