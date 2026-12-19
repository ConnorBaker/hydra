module

public import HydraElasticityKubernetes.Directory.ExecutorDirectory
public import HydraElasticityKubernetesLaws.WarmPool.Readiness
import all HydraElasticityKubernetes.Directory.ExecutorDirectory
import all HydraElasticityKubernetes.WarmPool
import HydraFoundationProof.WP

namespace Hydra.Controller.ExecutorDirectory.Kubernetes

open Hydra.Agent (WorkerInstance)
open WarmPool.Kubernetes
open Hydra.WP Std.WP

set_option experimental.vcgen true

variable {Route : Type}

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eioBindOk {α β : Type} {x : IO α} {f : α → IO β} {b : β} {s t : Token}
    (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  vcgen
  rename_i a u hx _ _ hf hb ht
  subst hb ht
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {α : Type} {a b : α} {s t : Token}
    (h : (pure a : IO α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  vcgen
  · assumption
  · assumption

/-- The directory either confirmed the original comparison by a second
read or acknowledged a conditional replacement of the serving UID. -/
@[expose] public def Confirmed (directory : Provider Route) (id : Identity) (role : Role)
    (revision : Nat) (entry : Entry Route) (worker : WorkerInstance) (s t : Token) : Prop :=
  (entry.worker = worker ∧ ∃ current, directory.read s = .ok current t ∧
    current.identity = id ∧ current.revision role = revision) ∨
  (entry.worker ≠ worker ∧
    directory.update id role revision (.register worker entry.route) s = .ok true t)

private theorem confirmed {directory : Provider Route} {id : Identity} {role : Role}
    {revision : Nat} {entry : Entry Route} {worker : WorkerInstance} {s t : Token}
    (ok : confirm directory id role revision entry worker s = .ok true t) :
    Confirmed directory id role revision entry worker s t := by
  unfold confirm at ok
  split at ok
  · rename_i eq
    obtain ⟨current, _, read, rest⟩ := eioBindOk ok
    obtain ⟨truth, tokens⟩ := eioPureEq rest
    cases tokens
    exact .inl ⟨eq, current, read, of_decide_eq_true truth⟩
  · exact .inr ⟨by assumption, ok⟩

/-- Each returned candidate combines a prior enabled route, two
Kubernetes reads identifying a running ready Pod, and a directory
confirmation at the original role revision. -/
public theorem refresh_ready {config : Config} {id : Identity} {target : Target}
    {directory : Provider Route} {worker : WorkerInstance} {route : Route} {s t : Token}
    (ok : refresh config id target directory s = .ok (.ready worker route) t) :
    let role := Role.realization target.claimant
    ∃ initial entry p view x y z deployment revision list,
      directory.read s = .ok initial x ∧ initial.identity = id ∧
      initial.lookup role = some entry ∧ entry.draining = false ∧ entry.route = route ∧
      provider config id.history id.scope target x = .ok p y ∧
      Reads config target deployment list revision y z ∧
      decode config id.history id.scope target deployment revision (some list) = .ok view ∧
      view.serving = some worker ∧ Eligible config target list worker ∧
      Confirmed directory id role (initial.revision role) entry worker z t := by
  unfold refresh at ok
  dsimp only at ok ⊢
  obtain ⟨initial, x, read, ok⟩ := eioBindOk ok
  split at ok
  · rename_i same
    cases lookup : initial.lookup (.realization target.claimant) with
    | none => rw [lookup] at ok; cases (eioPureEq ok).1
    | some entry =>
      rw [lookup] at ok
      simp only at ok
      split at ok
      · cases (eioPureEq ok).1
      · rename_i enabled
        obtain ⟨p, y, created, ok⟩ := eioBindOk ok
        obtain ⟨view, z, seen, ok⟩ := eioBindOk ok
        cases serving : view.serving with
        | none => rw [serving] at ok; cases (eioPureEq ok).1
        | some i =>
          rw [serving] at ok
          simp only at ok
          obtain ⟨accepted, _, result, ok⟩ := eioBindOk ok
          cases accepted
          · cases (eioPureEq ok).1
          · obtain ⟨eqRes, rfl⟩ := eioPureEq ok
            cases eqRes
            obtain ⟨_, deployment, revision, list, reads, decoded, eligible⟩ := observed created seen serving
            exact ⟨_, _, _, _, _, _, _, _, _, _, read, same.1, lookup, Bool.eq_false_iff.mpr enabled,
              rfl, created, reads, decoded, serving, eligible, confirmed result⟩
  · apply Triple.of_ok ok; vcgen

end Hydra.Controller.ExecutorDirectory.Kubernetes
