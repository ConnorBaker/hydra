module

public import HydraDirectoryApi.ExecutorDirectory
public import HydraElasticity.WarmPool.Kubernetes.Readiness
import HydraWorker.ReservationScope.Core
import all Init.System.IO
import all Init.System.ST

/-! Refresh the serving instance for an enrolled realization route.
Use one authorized observer per claimant with fenced handoff. Only the
directory changes. Leave scale and launch gates to their owners. -/

namespace Hydra.Controller.ExecutorDirectory.Kubernetes

open Hydra.Agent (WorkerInstance)
open WarmPool.Kubernetes

/-- Only a ready observation supplies a dispatch candidate. The launch
authority still checks the claimant, activation and serving instance. -/
public inductive Result (Route : Type) where
  | disabled
  | unavailable
  | conflict
  | ready (worker : WorkerInstance) (route : Route)

variable {Route : Type}

private def confirm (directory : Provider Route) (id : Identity) (role : Role)
    (revision : Nat) (entry : Entry Route) (worker : WorkerInstance) : IO Bool := do
  if entry.worker = worker then
    let current ← directory.read
    return decide (current.identity = id ∧ current.revision role = revision)
  directory.update id role revision (.register worker entry.route)

/-- Read the enrollment before querying Kubernetes. Recheck even an
unchanged UID after the query. On conflict or error repeat the entire
observation. A missing serving instance withholds this candidate without
changing enrollment. Never require a candidate to wake a cold worker. -/
public def refresh (config : Config) (id : Identity) (target : Target)
    (directory : Provider Route) : IO (Result Route) := do
  let role := Role.realization target.claimant
  let initial ← directory.read
  unless initial.identity = id ∧ Hydra.Agent.ReservationScope.valid id.history ∧
      Hydra.Agent.ReservationScope.valid id.scope do
    throw (IO.userError "wrong executor directory identity")
  let some entry := initial.lookup role | return .disabled
  if entry.draining then return .disabled
  let p ← provider config id.history id.scope target
  let view ← p.observe target.claimant
  let some worker := view.serving | return .unavailable
  unless ← confirm directory id role (initial.revision role) entry worker do return .conflict
  return .ready worker entry.route

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The directory either confirmed the original comparison by a second
read or acknowledged a conditional replacement of the serving UID. -/
public def Confirmed (directory : Provider Route) (id : Identity) (role : Role)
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
    obtain ⟨current, _, read, rest⟩ := EST.bind_ok.mp ok
    injection rest with truth tokens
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
  obtain ⟨initial, x, read, ok⟩ := EST.bind_ok.mp ok
  split at ok
  · rename_i same
    cases lookup : initial.lookup (.realization target.claimant) with
    | none => rw [lookup] at ok; cases ok
    | some entry =>
      rw [lookup] at ok
      simp only at ok
      split at ok
      · cases ok
      · rename_i enabled
        obtain ⟨p, y, created, ok⟩ := EST.bind_ok.mp ok
        obtain ⟨view, z, seen, ok⟩ := EST.bind_ok.mp ok
        cases serving : view.serving with
        | none => rw [serving] at ok; cases ok
        | some i =>
          rw [serving] at ok
          simp only at ok
          obtain ⟨accepted, _, result, ok⟩ := EST.bind_ok.mp ok
          cases accepted
          · cases ok
          · cases ok
            obtain ⟨_, deployment, revision, list, reads, decoded, eligible⟩ := observed created seen serving
            exact ⟨_, _, _, _, _, _, _, _, _, _, read, same.1, lookup, Bool.eq_false_iff.mpr enabled,
              rfl, created, reads, decoded, serving, eligible, confirmed result⟩
  · contradiction

end Hydra.Controller.ExecutorDirectory.Kubernetes
