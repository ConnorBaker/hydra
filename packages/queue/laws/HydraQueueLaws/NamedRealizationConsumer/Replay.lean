module

public import HydraQueue.NamedRealizationConsumer
public import HydraWorker.LaunchDescriptor.Core
public import HydraExecutionLaws.RequestResolution
import all HydraExecutionLaws.RequestResolution
import all HydraQueue.NamedRealizationConsumer
import all HydraWorker.WorkerDispatch
import all Init.System.IO
import all Init.System.ST

/-! The named worker's output comparison on a recovered result and the
separate question of whether an execution met a requested start bound. -/

namespace Hydra.Controller.NamedRealizationConsumer.Replay

open Hydra.Agent Hydra.RequestResolution Hydra.Controller.WorkerDispatch

/-- The exact pure comparison passed to the worker dispatch client. -/
public def matchesOutput (work : LaunchDescriptor.Expected) (e : Control.Evidence) : Bool :=
  agrees work e

/-- A scripted active result. Only the matching completion command can
receive an abstention. A start would receive an unexpected reply. -/
public def scripted : Client where
  send _ cmd := pure <| .ok <| match cmd with
    | .bind => .binding .bound
    | .observe => .observation (some ⟨.active, some (.ok ⟨"drv", "out", "output"⟩)⟩)
    | .complete ⟨"drv", "out", "output"⟩ => .completion .abstained
    | _ => .observation none

/-- The active reply permits proposing the recovered output without a
fresh start. The scripted worker abstains from committing it. -/
public theorem active_proposes (grant : Grant) (s : ST.Internal.Void IO.RealWorld) :
    let work : LaunchDescriptor.Expected :=
      ⟨"profile", "drv", "out", some "output", some "/nix/store", some "daemon", some "daemon"⟩
    let reply : Control.Snapshot := ⟨.active, some (.ok ⟨"drv", "out", "output"⟩)⟩
    scripted.advance grant (pure <| matchesOutput work ·) s =
      .ok (.ok (.observed (some reply) none (some .abstained))) s := by
  rfl

/-- Even with fresh input and a matching output, no classifier of just
the expected work and output can recover a separate start cutoff. -/
public theorem start_not_determined (work : LaunchDescriptor.Expected) (e : Control.Evidence)
    (matchOutput : matchesOutput work e = true) :
    let request : Request Unit LaunchDescriptor.Expected Nat := ⟨⟨0, 1⟩, (), work, some 2, some 2⟩
    let attempt : Attempt UInt64 Unit Nat := ⟨request.key, 7, 1, (), 2, some 2⟩
    let policy : Policy Unit LaunchDescriptor.Expected UInt64 Unit Nat Control.Evidence Unit :=
      ⟨fun r _ evidence => matchesOutput r.intent evidence = true, fun _ _ _ => False⟩
    request.admits policy attempt (.success e) ∧
    ∀ earlier ∈ [some 1, none], ∀ classify : LaunchDescriptor.Expected → Control.Evidence → Prop,
      ¬ ((classify work e ↔ request.admits policy attempt (.success e)) ∧
        (classify work e ↔ request.admits policy {attempt with startedAt := earlier} (.success e))) := by
  intro request attempt policy
  refine ⟨?_, ?_⟩
  · simp [request, policy, attempt, Request.admits, Request.fresh, matchOutput]
  intro earlier old classify
  simp at old
  rcases old with rfl | rfl <;> simp [request, policy, attempt, Request.admits, Request.fresh, matchOutput]

end Hydra.Controller.NamedRealizationConsumer.Replay
