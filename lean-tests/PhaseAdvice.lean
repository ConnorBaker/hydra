import Hydra.Scheduler.PhaseAdvice

open Hydra.Scheduler

private def evaluate : Snapshot.Alternative := ⟨"eval-a", "worker-a", #[1, 0]⟩
private def buildOnA : Snapshot.Alternative := ⟨"build-a", "worker-a", #[1, 0]⟩
private def buildOnB : Snapshot.Alternative := ⟨"build-b", "worker-b", #[0, 1]⟩

private def hard : Snapshot :=
  ⟨"sample", #[⟨"worker-a slots", 2, 0⟩, ⟨"worker-b slots", 2, 1⟩],
    #[⟨"evaluate", .evaluation, #[evaluate]⟩,
      ⟨"build", .realization, #[buildOnA, buildOnB]⟩]⟩

private def incumbent : Snapshot.Plan :=
  ⟨hard.id, #[⟨"evaluate", .evaluation, evaluate⟩, ⟨"build", .realization, buildOnA⟩]⟩

private def recommended : Snapshot.Plan :=
  ⟨hard.id, #[⟨"evaluate", .evaluation, evaluate⟩, ⟨"build", .realization, buildOnB⟩]⟩

/-- The active work on B uses seven cores in the first interval, then one.
The two offered executions use one core in their first three intervals and
seven in their last. On B the phases fit together. On A the two late bursts
would coincide. The hard snapshot charges only the execution slots. -/
private def forecast : PhaseAdvice.Forecast where
  snapshotId := hard.id
  dimensions :=
    #[⟨"a cpu/0", 8, 0⟩, ⟨"a cpu/1", 8, 0⟩, ⟨"a cpu/2", 8, 0⟩, ⟨"a cpu/3", 8, 0⟩,
      ⟨"b cpu/0", 8, 7⟩, ⟨"b cpu/1", 8, 1⟩, ⟨"b cpu/2", 8, 1⟩, ⟨"b cpu/3", 8, 1⟩]
  charge := fun _ offer => some <| if offer.machine == "worker-a" then
    #[1, 1, 1, 7, 0, 0, 0, 0] else #[0, 0, 0, 0, 1, 1, 1, 7]

#guard hard.plan = .ok incumbent
#guard PhaseAdvice.plan hard forecast = .ok recommended
#guard hard.validate recommended = .ok ()

-- Using whole-run means hides the coincident late bursts.
private def averages : PhaseAdvice.Forecast :=
  { forecast with charge := fun _ offer => some <| if offer.machine == "worker-a" then
    #[3, 3, 3, 3, 0, 0, 0, 0] else #[0, 0, 0, 0, 3, 3, 3, 3] }

#guard PhaseAdvice.plan hard averages = .ok incumbent

private def unavailable : PhaseAdvice.Forecast :=
  { forecast with charge := fun request offer =>
    if offer.id == buildOnB.id then none else forecast.charge request offer }

private def truncated : PhaseAdvice.Forecast :=
  { forecast with charge := fun request offer =>
    if offer.id == buildOnB.id then some #[0, 0, 0, 0, 1, 1, 1] else forecast.charge request offer }

#guard PhaseAdvice.plan hard unavailable = .ok incumbent
#guard PhaseAdvice.plan hard truncated = .ok incumbent
#guard PhaseAdvice.plan hard { forecast with snapshotId := "stale" } = .ok incumbent

-- A forecast can fail to place all incumbent work. The hard plan survives.
private def bothLate : PhaseAdvice.Forecast :=
  { forecast with dimensions := forecast.dimensions.set! 7 ⟨"b cpu/3", 8, 7⟩ }

#guard PhaseAdvice.plan hard bothLate = .ok incumbent

-- If B acquires a fresh hold, the old advice fails hard validation.
private def newHold : Snapshot :=
  { hard with resources := hard.resources.set! 1 ⟨"worker-b slots", 2, 2⟩ }

#guard (newHold.validate recommended).isOk = false
#guard PhaseAdvice.plan newHold forecast = .ok incumbent
