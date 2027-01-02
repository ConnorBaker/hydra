import HydraPlanning.Locality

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

-- A backend can choose another order than the local planner. Even the fallback
-- has to retain this incumbent, including its original hard charges.
private def remote : Snapshot.Plan := { incumbent with selected := incumbent.selected.reverse }

private def projectedBuild : Snapshot.Selection :=
  ⟨"build", .realization, { buildOnB with charges := #[0, 1, 0, 0, 0, 0, 1, 1, 1, 7] }⟩

private def projectedEvaluation : Snapshot.Selection :=
  ⟨"evaluate", .evaluation, { evaluate with charges := #[1, 0, 1, 1, 1, 7, 0, 0, 0, 0] }⟩

private def advise (reply : Snapshot.Plan → Option Snapshot.Plan) (validReply := false) :
    Except String (Snapshot.Plan × PhaseAdvice.Effect) := do
  let comparison ← PhaseAdvice.prepare hard remote forecast
  let some projection := comparison.projection | throw "missing phase comparison"
  unless projection.id != hard.id && projection.requests.map (·.id) == #["build", "evaluate"] do
    throw "projection lost correlation or incumbent order"
  let valid : Snapshot.Plan := ⟨projection.id, #[projectedBuild, projectedEvaluation]⟩
  projection.validate valid
  let proposed := reply valid
  if validReply then
    let some plan := proposed | throw "missing expected comparison reply"
    projection.validate plan
  return PhaseAdvice.finishObserved comparison proposed

#guard hard.validate remote = .ok ()
#guard advise some = .ok ({ recommended with selected := recommended.selected.reverse }, .changed)
#guard advise (fun _ => none) = .ok (remote, .unavailable)
#guard advise (fun p => some { p with snapshotId := hard.id }) = .ok (remote, .declined)

-- These replies pass projected validation, yet lose work or reorder it.
#guard advise (fun p => some { p with selected := p.selected.reverse }) true = .ok (remote, .declined)
#guard advise (fun p => some { p with selected := #[projectedBuild] }) true = .ok (remote, .declined)
#guard advise (fun p => some { p with selected := #[] }) true = .ok (remote, .declined)

-- Erasing either charge would still leave an offer that fits. Accepting it
-- by name and then reconstructing the original offer would hide the forgery.
private def undercharge (i : Nat) (p : Snapshot.Plan) : Option Snapshot.Plan :=
  let offer := projectedBuild.alternative
  let changed := { projectedBuild with alternative.charges := offer.charges.set! i 0 }
  some { p with selected := #[changed, projectedEvaluation] }

#guard advise (undercharge 1) = .ok (remote, .declined)
#guard advise (undercharge 9) = .ok (remote, .declined)
#guard (PhaseAdvice.prepare newHold recommended forecast).isOk = false

private def skipComparison (input : PhaseAdvice.Forecast) : Bool := Id.run do
  let .ok comparison := PhaseAdvice.prepare hard remote input | return false
  return comparison.projection.isNone &&
    PhaseAdvice.finishObserved comparison none == (remote, .unavailable) &&
    PhaseAdvice.finishObserved comparison (some recommended) == (remote, .unavailable)

#guard skipComparison unavailable
#guard skipComparison truncated
#guard skipComparison { forecast with snapshotId := "stale" }
#guard skipComparison { forecast with dimensions := forecast.dimensions.set! 0 ⟨"worker-a slots", 8, 0⟩ }

-- Every projected plan differs from the hard plan before restoration.
private def compareForecast (input : PhaseAdvice.Forecast) :
    Except String (Snapshot.Plan × PhaseAdvice.Effect) := do
  let comparison ← PhaseAdvice.prepare hard incumbent input
  let some projection := comparison.projection | throw "missing usable projection"
  let proposed ← projection.plan
  if proposed == incumbent then throw "comparison did not include forecast data"
  return PhaseAdvice.finishObserved comparison (some proposed)

#guard compareForecast forecast = .ok (recommended, .changed)
#guard compareForecast averages = .ok (incumbent, .preserved)
#guard compareForecast bothLate = .ok (incumbent, .declined)

-- A planner can change the offer without changing the machine, even on
-- an all-zero forecast. The effect records only the final choice.
private def sameMachine : Except String PhaseAdvice.Effect := do
  let other := { evaluate with id := "eval-a-other" }
  let snapshot := { hard with requests := #[⟨"evaluate", .evaluation, #[evaluate, other]⟩] }
  let comparison ← PhaseAdvice.prepare snapshot (← snapshot.plan) {
    snapshotId := snapshot.id
    dimensions := #[⟨"cpu", 1, 0⟩]
    charge := fun _ _ => some #[0] }
  let some projection := comparison.projection | throw "missing same-machine projection"
  let selected : Snapshot.Selection := ⟨"evaluate", .evaluation, other⟩
  let proposed := { selected with alternative.charges := other.charges.push 0 }
  let (plan, effect) := PhaseAdvice.finishObserved comparison (some ⟨projection.id, #[proposed]⟩)
  unless plan == ⟨snapshot.id, #[selected]⟩ do throw "changed offer was not restored"
  return effect

#guard sameMachine = .ok .changed

-- Local offer IDs can recur across rows. Select a sparse, reversed subset
-- across the lookup threshold and reuse the same machine for both offers.
private def sparse (n : Nat) : Except String Unit := do
  let request := fun i => (⟨s!"job-{i}", .realization,
    #[⟨"one", "host", #[0]⟩, ⟨"two", "host", #[i+1]⟩]⟩ : Snapshot.Request)
  let rows := (Array.range 64).map request
  let s : Snapshot := ⟨"work", #[⟨"slots", 2048, 0⟩], rows⟩
  let work := (Array.range n).map fun i => 63 - i * 2
  let first : Snapshot.Plan := ⟨s.id, work.map fun i =>
    ⟨(request i).id, .realization, ⟨"one", "host", #[0]⟩⟩⟩
  let target : Snapshot.Plan := ⟨s.id, work.map fun i =>
    ⟨(request i).id, .realization, ⟨"two", "host", #[i+1]⟩⟩⟩
  let c ← PhaseAdvice.prepare s first ⟨s.id, #[⟨"slot-hour", n, 0⟩], fun _ _ => some #[1]⟩
  let some p := c.projection | throw "lost projection"
  let choices := target.selected.map fun x => { x with alternative.charges := x.alternative.charges.push 1 }
  let finish := fun xs => PhaseAdvice.finishObserved c (some ⟨p.id, xs⟩)
  unless finish choices == (target, .changed) do throw "changed original offer"
  unless finish (choices.modify 0 fun x => {x with alternative.charges := #[62, 1]}) ==
    (first, .declined) do throw "accepted equal IDs and charges from a different request"
  unless finish (choices.modify 1 fun x => {x with kind := .evaluation}) ==
    (first, .declined) do throw "accepted wrong kind"

#guard sparse 16 = .ok ()
#guard sparse 17 = .ok ()

-- No hard dimensions: truncating first would hide a forged forecast.
private def suffixOnly (units : Nat) : Except String PhaseAdvice.Effect := do
  let only := { evaluate with charges := #[] }
  let snapshot : Snapshot := ⟨hard.id, #[], #[⟨"evaluate", .evaluation, #[only]⟩]⟩
  let comparison ← PhaseAdvice.prepare snapshot (← snapshot.plan)
    ⟨hard.id, #[⟨"predicted", 2, 0⟩], fun _ _ => some #[1]⟩
  let some projected := comparison.projection | throw "missing single forecast dimension"
  let reply := { only with charges := #[units] }
  return (PhaseAdvice.finishObserved comparison (some ⟨projected.id, #[⟨"evaluate", .evaluation, reply⟩]⟩)).2

#guard suffixOnly 1 = .ok .preserved
#guard suffixOnly 0 = .ok .declined
#guard !({ hard with requests := #[⟨"evaluate", .evaluation,
  #[evaluate, { evaluate with charges := #[0, 1] }]⟩] } : Snapshot).check.isOk

-- Both jobs require a common path and a private path of equal size.
-- Both stores lack either the common path or the two private paths.
-- Only job two needs an extra 128 bytes already registered on B.
private def overlap (sharedMissing : Bool) :
    Except String (Nat × Nat × Nat × Nat) := do
  let snapshot := { hard with requests := #["one", "two"].map fun id =>
    ⟨id, .realization, #[buildOnA, buildOnB]⟩ }
  let missing (s : Snapshot.Selection) : List (String × String × Nat) :=
    let m := s.alternative.machine
    let path := if sharedMissing then "shared" else s.requestId
    [(m, path, 1024), (m, s.requestId ++ ".drv", 984)] ++
      if m == "worker-a" && s.requestId == "two" then [(m, "extra", 128)] else []
  let estimate : Locality.Estimate := fun s => some ((missing s).map (·.2.2)).sum
  let scores := snapshot.requests.flatMap fun r =>
    r.alternatives.map fun offer => estimate ⟨r.id, r.kind, offer⟩
  unless scores == #[2008, 2008, 2136, 2008].map some do throw "unexpected offer estimates"
  let distinct (p : Snapshot.Plan) := ((p.selected.toList.flatMap missing).eraseDups.map (·.2.2)).sum
  let first ← snapshot.plan
  let some costs := Locality.forecast estimate first | throw "missing comparison"
  match h : PhaseAdvice.prepare snapshot first costs with
  | .error e => throw e
  | .ok comparison =>
    let some projected := comparison.projection | throw "missing projection"
    let advice : PhaseAdvice.Advice snapshot first :=
      .compared comparison ⟨costs, h⟩ (some (← projected.plan))
    let (second, some .changed) := (Locality.prefer estimate advice).result
      | throw "expected a changed placement"
    let some before := Locality.total estimate first | throw "missing first sum"
    let some after := Locality.total estimate second | throw "missing second sum"
    return (before, after, distinct first, distinct second)

-- Identical per-offer estimates. The same change from A,A to A,B can
-- raise or lower the distinct missing bytes across the two stores.
#guard overlap true = .ok (4144, 4016, 3120, 4016)
#guard overlap false = .ok (4144, 4016, 4144, 4016)

-- A local ranking can prefer the second worker without offering a forecast.
private def direct (snapshot : Snapshot) (first proposed : Snapshot.Plan) :=
  (PhaseAdvice.Advice.direct proposed : PhaseAdvice.Advice snapshot first).result

#guard direct hard incumbent recommended = (recommended, some .changed)
#guard direct hard incumbent incumbent = (incumbent, some .preserved)
#guard direct hard incumbent { recommended with snapshotId := "stale" } = (incumbent, some .declined)
#guard direct hard incumbent { recommended with selected := recommended.selected.reverse } =
  (incumbent, some .declined)
#guard direct hard incumbent { recommended with selected := recommended.selected.pop } =
  (incumbent, some .declined)
private def forged : Snapshot.Plan := { recommended with
  selected := recommended.selected.set! 1 ⟨"build", .realization, { buildOnB with charges := #[0, 0] }⟩ }
#guard direct hard incumbent forged = (incumbent, some .declined)
#guard direct newHold incumbent recommended = (incumbent, some .declined)
#guard direct hard ⟨hard.id, #[]⟩ recommended = (⟨hard.id, #[]⟩, none)
