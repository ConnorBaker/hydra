module

public import Cslib.Languages.StatefulProcesses.Network
public import HydraSessions.Discovery
import all HydraSessions.Discovery
import HydraSessions.EndpointSteps
public import HydraSessions.StraightLine

/-!
A synchronous endpoint projection for the finite discovery example. A value rendezvous
delivers the job and a selection rendezvous delivers the terminal signal. The trace
contains no event for evaluator process exit or worker start. The gated `iets` VM fixture
observes a worker start while the evaluator is still running, which is a separate check.
-/

open Hydra.Sessions

namespace Hydra.Protocol.Discovery

open Cslib Cslib.StatefulProcesses

/-- A role-local program in CSLib's synchronous process calculus. -/
public abbrev Endpoint (Job : Type) := Process Role (localSig Job) Signal Empty

/-- Project the straight-line variable communications and selections of the example.
Self-communication and other choreography constructs have no projection here. -/
@[expose] public def project (role : Role) :
    Cslib.Languages.Mech.Choreography Role (sig Job) Signal Empty →
      Option (Endpoint Job) :=
  StraightLine.project role

/-- The projected endpoints of the admission example. -/
@[expose] public def endpoints (Job : Type) (role : Role) : Endpoint Job :=
  (project role (admitBeforeFinish Job)).get (by cases role <;> rfl)

/-- Every participant receives the corresponding local program by projection. -/
public theorem endpoints_programs (Job : Type) :
    endpoints Job .evaluator =
      .pre (.sendValue .scheduler (.var jobVar)) (.pre (.sendLabel .scheduler .finished) .nil) ∧
    endpoints Job .scheduler = .pre (.recvValue .evaluator jobVar)
      (.pre (.sendValue .worker (.var jobVar)) (.recvLabel .evaluator [(.finished, .nil)])) ∧
    endpoints Job .worker = .pre (.recvValue .scheduler jobVar) .nil :=
  ⟨rfl, rfl, rfl⟩

/-- The local program network and the participants' stores. -/
public abbrev Configuration (Job : Type) := Cfg Role (sig Job) Signal Empty

/-- A concrete observation of the synchronous network. -/
public abbrev Observation (_Job : Type) := Cfg.TrLabel.{0} Role Signal

/-- The example uses CSLib's network transitions. There are no function calls or guards. -/
public def endpointLts (Job : Type) : LTS (Configuration Job) (Observation Job) :=
  Cfg.lts

/-- A store assigns a private job value to each participant. -/
public abbrev Store (Job : Type) := (sig Job).Store

private abbrev admitSteps (Job : Type) : List (StraightLine.Step Role (sig Job) Signal) :=
  [.com .evaluator (.var jobVar) .scheduler jobVar (by decide),
   .com .scheduler (.var jobVar) .worker jobVar (by decide),
   .sel .evaluator .scheduler .finished (by decide)]

private theorem endpoints_eq (Job : Type) :
    endpoints Job = StraightLine.endpoint (admitSteps Job) := by
  funext role
  cases role <;> rfl

private theorem via_scheduler (Job : Type) :
    ∀ s ∈ admitSteps Job, s.Touches .scheduler := by
  intro s hs
  simp only [admitSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact .inr rfl
  · exact .inl rfl
  · exact .inr rfl

private theorem nilNetwork_terminal (state : Configuration Job) (nil : ∀ role, state.net role = .nil) :
    (endpointLts Job).IsTerminal state := by
  intro label next step
  exact EndpointSteps.no_step nil step

/-- The projected network can deliver the evaluator's job to the worker before delivering
the terminal selection. This finite trace ends with all role programs terminated. -/
public theorem admitBeforeFinish_completeTrace (store : Store Job) :
    ∃ final : Configuration Job,
      (endpointLts Job).MTr ⟨endpoints Job, store⟩
        [.com .evaluator .scheduler (store .evaluator .job),
         .com .scheduler .worker (store .evaluator .job),
         .sel .evaluator .scheduler .finished] final ∧
      final.store .worker .job = store .evaluator .job ∧
      (endpointLts Job).IsTerminal final := by
  let s₁ := store[⟨Role.scheduler, jobVar⟩ := store .evaluator .job]
  let s₂ := s₁[⟨Role.worker, jobVar⟩ := store .evaluator .job]
  have step1 : StraightLine.Step.Enabled (SelLabel := Signal)
      (.com .evaluator (.var jobVar) .scheduler jobVar (by decide)) store
      (.com .evaluator .scheduler (store .evaluator .job)) s₁ :=
    .com (by decide) (.var jobVar) rfl rfl
  have step2 : StraightLine.Step.Enabled (SelLabel := Signal)
      (.com .scheduler (.var jobVar) .worker jobVar (by decide)) s₁
      (.com .scheduler .worker (store .evaluator .job)) s₂ :=
    .com (by decide) (by simp [s₁]) rfl rfl
  have step3 : StraightLine.Step.Enabled (SelLabel := Signal)
      (.sel .evaluator .scheduler .finished (by decide)) s₂
      (.sel .evaluator .scheduler .finished) s₂ :=
    .sel (by decide) rfl rfl
  have run := StraightLine.trace_sound (ProcName := Empty) (.cons step1 (.cons step2 (.cons step3 (.nil s₂))))
  rw [← endpoints_eq Job] at run
  exact ⟨⟨StraightLine.endpoint [], s₂⟩, run, rfl, nilNetwork_terminal _ (fun _ => rfl)⟩

private theorem eval_job {Job : Type} {σ : (localSig Job).Store} {v : Job}
    (h : Mech.LocalSig.Expr.Eval σ (.var jobVar) v) : v = σ .job := by
  cases h; rfl

/-- Every execution of the projected example observes a prefix of the report, job dispatch,
and terminal receipt in that order. -/
public theorem admitBeforeFinish_tracePrefix (store : Store Job)
    {observations : List (Observation Job)} {state : Configuration Job}
    (run : (endpointLts Job).MTr ⟨endpoints Job, store⟩ observations state) :
    observations <+:
      [.com .evaluator .scheduler (store .evaluator .job),
       .com .scheduler .worker (store .evaluator .job),
       .sel .evaluator .scheduler .finished] := by
  rw [endpoints_eq Job] at run
  obtain ⟨prior, _, eq, gt, _⟩ := StraightLine.trace_residual (via_scheduler Job) run
  rcases prior with _ | ⟨step1, _ | ⟨step2, _ | ⟨step3, _ | _⟩⟩⟩
  · cases gt
    exact List.nil_prefix
  · cases gt with
    | cons e1 rest =>
      cases rest
      simp only [admitSteps, List.cons_append, List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, _⟩ := eq
      cases e1 with
      | com _ eval1 hl1 _ =>
        obtain rfl := eval_job eval1
        rw [hl1]
        exact ⟨_, rfl⟩
  · cases gt with
    | cons e1 rest =>
      cases rest with
      | cons e2 tail =>
        cases tail
        simp only [admitSteps, List.cons_append, List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl, _⟩ := eq
        cases e1 with
        | com _ eval1 hl1 hs1 =>
          obtain rfl := eval_job eval1
          cases e2 with
          | com _ eval2 hl2 _ =>
            obtain rfl := eval_job eval2
            rw [hl1, hl2, hs1]
            exact ⟨_, rfl⟩
  · cases gt with
    | cons e1 rest =>
      cases rest with
      | cons e2 tail =>
        cases tail with
        | cons e3 done =>
          cases done
          simp only [admitSteps, List.cons_append, List.nil_append, List.cons.injEq] at eq
          obtain ⟨rfl, rfl, rfl, _⟩ := eq
          cases e1 with
          | com _ eval1 hl1 hs1 =>
            obtain rfl := eval_job eval1
            cases e2 with
            | com _ eval2 hl2 _ =>
              obtain rfl := eval_job eval2
              cases e3 with
              | sel _ hl3 _ =>
                rw [hl1, hl2, hl3, hs1]
                exact ⟨[], rfl⟩
  · simp [admitSteps] at eq

end Hydra.Protocol.Discovery
