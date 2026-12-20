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

private theorem fullTrace (store : Store Job) :
    StraightLine.GlobalTrace (admitSteps Job) store
      [.com .evaluator .scheduler (store .evaluator .job),
       .com .scheduler .worker (store .evaluator .job),
       .sel .evaluator .scheduler .finished]
      ((store[⟨Role.scheduler, jobVar⟩ := store .evaluator .job])[⟨Role.worker, jobVar⟩ :=
        store .evaluator .job]) := by
  let s₁ := store[⟨Role.scheduler, jobVar⟩ := store .evaluator .job]
  let s₂ := s₁[⟨Role.worker, jobVar⟩ := store .evaluator .job]
  exact .cons (.com (by decide) (.var jobVar) rfl rfl)
    (.cons (s₀ := s₁) (.com (by decide) (by simp [s₁]) rfl rfl)
      (.cons (s₀ := s₂) (.sel (by decide) rfl rfl) (.nil s₂)))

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
  have run := StraightLine.trace_sound (ProcName := Empty) (fullTrace store)
  rw [← endpoints_eq Job] at run
  exact ⟨⟨StraightLine.endpoint [], _⟩, run, rfl, nilNetwork_terminal _ (fun _ => rfl)⟩

private theorem admitSteps_det (Job : Type) :
    ∀ s ∈ admitSteps Job, ∀ {st : Store Job} {l₁ l₂ st₁ st₂},
      s.Enabled st l₁ st₁ → s.Enabled st l₂ st₂ → l₁ = l₂ ∧ st₁ = st₂ := by
  intro s hs st l₁ l₂ st₁ st₂ h₁ h₂
  simp only [admitSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · cases h₁ with | com _ e1 hl1 hs1 => cases h₂ with | com _ e2 hl2 hs2 =>
      rw [EndpointSteps.eval_var_iff] at e1 e2; subst e1 e2 hl1 hl2 hs1 hs2; exact ⟨rfl, rfl⟩
  · cases h₁ with | com _ e1 hl1 hs1 => cases h₂ with | com _ e2 hl2 hs2 =>
      rw [EndpointSteps.eval_var_iff] at e1 e2; subst e1 e2 hl1 hl2 hs1 hs2; exact ⟨rfl, rfl⟩
  · cases h₁ with | sel _ hl1 hs1 => cases h₂ with | sel _ hl2 hs2 =>
      subst hl1 hl2 hs1 hs2; exact ⟨rfl, rfl⟩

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
  exact StraightLine.trace_prefix_of_det (via_scheduler Job) (admitSteps_det Job)
    (fullTrace store) run

end Hydra.Protocol.Discovery
