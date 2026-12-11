module

public import Cslib.Languages.StatefulProcesses.Network
public import Hydra.Protocol.Discovery
import all Hydra.Protocol.Discovery

/-!
A synchronous endpoint projection for the finite discovery example. A value rendezvous
delivers the job and a selection rendezvous delivers the terminal signal. The trace
contains no event for evaluator process exit or worker start. The gated `iets` VM fixture
observes a worker start while the evaluator is still running, which is a separate check.
-/

namespace Hydra.Protocol.Discovery

open Cslib Cslib.StatefulProcesses

deriving instance DecidableEq for Role, Variable

/-- A role-local program in CSLib's synchronous process calculus. -/
public abbrev Endpoint (Job : Type) := Process Role Variable Job Empty Signal Empty

/-- Project the straight-line variable communications and selections of the example.
Self-communication and other choreography constructs have no projection here. -/
public def project (role : Role) :
    Cslib.Languages.Mech.Choreography Role Variable Job Empty Signal Empty →
      Option (Endpoint Job)
  | .nil => some .nil
  | .pre (.com sender (.var value) receiver target) tail => do
      if sender = receiver then none else
        let next ← project role tail
        if role = sender then some (.pre (.sendValue receiver (.var value)) next)
        else if role = receiver then some (.pre (.recvValue sender target) next)
        else some next
  | .pre (.sel sender receiver signal) tail => do
      if sender = receiver then none else
        let next ← project role tail
        if role = sender then some (.pre (.sendLabel receiver signal) next)
        else if role = receiver then some (.recvLabel sender [(signal, next)])
        else some next
  | _ => none

/-- The projected endpoints of the admission example. -/
public def endpoints (Job : Type) (role : Role) : Endpoint Job :=
  (project role (admitBeforeFinish Job)).get (by cases role <;> rfl)

/-- Every participant receives the corresponding local program by projection. -/
public theorem endpoints_programs (Job : Type) :
    endpoints Job .evaluator =
      .pre (.sendValue .scheduler (.var .job)) (.pre (.sendLabel .scheduler .finished) .nil) ∧
    endpoints Job .scheduler = .pre (.recvValue .evaluator .job)
      (.pre (.sendValue .worker (.var .job)) (.recvLabel .evaluator [(.finished, .nil)])) ∧
    endpoints Job .worker = .pre (.recvValue .scheduler .job) .nil :=
  ⟨rfl, rfl, rfl⟩

/-- The local program network and the participants' stores. -/
public abbrev Configuration (Job : Type) := Cfg Role Variable Job Empty Signal Empty

/-- A concrete observation of the synchronous network. -/
public abbrev Observation (Job : Type) := Cfg.TrLabel Role Job Signal

/-- The example uses CSLib's network transitions. There are no function calls or guards. -/
public def endpointLts (Job : Type) : LTS (Configuration Job) (Observation Job) :=
  Cfg.lts (fun _ => false) (fun f => f.elim)

/-- A store assigns a private job value to each participant. -/
public abbrev Store (Job : Type) := Mech.GlobalStore Role Variable Job

private abbrev initial (store : Store Job) : Configuration Job := ⟨endpoints Job, store⟩

private def afterReport (state : Configuration Job) : Configuration Job where
  net :=
    let evaluator := .pre (.sendLabel .scheduler .finished) .nil
    let scheduler := .pre (.sendValue .worker (.var .job)) (.recvLabel .evaluator [(.finished, .nil)])
    Function.update (Function.update state.net Role.evaluator evaluator) Role.scheduler scheduler
  store := state.store[(Role.scheduler, Variable.job) := state.store .evaluator .job]

private def afterDispatch (state : Configuration Job) : Configuration Job where
  net :=
    let scheduler := .recvLabel .evaluator [(.finished, .nil)]
    Function.update (Function.update state.net Role.scheduler scheduler) Role.worker .nil
  store := state.store[(Role.worker, Variable.job) := state.store .scheduler .job]

private def afterFinish (state : Configuration Job) : Configuration Job where
  net := Function.update (Function.update state.net Role.evaluator .nil) Role.scheduler .nil
  store := state.store

private theorem configuration_eq {a b : Configuration Job}
    (net : a.net = b.net) (store : a.store = b.store) : a = b := by
  cases a
  cases b
  simp_all

private theorem nilNetwork_terminal (state : Configuration Job) (nil : ∀ role, state.net role = .nil) :
    (endpointLts Job).IsTerminal state := by
  intro label next step
  have noAction {role action process} :
      ¬ Process.lts.Tr (state.net role) action process := by
    rw [nil role]
    intro transition
    cases transition
  change Cfg.Tr _ _ state label next at step
  cases step with
  | assign step | condThen step | condElse step =>
    cases step with
    | «local» _ step _ => exact noAction step
  | com step =>
    cases step with
    | com send _ _ => exact noAction send
  | sel step =>
    cases step with
    | sel send _ _ => exact noAction send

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
  let reported := afterReport (initial store)
  let dispatched := afterDispatch reported
  let final := afterFinish dispatched
  have report : (endpointLts Job).Tr (initial store) (.com .evaluator .scheduler (store .evaluator .job))
      reported :=
    .com (.com .pre .pre rfl) .var rfl
  have dispatch : (endpointLts Job).Tr reported (.com .scheduler .worker (store .evaluator .job))
      dispatched :=
    .com (.com .pre .pre rfl) .var rfl
  have finish : (endpointLts Job).Tr dispatched (.sel .evaluator .scheduler .finished) final :=
    .sel (.sel .pre (.recvLabel (List.mem_cons_self ..)) rfl) rfl
  exact ⟨final, .stepL report (.stepL dispatch (.stepL finish .refl)), rfl,
    nilNetwork_terminal final (by intro role; cases role <;> rfl)⟩

private theorem noLocal {state next : Configuration Job} {role : Role}
    (communicates : ∀ p {action program}, Process.lts.Tr (state.net p) action program →
      action.isInternal = false)
    (step : (endpointLts Job).Tr state (.local role) next) : False := by
  change Cfg.Tr _ _ state (.local role) next at step
  cases step with
  | assign network | condThen network | condElse network =>
    cases network with
    | «local» internal action _ =>
      rw [communicates role action] at internal
      contradiction

private theorem onlyReport (store : Store Job) {label next}
    (step : (endpointLts Job).Tr (initial store) label next) :
    label = .com .evaluator .scheduler (store .evaluator .job) ∧
      next = afterReport (initial store) := by
  change Cfg.Tr _ _ _ _ _ at step
  cases label with
  | «local» role =>
    exact (noLocal (by intro p _ _ action; cases p <;> cases action <;> rfl) step).elim
  | com sender receiver value =>
    cases step with
    | com network evaluation storeUpdate =>
      cases network with
      | com send recv netUpdate =>
        cases sender <;> cases send
        cases recv
        cases evaluation
        exact ⟨rfl, configuration_eq netUpdate storeUpdate⟩
  | sel sender receiver sig =>
    cases step with
    | sel network _ =>
      cases network with
      | sel send _ _ => cases sender <;> cases send

private theorem onlyDispatch (store : Store Job) {label next}
    (step : (endpointLts Job).Tr (afterReport (initial store)) label next) :
    label = .com .scheduler .worker (store .evaluator .job) ∧
      next = afterDispatch (afterReport (initial store)) := by
  change Cfg.Tr _ _ _ _ _ at step
  cases label with
  | «local» role =>
    exact (noLocal (by intro p _ _ action; cases p <;> cases action <;> rfl) step).elim
  | com sender receiver value =>
    cases step with
    | com network evaluation storeUpdate =>
      cases network with
      | com send recv netUpdate =>
        cases sender <;> cases send
        cases recv
        cases evaluation
        exact ⟨rfl, configuration_eq netUpdate storeUpdate⟩
  | sel sender receiver sig =>
    cases step with
    | sel network _ =>
      cases network with
      | sel send recv _ =>
        cases sender <;> cases send
        cases recv

private theorem onlyFinish (store : Store Job) {label next}
    (step : (endpointLts Job).Tr (afterDispatch (afterReport (initial store))) label next) :
    label = .sel .evaluator .scheduler .finished ∧
      next = afterFinish (afterDispatch (afterReport (initial store))) := by
  change Cfg.Tr _ _ _ _ _ at step
  cases label with
  | «local» role =>
    exact (noLocal (by intro p _ _ action; cases p <;> cases action <;> rfl) step).elim
  | com sender receiver value =>
    cases step with
    | com network _ _ =>
      cases network with
      | com send _ _ => cases sender <;> cases send
  | sel sender receiver sig =>
    cases step with
    | sel network storeUpdate =>
      cases network with
      | sel send recv netUpdate =>
        cases sender <;> cases send
        cases recv with
        | recvLabel branch =>
          simp only [List.mem_singleton, Prod.mk.injEq] at branch
          obtain ⟨_, rfl⟩ := branch
          exact ⟨rfl, configuration_eq netUpdate storeUpdate⟩

/-- Every execution of the projected example observes a prefix of the report, job dispatch,
and terminal receipt in that order. -/
public theorem admitBeforeFinish_tracePrefix (store : Store Job)
    {observations : List (Observation Job)} {state : Configuration Job}
    (run : (endpointLts Job).MTr ⟨endpoints Job, store⟩ observations state) :
    observations <+:
      [.com .evaluator .scheduler (store .evaluator .job),
       .com .scheduler .worker (store .evaluator .job),
       .sel .evaluator .scheduler .finished] := by
  cases run with
  | refl => exact List.nil_prefix
  | stepL report run =>
    obtain ⟨rfl, rfl⟩ := onlyReport store report
    cases run with
    | refl => exact ⟨_, rfl⟩
    | stepL dispatch run =>
      obtain ⟨rfl, rfl⟩ := onlyDispatch store dispatch
      cases run with
      | refl => exact ⟨_, rfl⟩
      | stepL finish run =>
        obtain ⟨rfl, rfl⟩ := onlyFinish store finish
        cases run with
        | refl => exact ⟨[], rfl⟩
        | stepL step _ => exact (nilNetwork_terminal _ (by intro p; cases p <;> rfl) _ _ step).elim

end Hydra.Protocol.Discovery
