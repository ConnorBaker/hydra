module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import Hydra.Protocol.WorkerControl.Scoped
import all Hydra.Protocol.WorkerControl
import all Hydra.Denotation.WorkerExecution

/-! A finite controller program sends commands to one worker. The worker
computes each phase observation locally from the received request and its
own previous state. Synchronous communication and the exact initial origin,
phase and verification predicate are premises. An observed transition is
not a claim about an RPC status, successful completion or transport. -/

namespace Hydra.Protocol.WorkerControl.Exchange

open Cslib Cslib.StatefulProcesses
open Hydra.WorkerExecution (Phase)
open Scoped (Origin)

/-- Participants in one dispatch's control exchange. -/
public inductive Role where
  /-- Issues commands and observes responses. -/
  | controller
  /-- Computes each transition in its own local store. -/
  | worker
  deriving DecidableEq

/-- The request cell and the retained phase observation. -/
public inductive Cell where
  /-- Incoming command. -/
  | request
  /-- Most recent phase and its context. -/
  | state
  deriving DecidableEq

/-- The state starts with no previous command. Each reply identifies the
source phase and command as well as the resulting phase. -/
public inductive Value where
  /-- Full command and addressed origin. -/
  | request (origin : Origin) (command : Command)
  /-- Worker origin, optional prior phase and command, and current phase. -/
  | state (origin : Origin) (previous : Option (Phase × Command)) (phase : Phase)

/-- The global language for the two roles. -/
public abbrev Global := Languages.Mech.Choreography Role Cell Value Unit Empty Empty
/-- Projected process for one participant. -/
public abbrev Endpoint := Process Role Cell Value Unit Empty Empty
/-- Local programs with the two stores. -/
public abbrev Configuration := Cfg Role Cell Value Unit Empty Empty
/-- Communication or worker-local action in a synchronous trace. -/
public abbrev Label := Cfg.TrLabel Role Value Empty
/-- Private values of both participants. -/
public abbrev Store := Mech.GlobalStore Role Cell Value

/-- Commands determine the global program, with no supplied reply script. -/
public def exchange (o : Origin) : List Command → Global
  | [] => .nil
  | c :: cs =>
    .pre (.com .controller (.val (.request o c)) .worker .request)
    (.pre (.assign .worker .state (.call () [.var .request, .var .state]))
    (.pre (.com .worker (.var .state) .controller .state) (exchange o cs)))

private def expr : Languages.Mech.Expr Cell Value Unit → Mech.Expr Cell Value Unit
  | .var x => .var x
  | .val v => .val v
  | .call f xs => .call f (xs.map expr)

/-- Project communications between distinct roles and local assignments. -/
public def project (r : Role) : Global → Option Endpoint
  | .nil => some .nil
  | .pre (.com p e q x) rest => do
    if p = q then none else
      let k ← project r rest
      if r = p then pure (.pre (.sendValue q (expr e)) k)
      else if r = q then pure (.pre (.recvValue p x) k)
      else pure k
  | .pre (.assign p x e) rest => do
    let k ← project r rest
    if r = p then pure (.pre (.assign x (expr e)) k) else pure k
  | _ => none

private def sendBack (k : Role → Endpoint) : Role → Endpoint
  | .controller => .pre (.recvValue .worker .state) (k .controller)
  | .worker => .pre (.sendValue .controller (.var .state)) (k .worker)

private def execute (k : Role → Endpoint) : Role → Endpoint
  | .controller => sendBack k .controller
  | .worker => .pre (.assign .state (.call () [.var .request, .var .state])) (sendBack k .worker)

/-- Each projected round uses the worker's previous observation as input. -/
public def endpoints (o : Origin) : List Command → Role → Endpoint
  | [], _ => .nil
  | c :: cs, .controller => .pre (.sendValue .worker (.val (.request o c))) (execute (endpoints o cs) .controller)
  | _ :: cs, .worker => .pre (.recvValue .controller .request) (execute (endpoints o cs) .worker)

/-- Projection succeeds for every command list. -/
public theorem endpoint_projection (o : Origin) (cs : List Command) (r : Role) :
    project r (exchange o cs) = some (endpoints o cs r) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases r <;> simp [exchange, project, ih, endpoints, execute, sendBack, expr]

private def evaluate (verified : Origin → Prop) : Mech.FunCallEval Unit Value
  | (), [.request target c, .state owner _ p], .state echo (some (before, command)) q =>
    target = owner ∧ echo = owner ∧ before = p ∧ command = c ∧ (session (verified owner)).Tr p c q
  | _, _, _ => False

/-- The only local computation interprets the existing command session. -/
public def network (verified : Origin → Prop) : LTS Configuration Label :=
  Cfg.lts (fun _ => false) (evaluate verified)

variable {verified : Origin → Prop} {o : Origin} {p q : Phase}
  {cs : List Command} {c : Command} {s : Store} {old : Option (Phase × Command)}

private def received (o : Origin) (c : Command) (s : Store) : Store :=
  s[(Role.worker, Cell.request) := Value.request o c]

private def computed (o : Origin) (p : Phase) (c : Command) (q : Phase) (s : Store) : Store :=
  (received o c s)[(Role.worker, Cell.state) := Value.state o (some (p,c)) q]

private def returned (o : Origin) (p : Phase) (c : Command) (q : Phase) (s : Store) : Store :=
  (computed o p c q s)[(Role.controller, Cell.state) := Value.state o (some (p,c)) q]

private theorem request_step :
    (network verified).Tr ⟨endpoints o (c :: cs), s⟩ (.com .controller .worker (.request o c))
      ⟨execute (endpoints o cs), received o c s⟩ := by
  exact .com (.com .pre .pre (by funext r; cases r <;> rfl)) .val rfl

private theorem compute_step (stored : s .worker .state = .state o old p)
    (step : Step (verified o) p c q) :
    (network verified).Tr ⟨execute (endpoints o cs), received o c s⟩ (.local .worker)
      ⟨sendBack (endpoints o cs), computed o p c q s⟩ := by
  refine .assign (.local rfl .pre (by funext r; cases r <;> rfl))
    (.call (.cons .var (.cons .var .nil)) ?_) rfl
  change evaluate verified () [.request o c, s .worker .state] _
  rw [stored]
  exact ⟨rfl, rfl, rfl, rfl, step⟩

private theorem response_step :
    (network verified).Tr ⟨sendBack (endpoints o cs), computed o p c q s⟩
      (.com .worker .controller (.state o (some (p,c)) q))
      ⟨endpoints o cs, returned o p c q s⟩ := by
  exact .com (.com .pre .pre (by funext r; cases r <;> rfl)) .var rfl

private theorem cfg_eq {a b : Configuration} (hn : a.net = b.net) (hs : a.store = b.store) :
    a = b := by
  cases a; cases b; simp_all

private theorem noLocal {state next : Configuration} {r : Role}
    (external : ∀ p {a k}, Process.lts.Tr (state.net p) a k → a.isInternal = false)
    (step : (network verified).Tr state (.local r) next) : False := by
  change Cfg.Tr _ _ _ _ _ at step
  cases step with
  | assign net | condThen net | condElse net =>
    cases net with
    | «local» internal act _ =>
      rw [external r act] at internal
      contradiction

variable {l : Label} {next : Configuration}

private theorem only_request
    (h : (network verified).Tr ⟨endpoints o (c :: cs), s⟩ l next) :
    l = .com .controller .worker (.request o c) ∧
    next = ⟨execute (endpoints o cs), received o c s⟩ := by
  change Cfg.Tr _ _ _ _ _ at h
  cases l with
  | «local» => exact (noLocal (by intro r _ _ a; cases r <;> cases a <;> rfl) h).elim
  | com r _ _ =>
    cases h with
    | com net ev update =>
      cases net with
      | com send recv hn =>
        cases r <;> cases send
        cases recv
        cases ev
        exact ⟨rfl, cfg_eq (hn.trans (by funext r; cases r <;> rfl)) update⟩
  | sel r _ _ =>
    cases h with
    | sel net _ => cases net with
      | sel send _ _ => cases r <;> cases send

private theorem only_response
    (h : (network verified).Tr ⟨sendBack (endpoints o cs), computed o p c q s⟩ l next) :
    l = .com .worker .controller (.state o (some (p,c)) q) ∧
    next = ⟨endpoints o cs, returned o p c q s⟩ := by
  change Cfg.Tr _ _ _ _ _ at h
  cases l with
  | «local» => exact (noLocal (by intro r _ _ a; cases r <;> cases a <;> rfl) h).elim
  | com r _ _ =>
    cases h with
    | com net ev update =>
      cases net with
      | com send recv hn =>
        cases r <;> cases send
        cases recv
        cases ev
        exact ⟨rfl, cfg_eq (hn.trans (by funext r; cases r <;> rfl)) update⟩
  | sel r _ _ =>
    cases h with
    | sel net _ => cases net with
      | sel send _ _ => cases r <;> cases send

private theorem only_compute {owner : Origin} (stored : s .worker .state = .state owner old p)
    (h : (network verified).Tr ⟨execute (endpoints o cs), received o c s⟩ l next) :
    owner = o ∧ ∃ q, Step (verified o) p c q ∧ l = .local .worker ∧
      next = ⟨sendBack (endpoints o cs), computed o p c q s⟩ := by
  change Cfg.Tr _ _ _ _ _ at h
  cases l with
  | «local» r =>
    cases h with
    | condThen net | condElse net =>
      cases net with
      | «local» _ act _ => cases r <;> cases act
    | assign net ev update =>
      cases net with
      | «local» _ act hn =>
        cases r <;> cases act
        cases ev with
        | call args result =>
          cases args with
          | cons fst rest =>
            cases fst
            cases rest with
            | cons snd empty =>
              cases snd
              cases empty
              change evaluate verified () [.request o c, s .worker .state] _ at result
              rw [stored] at result
              rename_i v _
              cases v with
              | request => contradiction
              | state target prev q =>
                cases prev with
                | none => contradiction
                | some pair =>
                  obtain ⟨before, command⟩ := pair
                  change o = owner ∧ target = owner ∧ before = p ∧ command = c ∧ Step (verified owner) p c q at result
                  obtain ⟨rfl, rfl, rfl, rfl, step⟩ := result
                  exact ⟨rfl, q, step, rfl, cfg_eq (hn.trans (by funext r; cases r <;> rfl)) update⟩
  | com r _ _ =>
    cases h with
    | com net _ _ => cases net with
      | com send _ _ => cases r <;> cases send
  | sel r _ _ =>
    cases h with
    | sel net _ => cases net with
      | sel send _ _ => cases r <;> cases send

/-- Render both messages and one local computation for each
(command, resulting phase), retaining the actual prior phase. -/
public def labels (o : Origin) (p : Phase) : List (Command × Phase) → List Label
  | [] => []
  | (c,q) :: tail =>
    .com .controller .worker (.request o c) :: .local .worker ::
    .com .worker .controller (.state o (some (p,c)) q) :: labels o q tail

/-- The initial pair seeds the first phase. Its command field is ignored.
Each edge is exactly a transition of the existing worker session. -/
public def reports (verified : Origin → Prop) (o : Origin) (p : Phase) (cs : List Command)
    (events : List Label) (q : Phase) : Prop :=
  ∃ log : List (Command × Phase), log.map Prod.fst = cs ∧
    events = labels o p log ∧ (log.map Prod.snd).getLastD p = q ∧
    ((Command.observe, p) :: log).IsChain fun a b => (session (verified o)).Tr a.2 b.1 b.2

private theorem reports_cons {events : List Label} {last : Phase}
    (h : Step (verified o) p c q) (tail : reports verified o q cs events last) :
    reports verified o p (c :: cs)
      (.com .controller .worker (.request o c) :: .local .worker ::
       .com .worker .controller (.state o (some (p,c)) q) :: events) last := by
  obtain ⟨log, rfl, rfl, rfl, ok⟩ := tail
  refine ⟨(c,q) :: log, rfl, rfl, List.getLastD_cons, List.isChain_cons_cons.mpr ⟨h, ?_⟩⟩
  exact List.isChain_cons.mpr (List.isChain_cons.mp ok)

private theorem reports_nil : reports verified o p [] [] p :=
  ⟨[], rfl, rfl, rfl, by simp⟩

/-- Both participants agree on the last observation, when there is one. -/
public def completed (o : Origin) (q : Phase) (finish : Configuration) : Prop :=
  (∀ r, finish.net r = .nil) ∧ ∃ prior,
    finish.store .worker .state = .state o prior q ∧
    (prior ≠ none → finish.store .controller .state = .state o prior q)

private theorem forward (h : Trace (verified o) p cs q)
    (stored : s .worker .state = .state o old p)
    (agreed : old ≠ none → s .controller .state = .state o old p) :
    ∃ events finish, (network verified).MTr ⟨endpoints o cs, s⟩ events finish ∧
      completed o q finish ∧ reports verified o p cs events q := by
  induction h generalizing s old with
  | nil => exact ⟨_, _, .refl, ⟨fun _ => rfl, _, stored, agreed⟩, reports_nil⟩
  | @cons p c mid cs q step _ ih =>
    obtain ⟨events, finish, run, done, obs⟩ :=
      ih (s := returned o p c mid s) (old := some (p,c)) rfl (fun _ => rfl)
    exact ⟨_, _, .stepL request_step (.stepL (compute_step stored step)
      (.stepL response_step run)), done, reports_cons step obs⟩

private theorem no_step {finish : Configuration} (halt : ∀ r, finish.net r = .nil)
    (h : (network verified).Tr finish l next) : False := by
  have impossible {r a k} : ¬ Process.lts.Tr (finish.net r) a k := by
    rw [halt r]
    intro h
    cases h
  change Cfg.Tr _ _ _ _ _ at h
  cases h with
  | assign net | condThen net | condElse net =>
    cases net with
    | «local» _ act _ => exact impossible act
  | com net =>
    cases net with
    | com send _ _ => exact impossible send
  | sel net =>
    cases net with
    | sel send _ _ => exact impossible send

private theorem round_trip {owner : Origin} {events : List Label} {finish : Configuration}
    (stored : s .worker .state = .state owner old p)
    (run : (network verified).MTr ⟨endpoints o (c :: cs), s⟩ events finish)
    (halt : ∀ r, finish.net r = .nil) :
    owner = o ∧ ∃ mid tail, Step (verified o) p c mid ∧
      events = .com .controller .worker (.request o c) :: .local .worker ::
        .com .worker .controller (.state o (some (p,c)) mid) :: tail ∧
      (network verified).MTr ⟨endpoints o cs, returned o p c mid s⟩ tail finish := by
  cases run with
  | refl => cases halt .controller
  | stepL first more =>
    obtain ⟨rfl, rfl⟩ := only_request first
    cases more with
    | refl => cases halt .controller
    | stepL second remaining =>
      obtain ⟨same, mid, step, rfl, rfl⟩ := only_compute stored second
      cases remaining with
      | refl => cases halt .controller
      | stepL third tail =>
        obtain ⟨rfl, rfl⟩ := only_response third
        exact ⟨same, mid, _, step, rfl, tail⟩

private theorem inverse {events : List Label} {finish : Configuration}
    (stored : s .worker .state = .state o old p)
    (agreed : old ≠ none → s .controller .state = .state o old p)
    (run : (network verified).MTr ⟨endpoints o cs, s⟩ events finish)
    (halt : ∀ r, finish.net r = .nil) :
    ∃ q, Trace (verified o) p cs q ∧ completed o q finish ∧ reports verified o p cs events q := by
  induction cs generalizing p s old events with
  | nil =>
    cases run with
    | refl => exact ⟨_, .nil _, ⟨halt, _, stored, agreed⟩, reports_nil⟩
    | stepL h _ => exact (no_step (fun _ => rfl) h).elim
  | cons c cs ih =>
    obtain ⟨_, mid, _, step, rfl, tail⟩ := round_trip stored run halt
    obtain ⟨q, trace, done, obs⟩ :=
      ih (p := mid) (old := some (p,c)) rfl (fun _ => rfl) tail
    exact ⟨q, .cons step trace, done, reports_cons step obs⟩

/-- The controller addresses one origin. The worker starts with its own origin. -/
public def initial (o owner : Origin) (p : Phase) (cs : List Command) : Configuration :=
  ⟨endpoints o cs, fun _ _ => .state owner none p⟩

/-- Every legal local trace can run to completion with exactly the corresponding messages. -/
public theorem realizes (trace : Trace (verified o) p cs q) :
    ∃ events finish, (network verified).MTr (initial o o p cs) events finish ∧
      completed o q finish ∧ reports verified o p cs events q :=
  forward (s := fun _ _ => .state o none p) (old := none) trace rfl (fun h => (h rfl).elim)

/-- Empty residual programs alone suffice to recover a continuous local trace,
including both message payloads and the phase at each step. -/
public theorem sound {events : List Label} {finish : Configuration}
    (run : (network verified).MTr (initial o o p cs) events finish)
    (halt : ∀ r, finish.net r = .nil) :
    ∃ q, Trace (verified o) p cs q ∧ completed o q finish ∧ reports verified o p cs events q :=
  inverse (old := none) (s := fun _ _ => .state o none p) rfl (fun h => (h rfl).elim) run halt

private theorem last_round {events : List Label} {finish : Configuration}
    (stored : s .worker .state = .state o old p)
    (run : (network verified).MTr ⟨endpoints o (c :: cs), s⟩ events finish)
    (halt : ∀ r, finish.net r = .nil) :
    ∃ front before command after,
      events = front ++ [.com .worker .controller (.state o (some (before,command)) after)] ∧
      ∀ r, finish.store r .state = .state o (some (before,command)) after := by
  induction cs generalizing p s old events c with
  | nil =>
    obtain ⟨_, mid, _, _, rfl, tail⟩ := round_trip stored run halt
    cases tail with
    | refl => exact ⟨[.com .controller .worker (.request o c), .local .worker],
        p, c, mid, rfl, by intro r; cases r <;> rfl⟩
    | stepL extra _ => exact (no_step (fun _ => rfl) extra).elim
  | cons d ds ih =>
    obtain ⟨_, mid, _, _, rfl, tail⟩ := round_trip stored run halt
    obtain ⟨front, b, cmd, a, eq, h⟩ := ih (p := mid) (old := some (p,c)) rfl tail
    exact ⟨.com .controller .worker (.request o c) :: .local .worker ::
      .com .worker .controller (.state o (some (p,c)) mid) :: front,
      b, cmd, a, by rw [eq]; rfl, h⟩

/-- After a nonempty terminating exchange, both roles retain the exact last reply. -/
public theorem last_observation {events : List Label} {finish : Configuration}
    (run : (network verified).MTr (initial o o p (c :: cs)) events finish)
    (halt : ∀ r, finish.net r = .nil) :
    ∃ front before command after,
      events = front ++ [.com .worker .controller (.state o (some (before,command)) after)] ∧
      ∀ r, finish.store r .state = .state o (some (before,command)) after :=
  last_round (old := none) (s := fun _ _ => .state o none p) rfl run halt

/-- A different initial worker origin prevents termination of any nonempty program. -/
public theorem wrong_origin {owner : Origin} {events : List Label} {finish : Configuration}
    (different : owner ≠ o)
    (run : (network verified).MTr (initial o owner p (c :: cs)) events finish) :
    ¬ ∀ r, finish.net r = .nil := fun halt =>
  different (round_trip (old := none) (s := fun _ _ => .state owner none p) rfl run halt).1

/-- Individually legal worker steps cannot be joined across a missing quiescence transition. -/
public theorem discontinuity (o : Origin) :
    Step False .pending .start .active ∧ Step False .quiescent .settle .settled ∧
    ¬ ∃ events finish, (network (fun _ => False)).MTr
      (initial o o .pending [.start,.settle]) events finish ∧ completed o .settled finish := by
  refine ⟨.started .pending, .released .quiescent rfl, ?_⟩
  rintro ⟨events, finish, run, halt, prior, endAt, _⟩
  obtain ⟨q, trace, ⟨_, old, eq, _⟩, _⟩ := sound run halt
  rw [endAt] at eq
  cases eq
  cases trace with
  | cons first rest =>
    cases rest with
    | cons last done =>
      cases done
      cases first <;> cases last

/-- Before a response, identical public labels allow distinct worker phases. -/
public theorem incomplete (o : Origin) (v : Origin → Prop) (admitted : Bool) :
    ∃ finish, (network v).MTr (initial o o .pending [.start])
      [.com .controller .worker (.request o .start), .local .worker] finish ∧
      finish.store .worker .state = .state o (some (.pending,.start)) (pendingStart admitted).2 ∧
      finish.store .controller .state = .state o none .pending ∧
      ¬ ∀ r, finish.net r = .nil := by
  refine ⟨_, .stepL request_step (.stepL (compute_step (p := .pending) (old := none)
    (q := (pendingStart admitted).2) rfl (pending_start_iff.mpr ⟨admitted, rfl⟩)) .refl), rfl, rfl, ?_⟩
  intro done
  cases done .worker

end Hydra.Protocol.WorkerControl.Exchange
