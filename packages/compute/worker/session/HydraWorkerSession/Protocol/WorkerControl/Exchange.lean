module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraWorkerSession.Protocol.WorkerControl.Scoped
import Mathlib.Data.List.Chain
public import HydraSessions.EndpointSteps
import all HydraWorkerSession.Protocol.WorkerControl
import all HydraAuthority.WorkerExecution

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

/-- Local signature for each participant in `WorkerControl.Exchange`. -/
public abbrev localSig : Mech.LocalSig :=
  EndpointSteps.uniformLocalSig Cell Value

/-- Network signature for `WorkerControl.Exchange`. -/
public abbrev sig : Mech.Sig Role :=
  EndpointSteps.uniformSig Role Cell Value

/-- The request cell in the local signature. -/
public abbrev requestVar : localSig.Var Value := EndpointSteps.uniformVar .request

/-- The state cell in the local signature. -/
public abbrev stateVar : localSig.Var Value := EndpointSteps.uniformVar .state

/-- Worker transition relation lifted to `Value × Value → Value → Prop`. -/
@[expose] public def stepRel (verified : Origin → Prop) : Value × Value → Value → Prop
  | (.request target c, .state owner _ p), .state echo (some (before, command)) q =>
    target = owner ∧ echo = owner ∧ before = p ∧ command = c ∧ (session (verified owner)).Tr p c q
  | _, _ => False

/-- The global language for the two roles. -/
public abbrev Global := Languages.Mech.Choreography Role sig Empty Empty
/-- Projected process for one participant. -/
public abbrev Endpoint := Process Role localSig Empty Empty
/-- Local programs with the two stores. -/
public abbrev Configuration := Cfg Role sig Empty Empty
/-- Communication or worker-local action in a synchronous trace. -/
public abbrev Label := Cfg.TrLabel.{0} Role Empty
/-- Private values of both participants. -/
public abbrev Store := sig.Store

/-- Commands determine the global program, with the verification predicate embedded in each step. -/
public def exchange (verified : Origin → Prop) (o : Origin) : List Command → Global
  | [] => .nil
  | c :: cs =>
    .pre (.com .controller (.val (.request o c)) .worker requestVar)
    (.pre (.assign .worker stateVar (.call (stepRel verified) (.pair (.var requestVar) (.var stateVar))))
    (.pre (.com .worker (.var stateVar) .controller stateVar) (exchange verified o cs)))

/-- Project communications between distinct roles and local assignments. -/
public def project (r : Role) : Global → Option Endpoint
  | .nil => some .nil
  | .pre (.com p e q x) rest => do
    if p = q then none else
      let k ← project r rest
      if r = p then pure (.pre (.sendValue q e) k)
      else if r = q then pure (.pre (.recvValue p x) k)
      else pure k
  | .pre (.assign p x e) rest => do
    let k ← project r rest
    if r = p then pure (.pre (.assign x e) k) else pure k
  | _ => none

private def sendBack (k : Role → Endpoint) : Role → Endpoint
  | .controller => .pre (.recvValue .worker stateVar) (k .controller)
  | .worker => .pre (.sendValue .controller (.var stateVar)) (k .worker)

private def execute (verified : Origin → Prop) (k : Role → Endpoint) : Role → Endpoint
  | .controller => sendBack k .controller
  | .worker =>
    .pre (.assign stateVar (.call (stepRel verified) (.pair (.var requestVar) (.var stateVar))))
      (sendBack k .worker)

/-- Each projected round uses the worker's previous observation as input. -/
public def endpoints (verified : Origin → Prop) (o : Origin) : List Command → Role → Endpoint
  | [], _ => .nil
  | c :: cs, .controller =>
    .pre (.sendValue .worker (.val (Value.request o c))) (execute verified (endpoints verified o cs) .controller)
  | _ :: cs, .worker =>
    .pre (.recvValue .controller requestVar) (execute verified (endpoints verified o cs) .worker)

/-- Projection succeeds for every command list. -/
public theorem endpoint_projection (verified : Origin → Prop) (o : Origin) (cs : List Command) (r : Role) :
    project r (exchange verified o cs) = some (endpoints verified o cs r) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases r <;> simp [exchange, project, ih, endpoints, execute, sendBack]

/-- The only local computation interprets the existing command session. -/
public def network : LTS Configuration Label :=
  Cfg.lts

variable {verified : Origin → Prop} {o : Origin} {p q : Phase}
  {cs : List Command} {c : Command} {s : Store} {old : Option (Phase × Command)}

private def received (o : Origin) (c : Command) (s : Store) : Store :=
  s[⟨Role.worker, requestVar⟩ := Value.request o c]

private def computed (o : Origin) (p : Phase) (c : Command) (q : Phase) (s : Store) : Store :=
  (received o c s)[⟨Role.worker, stateVar⟩ := Value.state o (some (p,c)) q]

private def returned (o : Origin) (p : Phase) (c : Command) (q : Phase) (s : Store) : Store :=
  (computed o p c q s)[⟨Role.controller, stateVar⟩ := Value.state o (some (p,c)) q]

private theorem request_step :
    network.Tr ⟨endpoints verified o (c :: cs), s⟩ (.com .controller .worker (.request o c : Value))
      ⟨execute verified (endpoints verified o cs), received o c s⟩ := by
  exact .com (.com .pre .pre (by funext r; cases r <;> rfl)) (.val (Value.request o c)) rfl

private theorem compute_step (stored : s .worker .state = .state o old p)
    (step : Step (verified o) p c q) :
    network.Tr ⟨execute verified (endpoints verified o cs), received o c s⟩ (.local .worker)
      ⟨sendBack (endpoints verified o cs), computed o p c q s⟩ := by
  refine .assign (.local rfl .pre (by funext r; cases r <;> rfl))
    (.call (.pair (.var requestVar) (.var stateVar)) ?_) rfl
  change stepRel verified (.request o c, s .worker .state) _
  rw [stored]
  exact ⟨rfl, rfl, rfl, rfl, step⟩

private theorem response_step :
    network.Tr ⟨sendBack (endpoints verified o cs), computed o p c q s⟩
      (.com .worker .controller (.state o (some (p,c)) q : Value))
      ⟨endpoints verified o cs, returned o p c q s⟩ := by
  exact .com (.com .pre .pre (by funext r; cases r <;> rfl)) (.var stateVar) rfl

open Hydra.Protocol.EndpointSteps

variable {l : Label} {next : Configuration}

private def isValEval {L : Mech.LocalSig.{0, 0}} : {γ : Type} → L.Expr γ → γ → Prop
  | _, .val x => fun v => v = x
  | _, _ => fun _ => True

private theorem eval_val_of {L : Mech.LocalSig.{0, 0}} {σ : L.Store} {α} {x v : α}
    (h : Mech.LocalSig.Expr.Eval σ (.val x) v) : v = x :=
  @Mech.LocalSig.Expr.Eval.rec L σ (fun {γ} e v _ => @isValEval L γ e v)
    (fun _ => rfl) (fun _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
    α (.val x) v h

private theorem only_request
    (h : network.Tr ⟨endpoints verified o (c :: cs), s⟩ l next) :
    l = .com .controller .worker (.request o c : Value) ∧
    next = ⟨execute verified (endpoints verified o cs), received o c s⟩ := by
  change Cfg.Tr _ _ _ at h
  cases l with
  | «local» => exact (no_local (by intro r _ _ a; cases r <;> cases a <;> rfl) h).elim
  | com r _ _ =>
    cases h with
    | com net ev update =>
      cases net with
      | com send recv hn =>
        cases r <;> cases send
        cases recv
        have hv := eval_val_of ev
        subst hv
        exact ⟨rfl, cfg_eq (hn.trans (by funext r; cases r <;> rfl)) update⟩
  | sel r _ _ =>
    cases h with
    | sel net _ => cases net with
      | sel send _ _ => cases r <;> cases send

private theorem only_response
    (h : network.Tr ⟨sendBack (endpoints verified o cs), computed o p c q s⟩ l next) :
    l = .com .worker .controller (.state o (some (p,c)) q : Value) ∧
    next = ⟨endpoints verified o cs, returned o p c q s⟩ := by
  change Cfg.Tr _ _ _ at h
  cases l with
  | «local» => exact (no_local (by intro r _ _ a; cases r <;> cases a <;> rfl) h).elim
  | com r _ _ =>
    cases h with
    | com net ev update =>
      cases net with
      | com send recv hn =>
        cases r <;> cases send
        cases recv
        rw [Mech.LocalSig.Expr.Eval.var_iff] at ev
        subst ev
        exact ⟨rfl, cfg_eq (hn.trans (by funext r; cases r <;> rfl)) update⟩
  | sel r _ _ =>
    cases h with
    | sel net _ => cases net with
      | sel send _ _ => cases r <;> cases send

private def isPairEval {L : Mech.LocalSig.{0, 0}} (σ : L.Store) : {γ : Type} → L.Expr γ → γ → Prop
  | _, .pair l r => fun p => l.Eval σ p.1 ∧ r.Eval σ p.2
  | _, _ => fun _ => True

private theorem eval_pair_of {L : Mech.LocalSig.{0, 0}} {σ : L.Store} {α β}
    {left : L.Expr α} {right : L.Expr β} {p : α × β}
    (h : Mech.LocalSig.Expr.Eval σ (.pair left right) p) :
    left.Eval σ p.1 ∧ right.Eval σ p.2 :=
  @Mech.LocalSig.Expr.Eval.rec L σ (fun {γ} e v _ => @isPairEval L σ γ e v)
    (fun _ => trivial) (fun _ => trivial) (fun hl hr _ _ => ⟨hl, hr⟩) (fun _ _ _ => trivial)
    (α × β) (.pair left right) p h

private theorem stepRel_inv {verified : Origin → Prop} {o owner : Origin}
    {old : Option (Phase × Command)} {p : Phase} {c : Command} {v : Value}
    (h : stepRel verified (.request o c, .state owner old p) v) :
    owner = o ∧ ∃ q, Step (verified o) p c q ∧ v = .state o (some (p, c)) q := by
  cases v with
  | request => contradiction
  | state target prev q =>
    cases prev with
    | none => contradiction
    | some pair =>
      obtain ⟨before, command⟩ := pair
      obtain ⟨rfl, rfl, rfl, rfl, step⟩ := h
      exact ⟨rfl, q, step, rfl⟩

private theorem only_compute {owner : Origin} (stored : s .worker .state = .state owner old p)
    (h : network.Tr ⟨execute verified (endpoints verified o cs), received o c s⟩ l next) :
    owner = o ∧ ∃ q, Step (verified o) p c q ∧ l = .local .worker ∧
      next = ⟨sendBack (endpoints verified o cs), computed o p c q s⟩ := by
  change Cfg.Tr _ _ _ at h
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
        rw [Mech.LocalSig.Expr.Eval.call_iff] at ev
        obtain ⟨⟨fst, snd⟩, hpair, result⟩ := ev
        obtain ⟨hfst, hsnd⟩ := eval_pair_of hpair
        rw [Mech.LocalSig.Expr.Eval.var_iff] at hfst hsnd
        subst hfst hsnd
        change stepRel verified (.request o c, s .worker .state) _ at result
        rw [stored] at result
        obtain ⟨rfl, q, step, hv⟩ := stepRel_inv result
        rw [hv] at update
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
    .com .controller .worker (.request o c : Value) :: .local .worker ::
    .com .worker .controller (.state o (some (p,c)) q : Value) :: labels o q tail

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
      (.com .controller .worker (.request o c : Value) :: .local .worker ::
       .com .worker .controller (.state o (some (p,c)) q : Value) :: events) last := by
  obtain ⟨log, rfl, rfl, rfl, ok⟩ := tail
  refine ⟨(c,q) :: log, rfl, rfl, List.getLastD_cons, List.isChain_cons_cons.mpr ⟨h, ?_⟩⟩
  exact List.isChain_cons.mpr (List.isChain_cons.mp ok)

private theorem reports_nil : reports verified o p [] [] p :=
  ⟨[], rfl, rfl, rfl, by simp⟩

/-- Both participants agree on the last observation, when there is one. -/
@[expose] public def completed (o : Origin) (q : Phase) (finish : Configuration) : Prop :=
  (∀ r, finish.net r = .nil) ∧ ∃ prior,
    finish.store .worker .state = .state o prior q ∧
    (prior ≠ none → finish.store .controller .state = .state o prior q)

private theorem forward_log {log : List (Command × Phase)}
    (chain : ((Command.observe, p) :: log).IsChain fun a b => Step (verified o) a.2 b.1 b.2)
    (stored : s .worker .state = .state o old p)
    (agreed : old ≠ none → s .controller .state = .state o old p) :
    ∃ finish, network.MTr ⟨endpoints verified o (log.map Prod.fst), s⟩ (labels o p log) finish ∧
      completed o ((log.map Prod.snd).getLastD p) finish := by
  induction log generalizing p s old with
  | nil => exact ⟨_, .refl, fun _ => rfl, _, stored, agreed⟩
  | cons entry tail ih =>
    obtain ⟨c, mid⟩ := entry
    obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp chain
    have tailChain : ((Command.observe, mid) :: tail).IsChain fun a b =>
        Step (verified o) a.2 b.1 b.2 :=
      List.isChain_cons.mpr (List.isChain_cons.mp rest)
    obtain ⟨finish, run, done⟩ :=
      ih tailChain (s := returned o p c mid s) (old := some (p, c)) rfl (fun _ => rfl)
    refine ⟨finish, .stepL request_step (.stepL (compute_step stored step) (.stepL response_step run)), ?_⟩
    simpa only [labels, List.map_cons, List.getLastD_cons] using done

private theorem trace_log (h : Trace (verified o) p cs q) :
    ∃ log : List (Command × Phase), log.map Prod.fst = cs ∧
      (log.map Prod.snd).getLastD p = q ∧
      ((Command.observe, p) :: log).IsChain fun a b => (session (verified o)).Tr a.2 b.1 b.2 := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons p c mid cs q step _ ih =>
    obtain ⟨log, rfl, rfl, ok⟩ := ih
    refine ⟨(c, mid) :: log, rfl, List.getLastD_cons, List.isChain_cons_cons.mpr ⟨step, ?_⟩⟩
    exact List.isChain_cons.mpr (List.isChain_cons.mp ok)

private theorem forward (h : Trace (verified o) p cs q)
    (stored : s .worker .state = .state o old p)
    (agreed : old ≠ none → s .controller .state = .state o old p) :
    ∃ events finish, network.MTr ⟨endpoints verified o cs, s⟩ events finish ∧
      completed o q finish ∧ reports verified o p cs events q := by
  obtain ⟨log, rfl, rfl, chain⟩ := trace_log h
  obtain ⟨finish, run, done⟩ := forward_log chain stored agreed
  exact ⟨labels o p log, finish, run, done, log, rfl, rfl, rfl, chain⟩

private theorem round_trip {owner : Origin} {events : List Label} {finish : Configuration}
    (stored : s .worker .state = .state owner old p)
    (run : network.MTr ⟨endpoints verified o (c :: cs), s⟩ events finish)
    (halt : ∀ r, finish.net r = .nil) :
    owner = o ∧ ∃ mid tail, Step (verified o) p c mid ∧
      events = .com .controller .worker (.request o c : Value) :: .local .worker ::
        .com .worker .controller (.state o (some (p,c)) mid : Value) :: tail ∧
      network.MTr ⟨endpoints verified o cs, returned o p c mid s⟩ tail finish := by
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
    (run : network.MTr ⟨endpoints verified o cs, s⟩ events finish)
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
public def initial (verified : Origin → Prop) (o owner : Origin) (p : Phase) (cs : List Command) :
    Configuration :=
  ⟨endpoints verified o cs, fun _ _ => .state owner none p⟩

/-- Every legal local trace can run to completion with exactly the corresponding messages. -/
public theorem realizes (trace : Trace (verified o) p cs q) :
    ∃ events finish, network.MTr (initial verified o o p cs) events finish ∧
      completed o q finish ∧ reports verified o p cs events q :=
  forward (s := fun _ _ => .state o none p) (old := none) trace rfl (fun h => (h rfl).elim)

/-- Every valid command-phase log can run to completion with its exact labels. -/
public theorem realizes_log {log : List (Command × Phase)}
    (verified : Origin → Prop)
    (chain : ((Command.observe, p) :: log).IsChain fun a b => Step (verified o) a.2 b.1 b.2) :
    ∃ finish, network.MTr (initial verified o o p (log.map Prod.fst)) (labels o p log) finish ∧
      completed o ((log.map Prod.snd).getLastD p) finish :=
  forward_log (s := fun _ _ => .state o none p) (old := none) chain rfl (fun h => (h rfl).elim)

/-- Empty residual programs alone suffice to recover a continuous local trace,
including both message payloads and the phase at each step. -/
public theorem sound {events : List Label} {finish : Configuration}
    (run : network.MTr (initial verified o o p cs) events finish)
    (halt : ∀ r, finish.net r = .nil) :
    ∃ q, Trace (verified o) p cs q ∧ completed o q finish ∧ reports verified o p cs events q :=
  inverse (old := none) (s := fun _ _ => .state o none p) rfl (fun h => (h rfl).elim) run halt

private theorem last_round {events : List Label} {finish : Configuration}
    (stored : s .worker .state = .state o old p)
    (run : network.MTr ⟨endpoints verified o (c :: cs), s⟩ events finish)
    (halt : ∀ r, finish.net r = .nil) :
    ∃ front before command after,
      events = front ++ [.com .worker .controller (.state o (some (before,command)) after : Value)] ∧
      ∀ r, finish.store r .state = .state o (some (before,command)) after := by
  induction cs generalizing p s old events c with
  | nil =>
    obtain ⟨_, mid, _, _, rfl, tail⟩ := round_trip stored run halt
    cases tail with
    | refl => exact ⟨[.com .controller .worker (.request o c : Value), .local .worker],
        p, c, mid, rfl, by intro r; cases r <;> rfl⟩
    | stepL extra _ => exact (no_step (fun _ => rfl) extra).elim
  | cons d ds ih =>
    obtain ⟨_, mid, _, _, rfl, tail⟩ := round_trip stored run halt
    obtain ⟨front, b, cmd, a, eq, h⟩ := ih (p := mid) (old := some (p,c)) rfl tail
    exact ⟨.com .controller .worker (.request o c : Value) :: .local .worker ::
      .com .worker .controller (.state o (some (p,c)) mid : Value) :: front,
      b, cmd, a, by rw [eq]; rfl, h⟩

/-- After a nonempty terminating exchange, both roles retain the exact last reply. -/
public theorem last_observation {events : List Label} {finish : Configuration}
    (run : network.MTr (initial verified o o p (c :: cs)) events finish)
    (halt : ∀ r, finish.net r = .nil) :
    ∃ front before command after,
      events = front ++ [.com .worker .controller (.state o (some (before,command)) after : Value)] ∧
      ∀ r, finish.store r .state = .state o (some (before,command)) after :=
  last_round (old := none) (s := fun _ _ => .state o none p) rfl run halt

/-- A different initial worker origin prevents termination of any nonempty program. -/
public theorem wrong_origin {owner : Origin} {events : List Label} {finish : Configuration}
    (different : owner ≠ o)
    (run : network.MTr (initial verified o owner p (c :: cs)) events finish) :
    ¬ ∀ r, finish.net r = .nil := fun halt =>
  different (round_trip (old := none) (s := fun _ _ => .state owner none p) rfl run halt).1

/-- Individually legal worker steps cannot be joined across a missing quiescence transition. -/
public theorem discontinuity (o : Origin) :
    Step False .pending .start .active ∧ Step False .quiescent .settle .settled ∧
    ¬ ∃ events finish, network.MTr
      (initial (fun _ => False) o o .pending [.start,.settle]) events finish ∧ completed o .settled finish := by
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
    ∃ finish, network.MTr (initial v o o .pending [.start])
      [.com .controller .worker (.request o .start : Value), .local .worker] finish ∧
      finish.store .worker .state = .state o (some (.pending,.start)) (pendingStart admitted).2 ∧
      finish.store .controller .state = .state o none .pending ∧
      ¬ ∀ r, finish.net r = .nil := by
  refine ⟨_, .stepL request_step (.stepL (compute_step (p := .pending) (old := none)
    (q := (pendingStart admitted).2) rfl (pending_start_iff.mpr ⟨admitted, rfl⟩)) .refl), rfl, rfl, ?_⟩
  intro done
  cases done .worker

end Hydra.Protocol.WorkerControl.Exchange
