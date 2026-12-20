module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraWorkerSession.Protocol.WorkerControl.Scoped
import Mathlib.Data.List.Chain
public import HydraSessions.EndpointSteps
public import HydraSessions.StraightLine
import all HydraWorkerSession.Protocol.WorkerControl
import all HydraAuthority.WorkerExecution

/-! A finite controller program sends commands to one worker. The worker
computes each phase observation locally from the received request and its
own previous state. Synchronous communication and the exact initial origin,
phase and verification predicate are premises. An observed transition is
not a claim about an RPC status, successful completion or transport. -/

namespace Hydra.Protocol.WorkerControl.Exchange

open Cslib Cslib.StatefulProcesses Hydra.Sessions
open Hydra.Protocol.EndpointSteps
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
public abbrev localSig : Mech.LocalSig := uniformLocalSig Cell Value
/-- Network signature for `WorkerControl.Exchange`. -/
public abbrev sig : Mech.Sig Role := uniformSig Role Cell Value
/-- The request cell in the local signature. -/
public abbrev requestVar : localSig.Var Value := uniformVar .request
/-- The state cell in the local signature. -/
public abbrev stateVar : localSig.Var Value := uniformVar .state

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

/-- Straight-line control script for a list of commands. -/
@[expose] public def steps (verified : Origin → Prop) (o : Origin) :
    List Command → List (StraightLine.Step Role sig Empty)
  | [] => []
  | c :: cs =>
    .com .controller (.val (.request o c)) .worker requestVar (by decide) ::
    .assign .worker stateVar (.call (stepRel verified) (.pair (.var requestVar) (.var stateVar))) ::
    .com .worker (.var stateVar) .controller stateVar (by decide) ::
    steps verified o cs

/-- Commands determine the global program, with the verification predicate embedded in each step. -/
@[expose] public def exchange (verified : Origin → Prop) (o : Origin) (cs : List Command) : Global :=
  StraightLine.toChoreo (steps verified o cs)

/-- Project communications between distinct roles and local assignments. -/
public abbrev project (r : Role) : Global → Option Endpoint := StraightLine.project r

/-- Each projected round uses the worker's previous observation as input. -/
@[expose] public def endpoints (verified : Origin → Prop) (o : Origin) (cs : List Command) :
    Role → Endpoint :=
  StraightLine.endpoint (steps verified o cs)

/-- Projection succeeds for every command list. -/
public theorem endpoint_projection (verified : Origin → Prop) (o : Origin) (cs : List Command) (r : Role) :
    project r (exchange verified o cs) = some (endpoints verified o cs r) :=
  StraightLine.project_toChoreo (steps verified o cs) r

/-- The only local computation interprets the existing command session. -/
@[expose] public def network : LTS Configuration Label := Cfg.lts

private theorem touches_worker (verified : Origin → Prop) (o : Origin) (cs : List Command) :
    ∀ st ∈ steps verified o cs, st.Touches .worker := by
  induction cs with
  | nil => intro _ h; cases h
  | cons c cs ih =>
    intro st h
    simp only [steps, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | h
    · exact .inr rfl
    · exact rfl
    · exact .inl rfl
    · exact ih st h

variable {verified : Origin → Prop} {o : Origin} {p q : Phase}
  {cs : List Command} {c : Command} {s : Store} {old : Option (Phase × Command)}

private def returned (o : Origin) (p : Phase) (c : Command) (q : Phase) (s : Store) : Store :=
  ((s[⟨Role.worker, requestVar⟩ := Value.request o c])[⟨Role.worker, stateVar⟩ :=
    Value.state o (some (p, c)) q])[⟨Role.controller, stateVar⟩ := Value.state o (some (p, c)) q]

private theorem stepRel_inv {owner : Origin} {v : Value}
    (h : stepRel verified (.request o c, .state owner old p) v) :
    owner = o ∧ ∃ q, Step (verified o) p c q ∧ v = .state o (some (p, c)) q := by
  cases v with
  | request => contradiction
  | state target prev q =>
    cases prev with
    | none => contradiction
    | some pair => obtain ⟨rfl, rfl, rfl, rfl, step⟩ := h; exact ⟨rfl, q, step, rfl⟩

/-- Render both messages and one local computation for each
(command, resulting phase), retaining the actual prior phase. -/
public def labels (o : Origin) (p : Phase) : List (Command × Phase) → List Label
  | [] => []
  | (c, q) :: tail =>
    .com .controller .worker (.request o c : Value) :: .local .worker ::
    .com .worker .controller (.state o (some (p, c)) q : Value) :: labels o q tail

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
       .com .worker .controller (.state o (some (p, c)) q : Value) :: events) last := by
  obtain ⟨log, rfl, rfl, rfl, ok⟩ := tail
  refine ⟨(c, q) :: log, rfl, rfl, List.getLastD_cons, List.isChain_cons_cons.mpr ⟨h, ?_⟩⟩
  exact List.isChain_cons.mpr (List.isChain_cons.mp ok)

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
    obtain ⟨finish, run, done⟩ := ih (List.isChain_cons.mpr (List.isChain_cons.mp rest))
      (s := returned o p c mid s) (old := some (p, c)) rfl (fun _ => rfl)
    have s1 : StraightLine.Step.Enabled (S := sig) (SelLabel := Empty)
        (.com .controller (.val (.request o c)) .worker requestVar (by decide)) s
        (.com .controller .worker (.request o c : Value)) _ := .com (by decide) (.val _) rfl rfl
    have s2 : StraightLine.Step.Enabled (S := sig) (SelLabel := Empty)
        (.assign .worker stateVar (.call (stepRel verified) (.pair (.var requestVar) (.var stateVar))))
        _ (.local .worker) (s[⟨.worker, requestVar⟩ := .request o c][⟨.worker, stateVar⟩ :=
          .state o (some (p, c)) mid]) :=
      .assign (.call (.pair (.var _) (.var _)) (by
        change stepRel verified (.request o c, s .worker .state) _
        rw [stored]; exact ⟨rfl, rfl, rfl, rfl, step⟩)) rfl rfl
    have s3 : StraightLine.Step.Enabled (S := sig) (SelLabel := Empty)
        (.com .worker (.var stateVar) .controller stateVar (by decide)) _
        (.com .worker .controller (.state o (some (p, c)) mid : Value)) (returned o p c mid s) :=
      .com (by decide) (.var _) rfl rfl
    refine ⟨finish, .stepL (StraightLine.head_step s1)
      (.stepL (StraightLine.head_step s2) (.stepL (StraightLine.head_step s3) run)), ?_⟩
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

private theorem round_gt_inv {owner : Origin} {events : List Label} {finalStore : Store}
    (stored : s .worker .state = .state owner old p)
    (gt : StraightLine.GlobalTrace (steps verified o (c :: cs)) s events finalStore) :
    owner = o ∧ ∃ mid tail, Step (verified o) p c mid ∧
      events = .com .controller .worker (.request o c : Value) :: .local .worker ::
        .com .worker .controller (.state o (some (p, c)) mid : Value) :: tail ∧
      StraightLine.GlobalTrace (steps verified o cs) (returned o p c mid s) tail finalStore := by
  cases gt with | cons en1 gt1 => cases gt1 with | cons en2 gt2 => cases gt2 with | cons en3 gt3 =>
    cases en1 with | com _ eval1 hl1 hs1 =>
      obtain rfl := (eval_val_iff ..).mp eval1; subst hl1 hs1
      cases en2 with | assign eval2 hl2 hs2 =>
        subst hl2 hs2
        rw [Mech.LocalSig.Expr.Eval.call_iff] at eval2
        obtain ⟨⟨_, _⟩, hpair, result⟩ := eval2
        obtain ⟨hfst, hsnd⟩ := (eval_pair_iff ..).mp hpair
        rw [eval_var_iff] at hfst hsnd; subst hfst hsnd
        change stepRel verified (.request o c, s .worker .state) _ at result
        rw [stored] at result
        obtain ⟨rfl, mid, step, hv⟩ := stepRel_inv result; subst hv
        cases en3 with | com _ eval3 hl3 hs3 =>
          rw [eval_var_iff] at eval3; subst eval3 hl3 hs3
          exact ⟨rfl, mid, _, step, rfl, gt3⟩

private theorem inverse_gt {events : List Label} {finalStore : Store}
    (stored : s .worker .state = .state o old p)
    (agreed : old ≠ none → s .controller .state = .state o old p)
    (gt : StraightLine.GlobalTrace (steps verified o cs) s events finalStore) :
    ∃ q, Trace (verified o) p cs q ∧
      (∃ prior, finalStore .worker .state = .state o prior q ∧
        (prior ≠ none → finalStore .controller .state = .state o prior q)) ∧
      reports verified o p cs events q := by
  induction cs generalizing p s old events with
  | nil => cases gt; exact ⟨p, .nil _, ⟨old, stored, agreed⟩, ⟨[], rfl, rfl, rfl, by simp⟩⟩
  | cons c cs ih =>
    obtain ⟨_, mid, _, step, rfl, gtTail⟩ := round_gt_inv stored gt
    obtain ⟨q, trace, done, obs⟩ := ih (p := mid) (old := some (p, c)) rfl (fun _ => rfl) gtTail
    exact ⟨q, .cons step trace, done, reports_cons step obs⟩

/-- The controller addresses one origin. The worker starts with its own origin. -/
@[expose] public def initial (verified : Origin → Prop) (o owner : Origin) (p : Phase) (cs : List Command) :
    Configuration :=
  ⟨endpoints verified o cs, fun _ _ => .state owner none p⟩

/-- Every legal local trace can run to completion with exactly the corresponding messages. -/
public theorem realizes (trace : Trace (verified o) p cs q) :
    ∃ events finish, network.MTr (initial verified o o p cs) events finish ∧
      completed o q finish ∧ reports verified o p cs events q := by
  obtain ⟨log, rfl, rfl, chain⟩ := trace_log trace
  obtain ⟨finish, run, done⟩ :=
    forward_log (s := fun _ _ => .state o none p) (old := none) chain rfl (fun h => (h rfl).elim)
  exact ⟨labels o p log, finish, run, done, log, rfl, rfl, rfl, chain⟩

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
    ∃ q, Trace (verified o) p cs q ∧ completed o q finish ∧ reports verified o p cs events q := by
  obtain ⟨q, trace, done, obs⟩ := inverse_gt (old := none) (s := fun _ _ => .state o none p)
    rfl (fun h => (h rfl).elim) (StraightLine.trace_complete (touches_worker verified o cs) run halt)
  exact ⟨q, trace, ⟨halt, done⟩, obs⟩

private theorem last_round_gt {events : List Label} {finalStore : Store}
    (stored : s .worker .state = .state o old p)
    (gt : StraightLine.GlobalTrace (steps verified o (c :: cs)) s events finalStore) :
    ∃ front before command after,
      events = front ++ [.com .worker .controller (.state o (some (before, command)) after : Value)] ∧
      ∀ r, finalStore r .state = .state o (some (before, command)) after := by
  induction cs generalizing p s old events c with
  | nil =>
    obtain ⟨_, mid, _, _, rfl, gtTail⟩ := round_gt_inv stored gt
    cases gtTail
    exact ⟨[.com .controller .worker (.request o c : Value), .local .worker],
      p, c, mid, rfl, by intro r; cases r <;> rfl⟩
  | cons d ds ih =>
    obtain ⟨_, mid, _, _, rfl, gtTail⟩ := round_gt_inv stored gt
    obtain ⟨front, b, cmd, a, eq, h⟩ := ih (p := mid) (old := some (p, c)) rfl gtTail
    exact ⟨.com .controller .worker (.request o c : Value) :: .local .worker ::
      .com .worker .controller (.state o (some (p, c)) mid : Value) :: front,
      b, cmd, a, by rw [eq]; rfl, h⟩

/-- After a nonempty terminating exchange, both roles retain the exact last reply. -/
public theorem last_observation {events : List Label} {finish : Configuration}
    (run : network.MTr (initial verified o o p (c :: cs)) events finish)
    (halt : ∀ r, finish.net r = .nil) :
    ∃ front before command after,
      events = front ++ [.com .worker .controller (.state o (some (before, command)) after : Value)] ∧
      ∀ r, finish.store r .state = .state o (some (before, command)) after :=
  last_round_gt (old := none) (s := fun _ _ => .state o none p) rfl
    (StraightLine.trace_complete (touches_worker verified o (c :: cs)) run halt)

/-- A different initial worker origin prevents termination of any nonempty program. -/
public theorem wrong_origin {owner : Origin} {events : List Label} {finish : Configuration}
    (different : owner ≠ o)
    (run : network.MTr (initial verified o owner p (c :: cs)) events finish) :
    ¬ ∀ r, finish.net r = .nil := fun halt =>
  different (round_gt_inv (old := none) (s := fun _ _ => .state owner none p) rfl
    (StraightLine.trace_complete (touches_worker verified o (c :: cs)) run halt)).1

/-- Individually legal worker steps cannot be joined across a missing quiescence transition. -/
public theorem discontinuity (o : Origin) :
    Step False .pending .start .active ∧ Step False .quiescent .settle .settled ∧
    ¬ ∃ events finish, network.MTr
      (initial (fun _ => False) o o .pending [.start, .settle]) events finish ∧ completed o .settled finish := by
  refine ⟨.started .pending, .released .quiescent rfl, ?_⟩
  rintro ⟨events, finish, run, halt, prior, endAt, _⟩
  obtain ⟨q, trace, ⟨_, old, eq, _⟩, _⟩ := sound run halt
  rw [endAt] at eq; cases eq
  cases trace with | stepL first rest => cases rest with | stepL last done => cases done; cases first <;> cases last

/-- Before a response, identical public labels allow distinct worker phases. -/
public theorem incomplete (o : Origin) (v : Origin → Prop) (admitted : Bool) :
    ∃ finish, network.MTr (initial v o o .pending [.start])
      [.com .controller .worker (.request o .start : Value), .local .worker] finish ∧
      finish.store .worker .state = .state o (some (.pending, .start)) (pendingStart admitted).2 ∧
      finish.store .controller .state = .state o none .pending ∧
      ¬ ∀ r, finish.net r = .nil := by
  let s0 : Store := fun _ _ => .state o none .pending
  let s1 := s0[⟨.worker, requestVar⟩ := .request o .start]
  have step1 : StraightLine.Step.Enabled (S := sig) (SelLabel := Empty)
      (.com .controller (.val (.request o .start)) .worker requestVar (by decide))
      s0 (.com .controller .worker (.request o .start : Value)) s1 := .com (by decide) (.val _) rfl rfl
  have step2 : StraightLine.Step.Enabled (S := sig) (SelLabel := Empty)
      (.assign .worker stateVar (.call (stepRel v) (.pair (.var requestVar) (.var stateVar)))) s1
      (.local .worker) (s1[⟨.worker, stateVar⟩ := .state o (some (.pending, .start)) (pendingStart admitted).2]) :=
    .assign (.call (.pair (.var _) (.var _))
      (by exact ⟨rfl, rfl, rfl, rfl, pending_start_iff.mpr ⟨admitted, rfl⟩⟩)) rfl rfl
  refine ⟨_, .stepL (StraightLine.head_step step1) (.stepL (StraightLine.head_step step2) .refl),
    rfl, rfl, fun done => by cases done .worker⟩

end Hydra.Protocol.WorkerControl.Exchange
