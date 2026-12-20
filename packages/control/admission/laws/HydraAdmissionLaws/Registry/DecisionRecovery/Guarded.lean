module

public import HydraAdmissionLaws.Registry.DecisionRecovery
public import HydraAuthorityLaws.Execution.RequestResolution.Refinement
public import HydraFoundationProof.WP
import all HydraAdmissionLaws.Registry.DecisionRecovery
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraAuthorityLaws.Execution.RequestResolution.Refinement
import all HydraAdmission.Recoverable
import all HydraCompletionApi.Execution
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all HydraAuthority.CompletionJournal
import HydraAuthorityLaws.CompletionJournal
import all HydraAuthority.AuthorityPromotion
import all HydraAuthorityLaws.Execution.InvocationHistory
import all HydraAuthorityLaws.Execution.ConcurrentGrants

/-!
# Policy and authority in the recovered generation runner

Identify the runner's own proposal even on IO error. Adapter obligations
include authenticating the returned evidence and interpreting the actual
classifier. Callbacks can themselves perform unrelated effects.
-/

namespace Hydra.Controller.DecisionRecovery.Guarded

open Hydra.Completion Hydra.RequestResolution
open GrantRecovery (Dispatch State)
open Relation
open ConcurrentGrants InvocationHistory
open Hydra.WP Std.WP

variable {Op Worker Work E D : Type} {k : Key} {s t : World}
  {w : Dispatch Op Worker Work} {e : E} {result : Except IO.Error Authorized.ResolveResult}
  {work : Key → Dispatch Op Worker Work → IO (Option E)}

private theorem runner {execution : Execution Op Worker Work D}
    {classify : Key → Dispatch Op Worker Work → E → IO (Option D)} {d : D}
    (run : Recoverable.runDecision execution k work classify s =
      ⟨⟨.resolutionAttempted w e result, d⟩, t⟩) :
    ∃ a b c, execution.dispatch k s = .ok (some w) a ∧
      work k w a = .ok (some e) b ∧ classify k w e b = .ok (some d) c ∧
      (execution.resolve k w.claimant w.assignment d).toBaseIO c = ⟨result, t⟩ := by
  unfold Recoverable.runDecision at run
  rw [BaseIO.bind_eq] at run
  rw [step_bind] at run
  cases poll : execution.dispatch k s with
  | error => rw [poll] at run; dsimp only at run; rw [BaseIO.pure_eq] at run; cases run
  | ok seen a =>
    rw [poll] at run
    cases seen with
    | none => dsimp only at run; rw [BaseIO.pure_eq] at run; cases run
    | some dispatch =>
      dsimp only at run
      rw [step_bind] at run
      cases report : work k dispatch a with
      | error => rw [report] at run; dsimp only at run; rw [BaseIO.pure_eq] at run; cases run
      | ok evidence b =>
        rw [report] at run
        cases evidence with
        | none => dsimp only at run; rw [BaseIO.pure_eq] at run; cases run
        | some value =>
          dsimp only at run
          rw [step_bind] at run
          cases check : classify k dispatch value b with
          | error => rw [check] at run; dsimp only at run; rw [BaseIO.pure_eq] at run; cases run
          | ok answer c =>
            rw [check] at run
            cases answer with
            | none => dsimp only at run; rw [BaseIO.pure_eq] at run; cases run
            | some decision =>
              dsimp only at run
              erw [lift_pure] at run
              dsimp only at run
              rw [BaseIO.pure_eq] at run
              cases run
              exact ⟨a, b, c, rfl, report, check, rfl⟩

variable {Owner Intent Provenance Time Reference Failure : Type} [Preorder Time]

local notation "Request" => Hydra.RequestResolution.Request Owner Intent Time
local notation "Rules" => Policy Owner Intent Worker Provenance Time Reference Failure
local notation "Visit" => Invocation (Journal.Command Op Worker Work) Journal.Reply

/-- Interpretation of a callback result. Provenance, evidence of input
freshness and any witnessed start belong to this specific attempt. -/
public structure Report (Worker Provenance Time Reference Failure : Type) where
  /-- The original worker attempt cited in this callback. -/
  attempt : Attempt Worker Provenance Time
  /-- Positive evidence, a failure reason or an inconclusive observation. -/
  observed : WorkerObservation Reference Failure

local notation "Evidence" => Report Worker Provenance Time Reference Failure

/-- The observed controller call selected by invocation start. IO tokens
delimit a single call and supply no ordering between calls. -/
public structure Occurrence (Op Worker Work E : Type) where
  /-- The actual dispatch and guard interface. -/
  execution : Execution Op Worker Work
  /-- The callback supplying evidence. -/
  work : Key → Dispatch Op Worker Work → IO (Option E)
  /-- The classifier installed for this run. -/
  classify : Key → Dispatch Op Worker Work → E → IO (Option Outcome)
  /-- Controller entry. -/
  entry : World
  /-- Controller return. -/
  exit : World

/-- Attribute a guarded invocation to one classified run. The adapter
must justify the poll against this history, authenticate evidence for
the full dispatch and owner, and implement the provider policy at the
actual classifier call. An IO error supplies no definitive guard reply. -/
public def FromRunner [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]
    (log : Journal Op Worker Work) (original : Request) (policy : Rules)
    (authentic : Request → Dispatch Op Worker Work → E → Prop)
    (decode : E → Evidence) (i : Visit) (call : Occurrence Op Worker Work E) : Prop :=
  let execution := call.execution
  let work := call.work
  let classify := call.classify
  let s := call.entry
  let t := call.exit
  ∃ (provider : Request) (rules : Rules)
      (w : Dispatch Op Worker Work) (e : E) (result : Except IO.Error Authorized.ResolveResult)
      (d : Outcome),
    provider.Restricts rules original policy ∧
    i.call = .resolve original.key w.claimant w.assignment d ∧
    i.reply.map Prod.snd = result.toOption.map Journal.Reply.resolve ∧
    Recoverable.runClassified execution original.key work classify s =
      ⟨⟨.resolutionAttempted w e result, d⟩, t⟩ ∧
    (∀ a, execution.dispatch original.key s = .ok (some w) a →
      ∃ pre, pre <+: log ∧ (Journal.recover pre).pendingDispatch original.key = some w) ∧
    (∀ a b, work original.key w a = .ok (some e) b →
      authentic original w e ∧ (decode e).attempt.claimant = w.claimant ∧
        (decode e).attempt.assignment = w.assignment) ∧
    ∀ b c, classify original.key w e b = .ok (some d) c →
      (provider.propose rules (decode e).attempt (decode e).observed).map
        Evidenced.Decision.status = some d

variable {log : Journal Op Worker Work} {original : Hydra.RequestResolution.Request Owner Intent Time}
  {policy : Policy Owner Intent Worker Provenance Time Reference Failure}
  {authentic : Hydra.RequestResolution.Request Owner Intent Time → Dispatch Op Worker Work → E → Prop}
  {decode : E → Report Worker Provenance Time Reference Failure}
  {i : Invocation (Journal.Command Op Worker Work) Journal.Reply}

private theorem admitted {provider : Request} {rules : Rules}
    {a : Attempt Worker Provenance Time} {obs : WorkerObservation Reference Failure}
    (restriction : provider.Restricts rules original policy)
    (ok : provider.admits rules a obs) : original.admits policy a obs := by
  refine ⟨ok.1.trans restriction.1, ?_⟩
  have tests := restriction.2.2 a ok.1
  cases obs with
  | success ref => exact tests.1 ref ok.2.1 ok.2.2
  | failure reason => exact tests.2 reason ok.2
  | unconfirmed => exact ok.2

variable [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]

private structure RunnerWitness [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]
    (log : Journal Op Worker Work) (original : Request) (policy : Rules)
    (authentic : Request → Dispatch Op Worker Work → E → Prop)
    (decode : E → Evidence) (i : Visit) (call : Occurrence Op Worker Work E) where
  w : Dispatch Op Worker Work
  e : E
  decision : Evidenced.Decision Reference
  s : World
  result : Except IO.Error Authorized.ResolveResult
  ran : Recoverable.runClassified call.execution original.key call.work call.classify call.entry =
    ⟨⟨.resolutionAttempted w e result, decision.status⟩, call.exit⟩
  command : i.call = .resolve original.key w.claimant w.assignment decision.status
  receipt : i.reply.map Prod.snd = result.toOption.map Journal.Reply.resolve
  guard : (call.execution.resolve original.key w.claimant w.assignment decision.status).toBaseIO s =
    ⟨result, call.exit⟩
  poll : ∃ pre, pre <+: log ∧ (Journal.recover pre).pendingDispatch original.key = some w
  trusted : authentic original w e
  who : (decode e).attempt.claimant = w.claimant
  number : (decode e).attempt.assignment = w.assignment
  approved : original.admits policy (decode e).attempt (decode e).observed
  offered : (decode e).observed.proposal = some decision

private theorem proposedWitness {call : Occurrence Op Worker Work E}
    (source : FromRunner log original policy authentic decode i call) :
    Nonempty (RunnerWitness log original policy authentic decode i call) := by
  obtain ⟨provider, rules, w, e, result, d, restrict, command,
    reply, run, poll, auth, check⟩ := source
  obtain ⟨a, b, c, dispatch, report, classified, guard⟩ :=
    runner (execution := call.execution) (work := call.work) (classify := call.classify) (k := original.key) run
  obtain ⟨trusted, who, number⟩ := auth a b report
  obtain ⟨decision, selected, rfl⟩ := Option.map_eq_some_iff.mp (check b c classified)
  obtain ⟨ok, offered⟩ := (Hydra.RequestResolution.Request.propose_eq_some_iff ..).mp selected
  exact ⟨⟨w, e, decision, c, result, run, command, reply, guard, poll a dispatch,
    trusted, who, number, admitted restrict ok, offered⟩⟩

/-- Invert a classified proposal, including a failed resolution call.
Recover the original policy test, full dispatch, supplied evidence and
the actual guard invocation. This does not give the erased evidence
reference back to a reader of an ordinary outcome. -/
public theorem proposed {call : Occurrence Op Worker Work E}
    (source : FromRunner log original policy authentic decode i call) :
    ∃ (w : Dispatch Op Worker Work) (e : E) (decision : Evidenced.Decision Reference)
        (s : World)
        (result : Except IO.Error Authorized.ResolveResult),
      Recoverable.runClassified call.execution original.key call.work call.classify call.entry =
        ⟨⟨.resolutionAttempted w e result, decision.status⟩, call.exit⟩ ∧
      i.call = .resolve original.key w.claimant w.assignment decision.status ∧
      i.reply.map Prod.snd = result.toOption.map Journal.Reply.resolve ∧
      (call.execution.resolve original.key w.claimant w.assignment decision.status).toBaseIO s =
        ⟨result, call.exit⟩ ∧
      (∃ pre, pre <+: log ∧ (Journal.recover pre).pendingDispatch original.key = some w) ∧
      authentic original w e ∧ (decode e).attempt.claimant = w.claimant ∧
      (decode e).attempt.assignment = w.assignment ∧
      original.admits policy (decode e).attempt (decode e).observed ∧
      (decode e).observed.proposal = some decision := by
  obtain ⟨rw⟩ := proposedWitness source
  exact ⟨rw.w, rw.e, rw.decision, rw.s, rw.result, rw.ran, rw.command, rw.receipt,
    rw.guard, rw.poll, rw.trusted, rw.who, rw.number, rw.approved, rw.offered⟩

open Authorized.State (assignmentCount assignmentCount_le_of_steps)

private theorem same_latest {p q : GrantRecovery.State Op Worker Work}
    (steps : Relation.ReflTransGen GrantRecovery.State.Step p q)
    (same : assignmentCount p.authority k = assignmentCount q.authority k) :
    q.latest k = p.latest k := by
  induction steps with
  | refl => rfl
  | @tail before after prior step ih =>
    have le := assignmentCount_le_of_steps (GrantRecovery.State.authority_steps prior) k
    have ge := assignmentCount_le_of_steps (GrantRecovery.State.authority_steps
      (Relation.ReflTransGen.single step)) k
    have eq := Nat.le_antisymm le (ge.trans_eq same.symm)
    rw [← ih eq]
    have equal := eq.symm.trans same
    cases step with
    | reserve => rfl
    | resolve => unfold GrantRecovery.State.resolve; split <;> (try split) <;> rfl
    | grant target op req =>
      unfold GrantRecovery.State.grant at equal ⊢
      split <;> try rfl
      rename_i fresh
      simp only [fresh, Prod.map, id_eq, GrantRecovery.State.remember] at equal ⊢
      split
      · rename_i accepted
        by_cases key : k = target
        · subst target
          cases entry : before.authority k <;>
            simp [Authorized.State.assign, entry] at accepted
          rename_i current
          split at accepted
          · rename_i expected
            cases current <;>
              simp [assignmentCount, Authorized.State.assign, entry, expected, Authorized.Entry.assignment]
                at equal
          · contradiction
        · exact ite_eq_right key
      · rfl

private theorem same_dispatch {op : Op} {req : GrantRecovery.Request Worker Work}
    {n : Nat} {d : Outcome}
    (issued : ∃ pre, pre <+: log ∧ (Journal.recover pre).pendingDispatch k = some w)
    (winner : Winner log.recover k op req n d) (number : w.assignment = n) :
    w = ⟨op, req.claimant, n, req.descriptor⟩ := by
  obtain ⟨pre, ⟨post, rfl⟩, pending⟩ := issued
  have path := Journal.steps_of_append pre post
  have curr := State.pending_dispatch_authority _ _ pending
  have latest := same_latest path (k := k) (by
    simp only [assignmentCount, curr, winner.1, number, Authorized.Entry.assignment])
  have first := latest.symm.trans winner.2.1
  unfold State.pendingDispatch GrantRecovery.State.currentRecord at pending
  rw [first, curr, number] at pending
  cases stored : (Journal.recover pre).records (k, op) with
  | none => simp [stored] at pending
  | some row =>
    have same := Option.some.inj ((State.records_survive_steps path stored).symm.trans winner.2.2)
    subst row
    simp [stored] at pending
    exact pending.symm

private theorem position {order : List Visit} {op : Op} {req : GrantRecovery.Request Worker Work}
    {n : Nat} {d : Outcome} {initial : State Op Worker Work}
    (ok : Agrees completion initial order)
    (win : Winner (Journal.replayFrom initial (order.map Invocation.call)) k op req n d) :
    Winner initial k op req n d ∨
      ∃ pre i post, order = pre ++ i :: post ∧ Submitted i k req.claimant n d ∧
        (i.call.run (Journal.replayFrom initial (pre.map Invocation.call))).1 = .resolve .committed := by
  induction order generalizing initial with
  | nil => exact Or.inl win
  | cons i rest ih =>
    rcases ih ok.2 win with prior | ⟨pre, j, post, eq, submitted, first⟩
    · rcases origin_step i.call prior with old | ⟨cmd, first⟩
      · exact Or.inl old
      · exact Or.inr ⟨[], i, rest, rfl, ⟨cmd, fun r hr => (ok.1 r hr).symm.trans first⟩, first⟩
    · exact Or.inr ⟨i :: pre, j, post, by rw [eq]; rfl, submitted, first⟩

variable {calls order : List (Invocation (Journal.Command Op Worker Work) Journal.Reply)}
  {outcome : Outcome}

/-- Each possible first commitment in the explaining order must come
from the run attributed to that invocation. An earlier poll can use
only a prefix of the history preceding the command. -/
public def Attributed (order : List Visit) (original : Request) (policy : Rules)
    (authentic : Request → Dispatch Op Worker Work → E → Prop)
    (decode : E → Evidence) (runs : Nat → Occurrence Op Worker Work E) : Prop :=
  ∀ pre i post, order = pre ++ i :: post →
    ∀ who n d, Submitted i original.key who n d →
      FromRunner (pre.map Invocation.call) original policy authentic decode i (runs i.start)

variable {runs : Nat → Occurrence Op Worker Work E}

/-- A terminal observation in an explained journal has a matching
policy-admitted citation. Even a hidden first commit has its own call
position, original dispatch and evidence. A confirmation alone cannot
supply that position or the original evidence. -/
public theorem terminal
    (schedule : Schedule calls order)
    (ok : Agrees completion .empty order)
    (read : (Journal.recover (order.map Invocation.call)).authority.read original.key =
      .terminal outcome)
    (sources : Attributed order original policy authentic decode runs) :
    let history := Journal.recover (order.map Invocation.call)
    ∃ op req n, Winner history original.key op req n outcome ∧
      (∃ grant ∈ calls, grant.call = .grant original.key op req) ∧
      ∃ pre i post, order = pre ++ i :: post ∧ i ∈ calls ∧
        Submitted i original.key req.claimant n outcome ∧
        (i.call.run (Journal.recover (pre.map Invocation.call))).1 = .resolve .committed ∧
        ∃ (e : E) (decision : Evidenced.Decision Reference) (guardStart : World)
            (result : Except IO.Error Authorized.ResolveResult),
          Recoverable.runClassified (runs i.start).execution original.key (runs i.start).work
              (runs i.start).classify (runs i.start).entry =
            ⟨⟨.resolutionAttempted ⟨op, req.claimant, n, req.descriptor⟩ e result,
              outcome⟩, (runs i.start).exit⟩ ∧
          ((runs i.start).execution.resolve original.key req.claimant n outcome).toBaseIO guardStart =
            ⟨result, (runs i.start).exit⟩ ∧
          i.reply.map Prod.snd = result.toOption.map Journal.Reply.resolve ∧
          authentic original ⟨op, req.claimant, n, req.descriptor⟩ e ∧
          (decode e).attempt.claimant = req.claimant ∧ (decode e).attempt.assignment = n ∧
          original.admits policy (decode e).attempt (decode e).observed ∧
          (decode e).observed.proposal = some decision ∧ decision.status = outcome := by
  intro history
  obtain ⟨op, req, n, winner⟩ := attributed read
  have grant := (origin ⟨order, schedule, ok, rfl⟩ winner).1
  rcases position ok winner with impossible | ⟨pre, i, post, eq, submitted, commit⟩
  · cases impossible.1
  have member := schedule.occurrences.1 (show i ∈ order by simp [eq])
  obtain ⟨rw⟩ := proposedWitness (sources pre i post eq _ _ _ submitted)
  obtain ⟨_, claimant, assignment, status⟩ :=
    Journal.Command.resolve.inj (rw.command.symm.trans submitted.1)
  obtain ⟨prior, sub, pending⟩ := rw.poll
  have initial : prior <+: order.map Invocation.call := by
    rw [eq, List.map_append]
    exact sub.trans (List.prefix_append ..)
  have exactWork := same_dispatch ⟨prior, initial, pending⟩ winner assignment
  have ran := rw.ran
  have trusted := rw.trusted
  have guard := rw.guard
  rw [exactWork, status] at ran
  rw [exactWork] at trusted
  rw [claimant, assignment, status] at guard
  exact ⟨op, req, n, winner, grant, pre, i, post, eq, member, submitted, commit, rw.e, rw.decision, rw.s,
    rw.result, ran, guard, rw.receipt, trusted, rw.who.trans claimant, rw.number.trans assignment, rw.approved,
    rw.offered, status⟩

/-- After protection, every served continuation preserves the full winner.
The guarded retry still checks the winning claimant and assignment. A
terminal decision says nothing about settlement or physical quiescence. -/
public theorem retry
    {before after : AuthorityPromotion.State (Journal.Command Op Worker Work)}
    {epoch : Nat} {op : Op} {req : GrantRecovery.Request Worker Work} {n : Nat}
    (winner : Winner (Journal.recover before.protectedLog) k op req n outcome)
    (path : ReflTransGen AuthorityPromotion.State.Step before after)
    (auth : after.CanServe epoch log)
    (who : Worker) (number : Nat) (other : Outcome) :
    Winner log.recover k op req n outcome ∧
    log.recover.authority.read k = .terminal outcome ∧
    log.recover.pendingDispatch k = none ∧
    log.recover.resolve k who number other =
      (if who = req.claimant ∧ number = n then
        if other = outcome then .alreadyCommitted else .conflict
       else .stale, log.recover) := by
  have kept := survives winner path auth
  refine ⟨kept, ?_, ?_, ?_⟩
  · simp [Authorized.State.read, Authorized.State.history, History.read,
      Authorized.Entry.observe, kept.1]
  · simp [State.pendingDispatch, kept.1]
  · by_cases same : who = req.claimant ∧ number = n
    · rw [ite_eq_left same, same.1, same.2]
      exact replay kept other
    · have different : ¬(req.claimant = who ∧ n = number) := by
        rintro ⟨rfl, rfl⟩
        exact same ⟨rfl, rfl⟩
      simp [State.resolve, GrantRecovery.State.currentRecord, kept.1, kept.2.1, kept.2.2,
        same, different]

omit [DecidableEq Op] [DecidableEq Work] in
private theorem won_at {state : State Op Worker Work}
    (won : (state.resolve k w.claimant w.assignment outcome).1 = .committed) :
    (state.resolve k w.claimant w.assignment outcome).2.authority k =
      .terminal w.assignment outcome := by
  unfold State.resolve Authorized.State.resolve at won ⊢
  cases h : state.authority k <;> simp only [h] at won ⊢
  all_goals first | cases won | split_ifs at won ⊢ <;> first | exact Function.update_self .. | cases won

/-- Exercise a replacement while the first resolution is still outstanding
to the runner. Lose the reply only after observing the refused comparison. -/
public def interruptAfterCommit (store peer : RecoverableStore Op Worker Work)
    (op : Op) (request : GrantRecovery.Request Worker Work) (cause : IO.Error) :
    Execution Op Worker Work :=
  { store.execution with resolve := fun key who number decision => do
      let reply ← store.resolve key who number decision
      if let .committed := reply then
        if let .recorded .rejected ← peer.grant key op request then throw cause
      return reply }

omit [DecidableEq Op] [DecidableEq Work] in
private theorem resolve_pending {cut : State Op Worker Work}
    (pending : cut.pendingDispatch k = some w) (d : Outcome) :
    let result := cut.resolve k w.claimant w.assignment d
    result.1 = .committed ∧ ∃ req, Winner result.2 k w.operation req w.assignment d ∧
      req.claimant = w.claimant ∧ req.descriptor = w.descriptor := by
  unfold State.pendingDispatch at pending
  split at pending
  · rename_i n op row entry current
    split at pending
    · rename_i granted
      cases pending
      unfold GrantRecovery.State.currentRecord at current
      split at current
      · contradiction
      · rename_i latest
        simp at current
        obtain ⟨stored, rfl⟩ := current
        refine ⟨?_, row.request, ?_, rfl, rfl⟩ <;>
          simp [Winner, State.resolve, entry, GrantRecovery.State.currentRecord,
            latest, stored, granted, Authorized.State.resolve]
        cases row
        simp_all
    · contradiction
  · contradiction

section
set_option experimental.vcgen true

/-- In one history the original dispatch is still current at comparison.
Interpret both installed calls at the consecutive resolution and grant
transitions. The runner loses the reply while the replacement observes a
refusal. Every legal continuation preserves both answers. -/
public theorem interrupted_replacement
    {store peer : RecoverableStore Op Worker Work}
    {classify : Key → Dispatch Op Worker Work → E → IO (Option Outcome)}
    {d : Outcome} {a b c u : World} {op : Op} {request : GrantRecovery.Request Worker Work}
    {cut committed compared last : State Op Worker Work}
    (cause : IO.Error)
    (poll : store.dispatch k s = .ok (some w) a)
    (report : work k w a = .ok (some e) b)
    (accepted : classify k w e b = .ok (some d) c)
    (pending : cut.pendingDispatch k = some w)
    (resolve : store.resolve k w.claimant w.assignment d c =
      .ok (cut.resolve k w.claimant w.assignment d).1 u)
    (commit : (cut.resolve k w.claimant w.assignment d).2 = committed)
    (fresh : cut.records (k, op) = none)
    (expected : request.expected = some w.assignment)
    (replace : peer.grant k op request u = .ok (committed.grant k op request).1 t)
    (comparison : (committed.grant k op request).2 = compared)
    (suffix : ReflTransGen State.Step compared last) :
    Recoverable.runClassified (interruptAfterCommit store peer op request cause) k work classify s =
      ⟨⟨.resolutionAttempted w e (.error cause), d⟩, t⟩ ∧
    (cut.grant k op request).1 = .recorded (.granted (w.assignment + 1)) ∧
    peer.grant k op request u = .ok (.recorded .rejected) t ∧
    last.authority.read k = .terminal d ∧
    last.resolve k w.claimant w.assignment d = (.alreadyCommitted, last) ∧
    last.grant k op request = (.recorded .rejected, last) := by
  subst committed compared
  obtain ⟨first, req, winner, who, _⟩ := resolve_pending pending d
  rw [first] at resolve
  have earlier := congrArg Prod.fst (State.fresh_grant_refines _ k op request fresh)
  simp [Authorized.State.assign, State.pending_dispatch_authority _ _ pending, expected] at earlier
  have fresh : (cut.resolve k w.claimant w.assignment d).2.records (k, op) = none := by
    unfold State.resolve
    split <;> (try split) <;> exact fresh
  have refused := congrArg Prod.fst (State.fresh_grant_refines _ k op request fresh)
  have stored := State.fresh_grant_record _ k op request fresh
  simp only [winner.1, Authorized.State.assign, Option.elim_none] at refused stored
  rw [refused] at replace
  have kept := evolve (State.Step.grant _ k op request) winner
  have final : Winner last k w.operation req w.assignment d := by
    induction suffix with
    | refl => exact kept
    | tail _ step ih => exact evolve step ih
  refine ⟨?_, earlier, replace, ?_, ?_, last.replay k op request .rejected
    (State.records_survive_steps suffix stored)⟩
  · have dropped : (interruptAfterCommit store peer op request cause).resolve
        k w.claimant w.assignment d c = .error cause t := by
      have hdropped : Triple ((interruptAfterCommit store peer op request cause).resolve
          k w.claimant w.assignment d) (fun u => u = c) (fun _ _ => False)
          (fun err u => err = cause ∧ u = t) := by
        unfold interruptAfterCommit
        dsimp only
        vcgen <;> grind
      exact Triple.error_of hdropped
    have dispatched : (interruptAfterCommit store peer op request cause).dispatch k s =
        .ok (some w) a := poll
    unfold Recoverable.runClassified Recoverable.runDecision
    rw [BaseIO.bind_eq, step_bind, dispatched]
    dsimp only
    rw [step_bind, report]
    dsimp only
    rw [step_bind, accepted]
    dsimp only
    erw [lift_pure]
    rw [EIO.toBaseIO_eq_error.mpr dropped]
    dsimp only
    rw [BaseIO.pure_eq]
  · change (last.authority k).observe = _
    rw [final.1]
    rfl
  · simpa [who] using replay final d

end

/-- For the evidenced runner a first guard commitment binds the full
decision, including a success reference. An IO error can hide that
commit, so the adapter must supply the actual serialized effect. -/
public theorem evidenced [DecidableEq Reference]
    {store : EvidenceStore Op Worker Work Reference}
    {classify : Key → Dispatch Op Worker Work → E → IO (Option (Evidenced.Decision Reference))}
    {decision : Evidenced.Decision Reference}
    {provider : Request} {rules : Rules}
    {before after : Evidenced.State Op Worker Work Reference}
    (restriction : provider.Restricts rules original policy)
    (run : Recoverable.runEvidenced store original.key work classify s =
      ⟨⟨.resolutionAttempted w e result, decision⟩, t⟩)
    (cut : before.authority = log.recover)
    (poll : ∀ a, store.execution.dispatch original.key s = .ok (some w) a →
      ∃ pre, pre <+: log ∧ (Journal.recover pre).pendingDispatch original.key = some w)
    (auth : ∀ a b, work original.key w a = .ok (some e) b →
      authentic original w e ∧ (decode e).attempt.claimant = w.claimant ∧
      (decode e).attempt.assignment = w.assignment)
    (check : ∀ b c, classify original.key w e b = .ok (some decision) c →
      provider.propose rules (decode e).attempt (decode e).observed = some decision)
    (effect : ∀ c, (store.resolve original.key w.claimant w.assignment decision).toBaseIO c =
      ⟨result, t⟩ →
      before.resolve original.key w.claimant w.assignment decision = (.committed, after) ∧
      ∀ r, result = .ok r → r = .committed) :
    authentic original w e ∧
    original.admits policy (decode e).attempt (decode e).observed ∧
    original.resolve policy (decode e).attempt (decode e).observed before = (some .committed, after) ∧
    after.read original.key = .terminal decision ∧
    (∃ req, Winner after.authority original.key w.operation req w.assignment decision.status ∧
      w = ⟨w.operation, req.claimant, w.assignment, req.descriptor⟩) ∧
    (∀ r, result = .ok r → r = .committed) := by
  obtain ⟨a, b, c, dispatched, report, classified, guard⟩ :=
    runner (execution := store.execution) (work := work) (classify := classify) (k := original.key) run
  obtain ⟨trusted, claimant, number⟩ := auth a b report
  obtain ⟨ok, offered⟩ := (Hydra.RequestResolution.Request.propose_eq_some_iff ..).mp
    (check b c classified)
  have approved := admitted restriction ok
  have proposal := (original.propose_eq_some_iff policy _ _ _).mpr ⟨approved, offered⟩
  obtain ⟨committed, receipt⟩ := effect c guard
  have changed := committed
  unfold Evidenced.State.resolve at changed
  dsimp only at changed
  split at changed
  · rename_i won
    have read := (before.resolve_committed _ _ _ _ won).2
    rw [committed] at read
    refine ⟨trusted, approved, ?_, read, ?_, receipt⟩
    · simp only [Hydra.RequestResolution.Request.resolve, proposal, approved.1, claimant, number, committed]
      rfl
    let cmd : Journal.Command Op Worker Work :=
      .resolve original.key w.claimant w.assignment decision.status
    have next := before.resolve_forget original.key w.claimant w.assignment decision
    rw [committed] at next
    have terminal := won_at won
    rw [← next] at terminal
    have link : (log ++ [cmd]).recover = after.authority := by
      rw [next, cut]
      exact congrArg Prod.snd (Journal.commit_refines log cmd)
    obtain ⟨op, req, latest, row⟩ := GrantRecovery.State.recoverable_of_steps
      (Journal.steps_of_replay .empty (log ++ [cmd])) original.key w.assignment
      (by change ((log ++ [cmd]).recover.authority original.key).assignment = _
          rw [link, terminal]; rfl)
    have win : Winner (log ++ [cmd]).recover original.key op req w.assignment decision.status :=
      ⟨by rw [link]; exact terminal, latest, row⟩
    obtain ⟨pre, sub, pending⟩ := poll a dispatched
    have eq := same_dispatch ⟨pre, sub.trans (List.prefix_append ..), pending⟩ win rfl
    rw [link] at win
    cases w
    cases eq
    exact ⟨req, win, rfl⟩
  · split at changed
    · cases changed
    · rename_i lost _
      exact (lost (congrArg Prod.fst changed)).elim

/-- Two genuine polls at the same key can name different work if the
stores have diverged. A common claimant and assignment let the wrong
store commit, even when the success reference identifies the first job. -/
public theorem crossed_poll :
    let key : Key := ⟨3, 1⟩
    let initial := (Evidenced.State.empty : Evidenced.State Bool Unit Bool Bool).reserve key
    let left := (initial.grant key false ⟨(), none, false⟩).2
    let right := (initial.grant key true ⟨(), none, true⟩).2
    let job : Dispatch Bool Unit Bool := ⟨false, (), 0, false⟩
    let wrong := right.resolve key job.claimant job.assignment (.succeeded job.descriptor)
    left.authority.pendingDispatch key = some job ∧
      right.authority.pendingDispatch key = some ⟨true, (), 0, true⟩ ∧
      right.authority.records (key, job.operation) = none ∧
      wrong.1 = .committed ∧ wrong.2.read key = .terminal (.succeeded false) ∧
      (wrong.2.resolve key () 0 (.succeeded true)).1 = .conflict ∧
      (wrong.2.authority.resolve key () 0 .succeeded).1 = .alreadyCommitted := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Hydra.Controller.DecisionRecovery.Guarded
