module

public import HydraAdmission.Recoverable
public import HydraAuthorityLaws.Execution.ConcurrentGrants
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraCompletionLaws.Execution.Persistence
public import HydraFoundationProof.WP
import all HydraAdmission.Recoverable
import all HydraCompletionApi.Completion
import all HydraCompletionApi.Execution
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraAuthority.AuthorityPromotion
import all HydraAuthority.CompletionJournal
import all HydraAuthorityLaws.Execution.GrantRecovery
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraCompletionLaws.Execution.Persistence

/-!
# Guarded and evidenced decision recovery across promotion

The protected journal records commands only. The provider must place an
authoritative terminal read at the interpreted cut and protect that cut
even if the first commit went unanswered. Invocations and returned values
are independent evidence, reconciled with decoded SQLite or PostgreSQL
transactions at one generation.
-/

namespace Hydra.Controller.DecisionRecovery

section
open Hydra.Completion
open GrantRecovery (State Request)
open Hydra.InvocationHistory (Explains completion)
open ConcurrentGrants (Invocation Agrees)
open Hydra.WP Std.WP

variable {Op Worker Work : Type} {s s' : State Op Worker Work} {k : Key}
  {n : Nat} {d : Outcome} {op : Op} {req : Request Worker Work}

/-- The winning assignment and the original grant that identifies its claimant. -/
@[expose] public def Winner (s : State Op Worker Work) (k : Key) (op : Op)
    (req : Request Worker Work) (n : Nat) (d : Outcome) : Prop :=
  s.authority k = .terminal n d ∧ s.latest k = some op ∧
    s.records (k, op) = some ⟨req, .granted n⟩

variable [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]

private theorem evolve (step : State.Step s s') (win : Winner s k op req n d) :
    Winner s' k op req n d := by
  obtain ⟨terminal, latest, record⟩ := win
  refine ⟨?_, ?_, State.records_survive_steps (.single step) record⟩
  · cases step with
    | reserve key =>
      by_cases eq : k = key
      · subst key; simp [State.reserve, Authorized.State.reserve, terminal]
      · unfold State.reserve Authorized.State.reserve; split <;> simp [eq, terminal]
    | grant key _ r =>
      unfold State.grant; split <;> [skip; exact terminal]
      change (s.authority.assign key r.expected).2 k = _
      rw [GrantRecovery.State.authority_assign_entry]
      by_cases eq : k = key
      · subst key; simp [Authorized.State.assign, terminal]
      · simp [eq, terminal]
    | resolve key _ a o =>
      unfold State.resolve; split <;> [exact terminal; split <;> [skip; exact terminal]]
      change (s.authority.resolve key a o).2 k = _
      unfold Authorized.State.resolve
      split <;> first | exact terminal | (split <;> grind)
  · cases step with
    | reserve => exact latest
    | resolve => unfold State.resolve; split <;> [exact latest; (split <;> exact latest)]
    | grant key _ r =>
      unfold State.grant; split <;> [skip; exact latest]
      by_cases eq : k = key
      · subst key; simp [GrantRecovery.State.remember, Authorized.State.assign, terminal, latest]
      · simp [GrantRecovery.State.remember, ite_apply, eq, latest]

private theorem evolve_steps {s t : State Op Worker Work}
    (steps : Relation.ReflTransGen State.Step s t) (win : Winner s k op req n d) :
    Winner t k op req n d := by
  induction steps with
  | refl => exact win
  | tail _ step ih => exact evolve step ih

private theorem origin_step (cmd : Journal.Command Op Worker Work)
    (win : Winner (cmd.run s).2 k op req n d) :
    Winner s k op req n d ∨
      cmd = .resolve k req.claimant n d ∧ (cmd.run s).1 = .resolve .committed := by
  cases cmd with
  | reserve key =>
    left; unfold Winner at win
    change (s.authority.reserve key) k = _ ∧ s.latest k = _ ∧ s.records (k, op) = _ at win
    unfold Authorized.State.reserve at win
    by_cases eq : k = key
    · subst key; cases h : s.authority k <;> simp [h] at win; obtain ⟨⟨rfl, rfl⟩, tail⟩ := win; exact ⟨h, tail⟩
    · cases h : s.authority key <;> simpa [Winner, h, eq] using win
  | grant key id r =>
    left; simp only [Winner, Journal.Command.run, State.grant] at win
    split at win <;> [skip; exact win]
    simp only [Prod.map, id_eq, GrantRecovery.State.remember] at win
    rw [GrantRecovery.State.authority_assign_entry] at win
    by_cases eq : k = key
    · subst key; cases ha : (s.authority.assign k r.expected).1 with
      | some a => simp [ha] at win
      | none =>
        by_cases same : op = id <;> [subst id; skip] <;>
          simp_all [Winner, Semantics.WithReceipts.updateKey]
    · simpa [Winner, ite_apply, Semantics.WithReceipts.updateKey, eq] using win
  | resolve key worker a o =>
    simp only [Winner, Journal.Command.run, State.resolve, Prod.map, id_eq] at win ⊢
    split at win <;> [exact .inl win; split at win <;> [skip; exact .inl win]]
    rename_i allowed; unfold Authorized.State.resolve at win
    split at win <;> [exact .inl win; split at win <;> [skip; exact .inl win]; (split at win <;> exact .inl win)]
    by_cases eq : k = key
    · subst key; simp at win; obtain ⟨⟨rfl, rfl⟩, latest, record⟩ := win
      have copy := allowed; simp [GrantRecovery.State.currentRecord, latest, record] at copy
      right; simp [Authorized.State.resolve, *]
    · exact .inl (by simpa [eq] using win)

/-- An invocation matching the winning proposal with a first-commit
receipt or no reply. Identical retries need not be distinguishable. -/
@[expose] public def Submitted (i : Invocation (Journal.Command Op Worker Work) Journal.Reply)
    (k : Key) (worker : Worker) (n : Nat) (d : Outcome) : Prop :=
  i.call = .resolve k worker n d ∧ ∀ r ∈ i.reply, r.2 = .resolve .committed

private theorem origin_position
    {order : List (Invocation (Journal.Command Op Worker Work) Journal.Reply)}
    {initial : State Op Worker Work} (ok : Agrees completion initial order)
    (win : Winner (Journal.replayFrom initial (order.map Invocation.call)) k op req n d) :
    Winner initial k op req n d ∨
      ∃ pre i post, order = pre ++ i :: post ∧ Submitted i k req.claimant n d ∧
        (i.call.run (Journal.replayFrom initial (pre.map Invocation.call))).1 = .resolve .committed := by
  induction order generalizing initial with
  | nil => exact .inl win
  | cons i rest ih =>
    rcases ih ok.2 win with prior | ⟨pre, j, post, eq, submitted, first⟩
    · rcases origin_step i.call prior with old | ⟨cmd, first⟩
      · exact .inl old
      · exact .inr ⟨[], i, rest, rfl, ⟨cmd, fun r hr => (ok.1 r hr).symm.trans first⟩, first⟩
    · exact .inr ⟨i :: pre, j, post, by rw [eq]; rfl, submitted, first⟩

variable {calls : List (Invocation (Journal.Command Op Worker Work) Journal.Reply)}
  {log : Journal Op Worker Work}

/-- The assigned decision requires an actual grant and a guarded proposal
matching its claimant. Acknowledgement of the grant or decision is optional. -/
public theorem origin (h : Explains completion .empty calls log) (win : Winner log.recover k op req n d) :
    (∃ g ∈ calls, g.call = .grant k op req) ∧ ∃ i ∈ calls, Submitted i k req.claimant n d := by
  refine ⟨InvocationHistory.receipt_invoked h (State.lookupGrantReceipt_recorded _ _ _ _ _ win.2.2), ?_⟩
  obtain ⟨order, sch, ok, rfl⟩ := h
  rcases origin_position ok win with bad | ⟨_, i, _, eq, actual, _⟩
  · cases bad.1
  · exact ⟨i, sch.occurrences.1 (eq ▸ by simp), actual⟩

/-- The protected read may hide the assignment. The protected state
still identifies the operation, exact request and winning assignment. -/
public theorem attributed (observed : log.recover.authority.read k = .terminal d) :
    ∃ op req n, Winner log.recover k op req n d := by
  change (log.recover.authority k).observe = _ at observed
  cases h : log.recover.authority k with
  | unknown | pending => simp [h, Authorized.Entry.observe] at observed
  | terminal a o =>
    simp [h, Authorized.Entry.observe] at observed; subst o
    obtain ⟨op, req, latest, record⟩ := GrantRecovery.State.recoverable_of_steps
      (Journal.steps_of_replay .empty log) k a (by change (log.recover.authority k).assignment = _; rw [h]; rfl)
    exact ⟨op, req, a, h, latest, record⟩

variable {before after : AuthorityPromotion.State (Journal.Command Op Worker Work)}
  {epoch : Nat} {served : Journal Op Worker Work}

/-- Once the exposed decision is protected, an arbitrary suffix cannot
change its assignment, claimant or grant. No suffix provenance follows. -/
public theorem survives (win : Winner (Journal.recover before.protectedLog) k op req n d)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    (available : after.CanServe epoch served) : Winner served.recover k op req n d := by
  obtain ⟨tail, rfl⟩ := AuthorityPromotion.State.served_prefix_of_steps steps available
  exact evolve_steps (Journal.steps_of_append before.protectedLog tail) win

omit [DecidableEq Op] [DecidableEq Work] in
/-- An exact retry on the winning assignment recovers its receipt.
Changing the outcome instead reports conflict. Neither changes the state. -/
public theorem replay (win : Winner s k op req n d) (attempt : Outcome) :
    s.resolve k req.claimant n attempt = (if attempt = d then .alreadyCommitted else .conflict, s) := by
  obtain ⟨terminal, latest, record⟩ := win
  simp [State.resolve, terminal, GrantRecovery.State.currentRecord, latest, record,
    Authorized.State.resolve_recorded _ _ _ _ _ terminal]

variable {a : RecoverableStore Op Worker Work} {t u : World}

private theorem step_bind {α β γ : Type} (action : IO (Option α)) (onError : IO.Error → β) (onNone : β)
    (k : α → ExceptT β BaseIO γ) (s : World) :
    (Recoverable.step action onError onNone >>= k).run s = match action s with
      | .error cause t => ⟨.error (onError cause), t⟩ | .ok none t => ⟨.error onNone, t⟩
      | .ok (some value) t => (k value).run t := by
  rw [ExceptT.run_bind]; unfold Recoverable.step; rw [ExceptT.run_mk, BaseIO.bind_eq, BaseIO.bind_eq]
  cases ha : action s with
  | error _ _ => simp [EIO.toBaseIO_eq_error.mpr ha, BaseIO.pure_eq]
  | ok opt _ => cases opt <;> simp [EIO.toBaseIO_eq_ok.mpr ha, BaseIO.pure_eq]

omit [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work] in
private theorem lift_pure {α β γ : Type} (x : BaseIO α) (f : α → γ) (s : World) :
    (ExceptT.run (m := BaseIO) (ε := β) (do let a ← liftM (m := BaseIO) x; return f a)) s =
      ⟨.ok (f (x s).val), (x s).state⟩ := by
  change (ExceptT.run (m := BaseIO) (ε := β) (ExceptT.lift x >>= fun a => pure (f a))) s = _
  rw [ExceptT.run_bind, ExceptT.run_lift]
  simp only [ExceptT.run_pure, map_eq_pure_bind, BaseIO.bind_eq, BaseIO.pure_eq]

/-- A confirmed poll in a protected serving view ends the actual controller
attempt at the poll boundary, independently of the worker and policy. -/
public theorem quiet {Evidence : Type} (win : Winner served.recover k op req n d)
    (poll : a.dispatch k t = .ok (served.recover.pendingDispatch k) u)
    (work : Key → GrantRecovery.Dispatch Op Worker Work → IO (Option Evidence))
    (policy : Key → GrantRecovery.Dispatch Op Worker Work → Evidence → IO (Option Outcome)) :
    Recoverable.runClassified a.execution k work policy t = ⟨⟨.noDispatch, ()⟩, u⟩ := by
  have no : served.recover.pendingDispatch k = none := by simp [State.pendingDispatch, win.1]
  rw [no] at poll; simp only [Recoverable.runClassified, Recoverable.runDecision, RecoverableStore.execution]
  rw [BaseIO.bind_eq, step_bind, poll]; dsimp only; rw [BaseIO.pure_eq]

/-- The provider interprets this successful call at one authorized cut.
Each port call can have a different cut, epoch and IO boundaries. -/
@[expose] public def Returned {α : Type} (before : AuthorityPromotion.State (Journal.Command Op Worker Work))
    (invoke : IO α) (observe : State Op Worker Work → α) (t u : World) : Prop :=
  ∃ after epoch served, Relation.ReflTransGen AuthorityPromotion.State.Step before after ∧
    after.CanServe epoch served ∧ invoke t = .ok (observe (Journal.recover served)) u

/-- An interpreted authoritative read exposed a terminal decision at
the protected prefix. The exact grant and guarded proposal came from
the old history, even when the winning proposal went unanswered. Each
successful successor operation is interpreted separately. The only
provenance claimed here is for the protected decision. -/
public theorem recovery (allowed : before.CanServe epoch log) (h : Explains completion .empty calls log)
    (observed : log.recover.authority.read k = .terminal d) (store : RecoverableStore Op Worker Work) :
    let protectedState := before.protect epoch log allowed
    ∃ op req n, (∃ g ∈ calls, g.call = .grant k op req) ∧ (∃ i ∈ calls, Submitted i k req.claimant n d) ∧
      (∀ t u, Returned protectedState (store.read k) (·.authority.read k) t u →
        store.read k t = .ok (.terminal d) u) ∧
      (∀ attempt t u, Returned protectedState (store.resolve k req.claimant n attempt)
          (fun s => (s.resolve k req.claimant n attempt).1) t u →
        store.resolve k req.claimant n attempt t =
          .ok (if attempt = d then .alreadyCommitted else .conflict) u) ∧
      (∀ (Evidence : Type) (work : Key → GrantRecovery.Dispatch Op Worker Work → IO (Option Evidence))
          (policy : Key → GrantRecovery.Dispatch Op Worker Work → Evidence → IO (Option Outcome))
          t u, Returned protectedState (store.dispatch k) (·.pendingDispatch k) t u →
        Recoverable.runClassified store.execution k work policy t = ⟨⟨.noDispatch, ()⟩, u⟩) := by
  intro protectedState
  obtain ⟨op, req, n, win⟩ := attributed observed
  obtain ⟨grant, commit⟩ := origin h win
  change Winner (Journal.recover protectedState.protectedLog) k op req n d at win
  refine ⟨op, req, n, grant, commit, ?_, ?_, ?_⟩
  · rintro t u ⟨_, _, srv, path, available, ok⟩
    have terminal := (survives win path available).1
    change store.read k t = .ok ((Journal.recover srv).authority k).observe u at ok
    rw [terminal] at ok; exact ok
  · rintro attempt t u ⟨_, _, _, path, available, ok⟩
    dsimp only at ok; rw [replay (survives win path available) attempt] at ok; exact ok
  · rintro Evidence work policy t u ⟨_, _, _, path, available, ok⟩
    exact quiet (survives win path available) ok work policy

/-- The protected prefix can be genuine while a promoted suffix has
an uninvoked decision. The old decision remains visible. -/
public theorem invented_suffix :
    let key : Key := ⟨0, 0⟩; let other : Key := ⟨0, 1⟩
    let finish := fun k => ([.reserve k, .grant k () ⟨(), none, ()⟩,
      .resolve k () 0 .succeeded] : Journal Unit Unit Unit)
    let old : Journal Unit Unit Unit := finish key; let next : Journal Unit Unit Unit := old ++ finish other
    let first : AuthorityPromotion.State _ := ⟨⟨1, old⟩, old, List.prefix_rfl⟩
    let second : AuthorityPromotion.State _ := ⟨⟨2, next⟩, old, List.prefix_append _ _⟩
    ∃ calls, Explains completion .empty calls old ∧ first.Step second ∧ second.CanServe 2 next ∧
      old.recover.authority.read key = .terminal .succeeded ∧
      next.recover.authority.read key = .terminal .succeeded ∧
      next.recover.authority.read other = .terminal .succeeded ∧
      (∀ i ∈ calls, ∀ w n, i.call ≠ .resolve other w n .succeeded) ∧
      ¬ Explains completion .empty calls next := by
  intro key other finish old next first second
  let events : List (Invocation (Journal.Command Unit Unit Unit) Journal.Reply) :=
    [⟨0, .reserve key, some (1, .reserved)⟩, ⟨2, .grant key () ⟨(), none, ()⟩, some (3, .grant (.recorded (.granted 0)))⟩,
     ⟨4, .resolve key () 0 .succeeded, none⟩]
  refine ⟨events, ⟨events, ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩, ?_, rfl⟩,
    .promote first ⟨2, next⟩ ⟨by decide, second.covers⟩, ⟨rfl, second.covers, List.prefix_rfl⟩,
    rfl, rfl, rfl, ?_, fun fabricated => ?_⟩
  all_goals try solve | simp [events, key, other] | (simp [events, Agrees]; exact ⟨rfl, rfl⟩)
  have count := fabricated.bounds.2.length_le; simp [next, old, finish, events] at count

/-- With only the reservation protected, even a successor with a complete
explanation from the same calls and the same terminal assignment cannot
identify the former winning operation. Neither grant nor resolution was
acknowledged. The former terminal entry was never exposed as protected. -/
public theorem unprotected_winner_ambiguous :
    let key : Key := ⟨0, 0⟩; let request : Request Unit Unit := ⟨(), none, ()⟩
    ∃ (calls : List (Invocation (Journal.Command Bool Unit Unit) Journal.Reply))
      (next : Journal Bool Unit Unit) (second : AuthorityPromotion.State (Journal.Command Bool Unit Unit)),
      (calls.filter (·.reply.isSome)).map Invocation.call = [.reserve key] ∧
      second.CanServe 2 next ∧ Explains completion .empty calls next ∧
      Winner next.recover key false request 0 .succeeded ∧
      ∀ op : Bool, ∃ old : Journal Bool Unit Unit,
        Explains completion .empty calls old ∧ Winner old.recover key op request 0 .succeeded ∧
        old.recover.records (key, !op) = some ⟨request, .rejected⟩ ∧
        ∃ first : AuthorityPromotion.State (Journal.Command Bool Unit Unit),
          first.writer.observation = old ∧ first.protectedLog = [.reserve key] ∧
          first.writer.epoch = 1 ∧ first.Step second := by
  intro key request
  let reserve : Invocation (Journal.Command Bool Unit Unit) Journal.Reply := ⟨0, .reserve key, some (1, .reserved)⟩
  let grant := fun op : Bool => (⟨if op then 3 else 2, .grant key op request, none⟩ :
    Invocation (Journal.Command Bool Unit Unit) Journal.Reply)
  let finish : Invocation (Journal.Command Bool Unit Unit) Journal.Reply := ⟨4, .resolve key () 0 .succeeded, none⟩
  let order := fun op : Bool => [reserve, grant op, grant (!op), finish]
  let calls := order false
  let journal : Bool → Journal Bool Unit Unit := fun op => (order op).map Invocation.call
  have explains (op : Bool) : Explains completion .empty calls (journal op) := by
    refine ⟨order op, ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩, ?_, rfl⟩
    all_goals simp [calls, order, reserve, grant, finish, Agrees]
    · cases op <;> [exact List.Perm.refl _; exact .swap _ _ _]
    · rfl
  let second : AuthorityPromotion.State _ := ⟨⟨2, journal false⟩, [.reserve key],
    ⟨[.grant key false request, .grant key true request, .resolve key () 0 .succeeded], rfl⟩⟩
  refine ⟨calls, journal false, second, rfl, ⟨rfl, second.covers, List.prefix_rfl⟩,
    explains false, ⟨rfl, rfl, rfl⟩, fun op => ?_⟩
  let first : AuthorityPromotion.State _ := ⟨⟨1, journal op⟩, [.reserve key],
    ⟨[.grant key op request, .grant key (!op) request, .resolve key () 0 .succeeded], rfl⟩⟩
  exact ⟨journal op, explains op, by cases op <;> exact ⟨rfl, rfl, rfl⟩, by cases op <;> rfl,
    first, rfl, rfl, rfl, .promote first second.writer ⟨Nat.lt_succ_self 1, second.covers⟩⟩

end

namespace Guarded

section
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
  simp only [BaseIO.bind_eq, step_bind] at run
  rcases h1 : execution.dispatch k s with ⟨_ | dispatch, a⟩ | _ <;>
    [simp [h1, BaseIO.pure_eq] at run; simp only [h1] at run; simp [h1, BaseIO.pure_eq] at run]
  rcases h2 : work k dispatch a with ⟨_ | value, b⟩ | _ <;>
    [simp [h2, BaseIO.pure_eq] at run; simp only [h2] at run; simp [h2, BaseIO.pure_eq] at run]
  rcases h3 : classify k dispatch value b with ⟨_ | decision, c⟩ | _ <;>
    [simp [h3, BaseIO.pure_eq] at run; simp only [h3] at run; simp [h3, BaseIO.pure_eq] at run]
  erw [lift_pure] at run; simp only [BaseIO.pure_eq] at run; cases run
  exact ⟨a, b, c, rfl, h2, h3, rfl⟩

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
  ∃ (provider : Request) (rules : Rules) (w : Dispatch Op Worker Work) (e : E)
      (result : Except IO.Error Authorized.ResolveResult) (d : Outcome),
    provider.Restricts rules original policy ∧ i.call = .resolve original.key w.claimant w.assignment d ∧
    i.reply.map Prod.snd = result.toOption.map Journal.Reply.resolve ∧
    Recoverable.runClassified call.execution original.key call.work call.classify call.entry =
      ⟨⟨.resolutionAttempted w e result, d⟩, call.exit⟩ ∧
    (∀ a, call.execution.dispatch original.key call.entry = .ok (some w) a →
      ∃ pre, pre <+: log ∧ (Journal.recover pre).pendingDispatch original.key = some w) ∧
    (∀ a b, call.work original.key w a = .ok (some e) b →
      authentic original w e ∧ (decode e).attempt.claimant = w.claimant ∧ (decode e).attempt.assignment = w.assignment) ∧
    ∀ b c, call.classify original.key w e b = .ok (some d) c →
      (provider.propose rules (decode e).attempt (decode e).observed).map Evidenced.Decision.status = some d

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

/-- Invert a classified proposal, including a failed resolution call.
Recover the original policy test, full dispatch, supplied evidence and
the actual guard invocation. This does not give the erased evidence
reference back to a reader of an ordinary outcome. -/
public theorem proposed {call : Occurrence Op Worker Work E}
    (source : FromRunner log original policy authentic decode i call) :
    ∃ (w : Dispatch Op Worker Work) (e : E) (decision : Evidenced.Decision Reference)
        (s : World) (result : Except IO.Error Authorized.ResolveResult),
      Recoverable.runClassified call.execution original.key call.work call.classify call.entry =
        ⟨⟨.resolutionAttempted w e result, decision.status⟩, call.exit⟩ ∧
      i.call = .resolve original.key w.claimant w.assignment decision.status ∧
      i.reply.map Prod.snd = result.toOption.map Journal.Reply.resolve ∧
      (call.execution.resolve original.key w.claimant w.assignment decision.status).toBaseIO s = ⟨result, call.exit⟩ ∧
      (∃ pre, pre <+: log ∧ (Journal.recover pre).pendingDispatch original.key = some w) ∧
      authentic original w e ∧ (decode e).attempt.claimant = w.claimant ∧
      (decode e).attempt.assignment = w.assignment ∧
      original.admits policy (decode e).attempt (decode e).observed ∧ (decode e).observed.proposal = some decision := by
  obtain ⟨provider, rules, w, e, result, d, restrict, command, reply, run, poll, auth, check⟩ := source
  obtain ⟨a, b, c, dispatch, report, classified, guard⟩ :=
    runner (execution := call.execution) (work := call.work) (classify := call.classify) (k := original.key) run
  obtain ⟨trusted, who, number⟩ := auth a b report
  obtain ⟨decision, selected, rfl⟩ := Option.map_eq_some_iff.mp (check b c classified)
  obtain ⟨ok, offered⟩ := (Hydra.RequestResolution.Request.propose_eq_some_iff ..).mp selected
  exact ⟨w, e, decision, c, result, run, command, reply, guard, poll a dispatch,
    trusted, who, number, admitted restrict ok, offered⟩

open Authorized.State (assignmentCount assignmentCount_le_of_steps)

private theorem same_latest {p q : GrantRecovery.State Op Worker Work}
    (steps : ReflTransGen GrantRecovery.State.Step p q)
    (same : assignmentCount p.authority k = assignmentCount q.authority k) :
    q.latest k = p.latest k := by
  induction steps with
  | refl => rfl
  | @tail before after prior step ih =>
    have eq := Nat.le_antisymm
      (assignmentCount_le_of_steps (GrantRecovery.State.authority_steps prior) k)
      ((assignmentCount_le_of_steps (GrantRecovery.State.authority_steps (.single step)) k).trans_eq same.symm)
    rw [← ih eq]; have equal := eq.symm.trans same
    cases step with
    | reserve => rfl
    | resolve => unfold GrantRecovery.State.resolve; split <;> (try split) <;> rfl
    | grant target op req =>
      unfold GrantRecovery.State.grant at equal ⊢; split <;> try rfl
      rename_i fresh; simp only [fresh, Prod.map, id_eq, GrantRecovery.State.remember] at equal ⊢
      split <;> try rfl
      rename_i accepted; by_cases key : k = target <;> [subst target; exact ite_eq_right key]
      cases entry : before.authority k <;> simp [Authorized.State.assign, entry] at accepted
      rename_i current; split at accepted <;> [skip; contradiction]
      rename_i expected; cases current <;> simp [assignmentCount, Authorized.State.assign, entry, expected, Authorized.Entry.assignment] at equal

private theorem same_dispatch {op : Op} {req : GrantRecovery.Request Worker Work} {n : Nat} {d : Outcome}
    (issued : ∃ pre, pre <+: log ∧ (Journal.recover pre).pendingDispatch k = some w)
    (winner : Winner log.recover k op req n d) (number : w.assignment = n) :
    w = ⟨op, req.claimant, n, req.descriptor⟩ := by
  obtain ⟨pre, ⟨post, rfl⟩, pending⟩ := issued
  have path := Journal.steps_of_append pre post
  have curr := State.pending_dispatch_authority _ _ pending
  have latest := same_latest path (k := k) (by simp only [assignmentCount, curr, winner.1, number, Authorized.Entry.assignment])
  unfold State.pendingDispatch GrantRecovery.State.currentRecord at pending
  rw [latest.symm.trans winner.2.1, curr, number] at pending
  cases stored : (Journal.recover pre).records (k, op) with
  | none => simp [stored] at pending
  | some row =>
    have same := Option.some.inj ((State.records_survive_steps path stored).symm.trans winner.2.2)
    subst row; simp [stored] at pending; exact pending.symm

variable {calls order : List (Invocation (Journal.Command Op Worker Work) Journal.Reply)} {outcome : Outcome}

/-- Each possible first commitment in the explaining order must come
from the run attributed to that invocation. An earlier poll can use
only a prefix of the history preceding the command. -/
public def Attributed (order : List Visit) (original : Request) (policy : Rules)
    (authentic : Request → Dispatch Op Worker Work → E → Prop)
    (decode : E → Evidence) (runs : Nat → Occurrence Op Worker Work E) : Prop :=
  ∀ pre i post, order = pre ++ i :: post → ∀ who n d, Submitted i original.key who n d →
    FromRunner (pre.map Invocation.call) original policy authentic decode i (runs i.start)

variable {runs : Nat → Occurrence Op Worker Work E}

/-- A terminal observation in an explained journal has a matching
policy-admitted citation. Even a hidden first commit has its own call
position, original dispatch and evidence. A confirmation alone cannot
supply that position or the original evidence. -/
public theorem terminal (schedule : Schedule calls order) (ok : Agrees completion .empty order)
    (read : (Journal.recover (order.map Invocation.call)).authority.read original.key = .terminal outcome)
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
  rcases origin_position ok winner with impossible | ⟨pre, i, post, eq, submitted, commit⟩
  · cases impossible.1
  have member := schedule.occurrences.1 (show i ∈ order by simp [eq])
  obtain ⟨w, e, decision, s, result, ran, command, receipt, guard, poll, trusted, who, number,
    approved, offered⟩ := proposed (sources pre i post eq _ _ _ submitted)
  obtain ⟨_, claimant, assignment, status⟩ := Journal.Command.resolve.inj (command.symm.trans submitted.1)
  obtain ⟨prior, sub, pending⟩ := poll
  have initial : prior <+: order.map Invocation.call := by rw [eq, List.map_append]; exact sub.trans (List.prefix_append ..)
  have exactWork := same_dispatch ⟨prior, initial, pending⟩ winner assignment
  rw [exactWork, status] at ran; rw [exactWork] at trusted; rw [claimant, assignment, status] at guard
  exact ⟨op, req, n, winner, grant, pre, i, post, eq, member, submitted, commit, e, decision, s,
    result, ran, guard, receipt, trusted, who.trans claimant, number.trans assignment, approved, offered, status⟩

/-- After protection, every served continuation preserves the full winner.
The guarded retry still checks the winning claimant and assignment. A
terminal decision says nothing about settlement or physical quiescence. -/
public theorem retry {before after : AuthorityPromotion.State (Journal.Command Op Worker Work)}
    {epoch : Nat} {op : Op} {req : GrantRecovery.Request Worker Work} {n : Nat}
    (winner : Winner (Journal.recover before.protectedLog) k op req n outcome)
    (path : ReflTransGen AuthorityPromotion.State.Step before after)
    (auth : after.CanServe epoch log) (who : Worker) (number : Nat) (other : Outcome) :
    Winner log.recover k op req n outcome ∧ log.recover.authority.read k = .terminal outcome ∧
    log.recover.pendingDispatch k = none ∧ log.recover.resolve k who number other =
      (if who = req.claimant ∧ number = n then
        if other = outcome then .alreadyCommitted else .conflict
       else .stale, log.recover) := by
  have kept := survives winner path auth
  refine ⟨kept, by simp [Authorized.State.read, Authorized.State.history, History.read,
      Authorized.Entry.observe, kept.1], by simp [State.pendingDispatch, kept.1], ?_⟩
  by_cases same : who = req.claimant ∧ number = n
  · rw [ite_eq_left same, same.1, same.2]; exact replay kept other
  · have different : ¬(req.claimant = who ∧ n = number) := fun ⟨h1, h2⟩ => same ⟨h1.symm, h2.symm⟩
    simp [State.resolve, GrantRecovery.State.currentRecord, kept.1, kept.2.1, kept.2.2, same, different]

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
  unfold State.pendingDispatch GrantRecovery.State.currentRecord at pending
  rcases ha : cut.authority k with _ | ⟨_ | n⟩ | _ <;> simp [ha] at pending
  rcases hl : cut.latest k with _ | op <;> simp [hl] at pending
  rcases hr : cut.records (k, op) with _ | row <;> simp [hr] at pending
  rcases pending with ⟨granted, rfl⟩
  refine ⟨?_, row.request, ?_, rfl, rfl⟩ <;>
    simp [Winner, State.resolve, GrantRecovery.State.currentRecord, ha, hl, hr, granted, Authorized.State.resolve]
  cases row; simp_all

/-- In one history the original dispatch is still current at comparison.
Interpret both installed calls at the consecutive resolution and grant
transitions. The runner loses the reply while the replacement observes a
refusal. Every legal continuation preserves both answers. -/
public theorem interrupted_replacement {store peer : RecoverableStore Op Worker Work}
    {classify : Key → Dispatch Op Worker Work → E → IO (Option Outcome)}
    {d : Outcome} {a b c u : World} {op : Op} {request : GrantRecovery.Request Worker Work}
    {cut committed compared last : State Op Worker Work} (cause : IO.Error)
    (poll : store.dispatch k s = .ok (some w) a) (report : work k w a = .ok (some e) b)
    (accepted : classify k w e b = .ok (some d) c) (pending : cut.pendingDispatch k = some w)
    (resolve : store.resolve k w.claimant w.assignment d c = .ok (cut.resolve k w.claimant w.assignment d).1 u)
    (commit : (cut.resolve k w.claimant w.assignment d).2 = committed)
    (fresh : cut.records (k, op) = none) (expected : request.expected = some w.assignment)
    (replace : peer.grant k op request u = .ok (committed.grant k op request).1 t)
    (comparison : (committed.grant k op request).2 = compared)
    (suffix : ReflTransGen State.Step compared last) :
    Recoverable.runClassified (interruptAfterCommit store peer op request cause) k work classify s =
      ⟨⟨.resolutionAttempted w e (.error cause), d⟩, t⟩ ∧
    (cut.grant k op request).1 = .recorded (.granted (w.assignment + 1)) ∧
    peer.grant k op request u = .ok (.recorded .rejected) t ∧ last.authority.read k = .terminal d ∧
    last.resolve k w.claimant w.assignment d = (.alreadyCommitted, last) ∧
    last.grant k op request = (.recorded .rejected, last) := by
  subst committed compared
  obtain ⟨first, req, winner, who, _⟩ := resolve_pending pending d; rw [first] at resolve
  have earlier := congrArg Prod.fst (State.fresh_grant_refines _ k op request fresh)
  simp [Authorized.State.assign, State.pending_dispatch_authority _ _ pending, expected] at earlier
  have fresh' : (cut.resolve k w.claimant w.assignment d).2.records (k, op) = none := by
    unfold State.resolve; split <;> (try split) <;> exact fresh
  have refused := congrArg Prod.fst (State.fresh_grant_refines _ k op request fresh')
  have stored := State.fresh_grant_record _ k op request fresh'
  simp only [winner.1, Authorized.State.assign, Option.elim_none] at refused stored; rw [refused] at replace
  have final : Winner last k w.operation req w.assignment d :=
    evolve_steps suffix (evolve (.grant _ k op request) winner)
  have dropped : (interruptAfterCommit store peer op request cause).resolve k w.claimant w.assignment d c = .error cause t := by
    unfold interruptAfterCommit; dsimp only
    rw [EIO.bind_of_ok _ resolve]; dsimp only; rw [EIO.bind_of_ok _ replace]; exact EIO.bind_throw_eq _ _ t
  refine ⟨?_, earlier, replace, by change (last.authority k).observe = _; rw [final.1]; rfl,
    by simpa [who] using replay final d, last.replay k op request .rejected (State.records_survive_steps suffix stored)⟩
  simp only [Recoverable.runClassified, Recoverable.runDecision, BaseIO.bind_eq, step_bind,
    show (interruptAfterCommit store peer op request cause).dispatch k s = .ok (some w) a from poll, report, accepted]
  erw [lift_pure]; simp [EIO.toBaseIO_eq_error.mpr dropped, BaseIO.pure_eq]

/-- For the evidenced runner a first guard commitment binds the full
decision, including a success reference. An IO error can hide that
commit, so the adapter must supply the actual serialized effect. -/
public theorem evidenced [DecidableEq Reference] {store : EvidenceStore Op Worker Work Reference}
    {classify : Key → Dispatch Op Worker Work → E → IO (Option (Evidenced.Decision Reference))}
    {decision : Evidenced.Decision Reference} {provider : Request} {rules : Rules}
    {before after : Evidenced.State Op Worker Work Reference} (restriction : provider.Restricts rules original policy)
    (run : Recoverable.runEvidenced store original.key work classify s =
      ⟨⟨.resolutionAttempted w e result, decision⟩, t⟩)
    (cut : before.authority = log.recover)
    (poll : ∀ a, store.execution.dispatch original.key s = .ok (some w) a →
      ∃ pre, pre <+: log ∧ (Journal.recover pre).pendingDispatch original.key = some w)
    (auth : ∀ a b, work original.key w a = .ok (some e) b →
      authentic original w e ∧ (decode e).attempt.claimant = w.claimant ∧ (decode e).attempt.assignment = w.assignment)
    (check : ∀ b c, classify original.key w e b = .ok (some decision) c →
      provider.propose rules (decode e).attempt (decode e).observed = some decision)
    (effect : ∀ c, (store.resolve original.key w.claimant w.assignment decision).toBaseIO c = ⟨result, t⟩ →
      before.resolve original.key w.claimant w.assignment decision = (.committed, after) ∧
      ∀ r, result = .ok r → r = .committed) :
    authentic original w e ∧ original.admits policy (decode e).attempt (decode e).observed ∧
    original.resolve policy (decode e).attempt (decode e).observed before = (some .committed, after) ∧
    after.read original.key = .terminal decision ∧
    (∃ req, Winner after.authority original.key w.operation req w.assignment decision.status ∧
      w = ⟨w.operation, req.claimant, w.assignment, req.descriptor⟩) ∧
    (∀ r, result = .ok r → r = .committed) := by
  obtain ⟨a, b, c, dispatched, report, classified, guard⟩ :=
    runner (execution := store.execution) (work := work) (classify := classify) (k := original.key) run
  obtain ⟨trusted, claimant, number⟩ := auth a b report
  obtain ⟨ok, offered⟩ := (Hydra.RequestResolution.Request.propose_eq_some_iff ..).mp (check b c classified)
  have approved := admitted restriction ok
  have proposal := (original.propose_eq_some_iff policy _ _ _).mpr ⟨approved, offered⟩
  obtain ⟨committed, receipt⟩ := effect c guard
  have won : (before.authority.resolve original.key w.claimant w.assignment decision.status).1 = .committed := by
    have h := committed; unfold Evidenced.State.resolve at h; dsimp only at h
    split at h <;> first | assumption | (split at h <;> simp_all)
  have read := (before.resolve_committed _ _ _ _ won).2; rw [committed] at read
  refine ⟨trusted, approved, by simp only [Hydra.RequestResolution.Request.resolve, proposal, approved.1, claimant, number, committed]; rfl, read, ?_, receipt⟩
  let cmd : Journal.Command Op Worker Work := .resolve original.key w.claimant w.assignment decision.status
  have next := before.resolve_forget original.key w.claimant w.assignment decision; rw [committed] at next
  have terminal := won_at won; rw [← next] at terminal
  have link : (log ++ [cmd]).recover = after.authority := by rw [next, cut]; exact congrArg Prod.snd (Journal.commit_refines log cmd)
  obtain ⟨op, req, latest, row⟩ := GrantRecovery.State.recoverable_of_steps (Journal.steps_of_replay .empty (log ++ [cmd])) original.key w.assignment
    (by change ((log ++ [cmd]).recover.authority original.key).assignment = _; rw [link, terminal]; rfl)
  have win : Winner (log ++ [cmd]).recover original.key op req w.assignment decision.status := ⟨by rw [link]; exact terminal, latest, row⟩
  obtain ⟨pre, sub, pending⟩ := poll a dispatched
  have eq := same_dispatch ⟨pre, sub.trans (List.prefix_append ..), pending⟩ win rfl
  rw [link] at win; cases w; cases eq; exact ⟨req, win, rfl⟩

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
    left.authority.pendingDispatch key = some job ∧ right.authority.pendingDispatch key = some ⟨true, (), 0, true⟩ ∧
      right.authority.records (key, job.operation) = none ∧ wrong.1 = .committed ∧
      wrong.2.read key = .terminal (.succeeded false) ∧ (wrong.2.resolve key () 0 (.succeeded true)).1 = .conflict ∧
      (wrong.2.authority.resolve key () 0 .succeeded).1 = .alreadyCommitted :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

section
open Hydra.Completion Hydra.RequestResolution Hydra.Persistence
open GrantRecovery (Dispatch project)
open ConcurrentGrants
open Hydra.WP

namespace EvidencedHistory

open Authorized (Assignment)

/-- Operations tracked on the generation of the first commit. -/
public inductive Call (Reference : Type) where
  /-- Retrieve the decision and its evidence. -/
  | read
  /-- Commit or compare an evidenced decision under a claimed assignment. -/
  | resolve (who : UInt64) (stamp : Assignment) (decision : Evidenced.Decision Reference)
  /-- Remove one independently quiescent assignment from the inventory. -/
  | settle (stamp : Assignment)

/-- The observed answer, if the transaction's response arrived. -/
public inductive Reply (Reference : Type) where
  /-- The decision, absent before commitment. -/
  | read (decision : Option (Evidenced.Decision Reference))
  /-- The result of the guarded comparison. -/
  | resolved (result : Authorized.ResolveResult)
  /-- Whether the physical hold was removed by this call. -/
  | settled (removed : Bool)

/-- Decoded grant rows and two additional projections for the selected
generation. Hold membership is independent of the terminal decision. -/
public structure Rows (Reference : Type) where
  /-- The existing status-only projection. -/
  authority : Sql.Rows
  /-- Full terminal decision including its success reference. -/
  recorded : Option (Evidenced.Decision Reference)
  /-- All held assignments at this generation. -/
  held : Finset Assignment

variable {R : Type} [DecidableEq R]

/-- Interpret a decoded transaction. Preserve the adapter's comparison
order and require exact evidence before confirming a status replay. -/
public def execute (engine : Sql.Engine) (key : Key) (rows : Rows R) : Call R → Reply R × Rows R
  | .read => (.read rows.recorded, rows)
  | .settle n => (.settled (decide (n ∈ rows.held)), {rows with held := rows.held.erase n})
  | .resolve who stamp decision =>
    let compare := match engine with | .sqlite => rows.authority.sqliteResolve | .postgres => rows.authority.postgresResolve
    let (receipt, updated) := compare key who stamp decision.status
    let result := if receipt = .alreadyCommitted ∧ rows.recorded ≠ some decision then .conflict else receipt
    (.resolved result, ⟨updated, if receipt = .committed then some decision else rows.recorded, rows.held⟩)

/-- The caller's expected answers after the winning proposal. Only an
exact settlement can remove the corresponding hold. -/
public def answer (owner : UInt64) (stamp : Assignment) (accepted : Evidenced.Decision R)
    (held : Finset Assignment) : Call R → Reply R × Finset Assignment
  | .read => (.read (some accepted), held)
  | .settle n => (.settled (decide (n ∈ held)), held.erase n)
  | .resolve who n proposed =>
    (.resolved (if who = owner ∧ n = stamp then if proposed = accepted then .alreadyCommitted else .conflict else .stale), held)

variable {engine : Sql.Engine} {key : Key} {owner : UInt64} {stamp : Assignment}
  {accepted : Evidenced.Decision R} {before : Sql.Ledger} {after : Sql.Rows}

private theorem terminal (reachable : Relation.ReflTransGen GrantRecovery.State.Step .empty before)
    (write : (project before).GuardedWrite after key owner stamp accepted.status)
    (engine : Sql.Engine) (held : Finset Assignment) (call : Call R) :
    execute engine key ⟨after, some accepted, held⟩ call =
      (answer owner stamp accepted held call).map id (fun h => ⟨after, some accepted, h⟩) := by
  cases call with
  | read | settle => rfl
  | resolve who n proposed =>
    obtain ⟨eq, _, _, pg, lite⟩ := GrantRecovery.retry_after_write reachable write .refl who n proposed.status
    subst after
    cases engine <;> simp only [execute, pg, lite, answer, Prod.map, id_eq, GrantRecovery.retryResult, ne_eq, Option.some.injEq] <;>
      (by_cases same : proposed = accepted <;> [subst proposed; skip] <;> split_ifs <;> simp_all)

private theorem ordered {order : List (Invocation (Call R) (Reply R))} {held : Finset Assignment} {final : Rows R}
    (reachable : Relation.ReflTransGen GrantRecovery.State.Step .empty before)
    (write : (project before).GuardedWrite after key owner stamp accepted.status)
    (batches : Sql.Batches (execute engine key) ⟨after, some accepted, held⟩ order final) :
    Agrees (answer owner stamp accepted) held order ∧
    final = ⟨after, some accepted, order.foldl (fun h i => (answer owner stamp accepted h i.call).2) held⟩ := by
  induction order generalizing held with
  | nil => cases batches; exact ⟨trivial, rfl⟩
  | cons i rest ih =>
    cases batches with
    | next applied returned tail =>
      rw [terminal reachable write] at applied; cases applied
      exact ⟨⟨returned, (ih tail).1⟩, (ih tail).2⟩

/-- Inventory at the end of any transaction prefix. The order includes
effective settlements even when their callers received no reply. -/
public theorem still_held (order : List (Invocation (Call R) (Reply R))) (held : Finset Assignment) (n : Assignment) :
    n ∈ order.foldl (fun h i => (answer owner stamp accepted h i.call).2) held ↔
      n ∈ held ∧ ∀ i ∈ order, i.call ≠ .settle n := by
  induction order generalizing held with
  | nil => simp
  | cons i tail ih => rw [List.foldl_cons, ih]; rcases i with ⟨_, action, _⟩; cases action <;> simp [answer, Finset.mem_erase]; grind

private theorem position {order : List (Invocation (Call R) (Reply R))} {held : Finset Assignment}
    {i : Invocation (Call R) (Reply R)} {time : Nat} {value : Reply R}
    (agrees : Agrees (answer owner stamp accepted) held order) (included : i ∈ order)
    (observed : i.reply = some (time, value)) :
    ∃ prior later, order = prior ++ i :: later ∧
      let current := prior.foldl (fun h j => (answer owner stamp accepted h j.call).2) held
      (answer owner stamp accepted current i.call).1 = value := by
  induction order generalizing held with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp included with rfl | member
    · exact ⟨[], _, rfl, agrees.1 _ observed⟩
    · obtain ⟨prior, later, p, c⟩ := ih agrees.2 member; exact ⟨head :: prior, later, by simp [p], c⟩

/-- A delivered answer in the caller history has an actual position in
the selected order. Its hold inventory depends only on the preceding
settlements. Repeated comparisons and reads use the same winning decision. -/
public theorem observed {calls order : List (Invocation (Call R) (Reply R))}
    {first i : Invocation (Call R) (Reply R)} {held : Finset Assignment} {time : Nat} {value : Reply R}
    (schedule : Schedule calls (first :: order)) (agrees : Agrees (answer owner stamp accepted) held order)
    (member : i ∈ calls) (other : i ≠ first) (received : i.reply = some (time, value)) :
    ∃ prior later current, order = prior ++ i :: later ∧
      (∀ n, n ∈ current ↔ n ∈ held ∧ ∀ j ∈ prior, j.call ≠ .settle n) ∧
      (answer owner stamp accepted current i.call).1 = value := by
  have included := schedule.occurrences.2.2 i member (by simp [received])
  obtain ⟨prior, later, atCall, result⟩ := position agrees ((List.mem_cons.mp included).resolve_left other) received
  exact ⟨prior, later, _, atCall, still_held prior held, result⟩

end EvidencedHistory

open EvidencedHistory (Rows Call Reply)

local notation "Dispatch64" => Dispatch UInt64 UInt64 String

variable {R E Owner Intent Time Provenance Failure : Type}
  [DecidableEq R] [Preorder Time]
  {original provider : Hydra.RequestResolution.Request Owner Intent Time}
  {policy rules : Policy Owner Intent UInt64 Provenance Time R Failure}
  {authentic : Hydra.RequestResolution.Request Owner Intent Time → Dispatch64 → E → Prop}
  {decode : E → Report UInt64 Provenance Time R Failure}

/-- At the first comparison the polled dispatch is still current. Supply a
single protected order starting with the runner's own resolution and the
decoded transactions at this key, including every applied unanswered call.
The adapter attributes the actual guard call by its distinct start.
Both engine orders recover the classified proposal. Later observations and
retries agree on that full decision while settlements alone affect holds. -/
public theorem evidenced_history {store : EvidenceStore UInt64 UInt64 String R}
    {work : Key → Dispatch64 → IO (Option E)} {classify : Key → Dispatch64 → E → IO (Option (Evidenced.Decision R))}
    {w : Dispatch64} {e : E} {result : Except IO.Error Authorized.ResolveResult} {s t : World}
    {decision : Evidenced.Decision R} {log : Journal UInt64 UInt64 String}
    {before : Evidenced.State UInt64 UInt64 String R} {engine : Sql.Engine} {slots : Finset Authorized.Assignment}
    {calls order : List (Invocation (Call R) (Reply R))} {final : Rows R} {first : Invocation (Call R) (Reply R)}
    (restriction : provider.Restricts rules original policy)
    (run : Recoverable.runEvidenced store original.key work classify s =
      ⟨⟨.resolutionAttempted w e result, decision⟩, t⟩)
    (cut : before.authority = log.recover)
    (poll : ∀ a, store.execution.dispatch original.key s = .ok (some w) a →
      ∃ pre, pre <+: log ∧ (Journal.recover pre).pendingDispatch original.key = some w)
    (auth : ∀ a b, work original.key w a = .ok (some e) b →
      authentic original w e ∧ (decode e).attempt.claimant = w.claimant ∧ (decode e).attempt.assignment = w.assignment)
    (check : ∀ b c, classify original.key w e b = .ok (some decision) c →
      provider.propose rules (decode e).attempt (decode e).observed = some decision)
    (cuts : Sql.Cuts calls (first :: order)) (invoked : Nat → World → World → Prop)
    (pair : ∀ c, (store.resolve original.key w.claimant w.assignment decision).toBaseIO c = ⟨result, t⟩ →
      invoked first.start c t ∧ first.call = .resolve w.claimant w.assignment decision ∧
      first.reply.map Prod.snd = result.toOption.map EvidencedHistory.Reply.resolved ∧
      before.authority.pendingDispatch original.key = some w ∧
      Sql.Batches (EvidencedHistory.execute engine original.key)
        ⟨project before.authority, none, slots⟩ (first :: order) final) :
    let after := (before.resolve original.key w.claimant w.assignment decision).2
    let answer := EvidencedHistory.answer w.claimant w.assignment decision
    authentic original w e ∧ original.admits policy (decode e).attempt (decode e).observed ∧
    original.resolve policy (decode e).attempt (decode e).observed before = (some .committed, after) ∧
    after.read original.key = .terminal decision ∧
    (∃ req, Winner after.authority original.key w.operation req w.assignment decision.status ∧
      w = ⟨w.operation, req.claimant, w.assignment, req.descriptor⟩) ∧
    (∀ r, result = .ok r → r = .committed) ∧
    (∃ c, invoked first.start c t ∧
      (store.resolve original.key w.claimant w.assignment decision).toBaseIO c = ⟨result, t⟩) ∧
    first ∈ calls ∧ first.call = .resolve w.claimant w.assignment decision ∧
    first.reply.map Prod.snd = result.toOption.map EvidencedHistory.Reply.resolved ∧
    Schedule calls (first :: order) ∧ Agrees answer slots order ∧
    final = ⟨project after.authority, some decision, order.foldl (fun h i => (answer h i.call).2) slots⟩ := by
  intro after answer
  obtain ⟨_, _, c, _, _, _, guard⟩ :=
    runner (execution := store.execution) (work := work) (classify := classify) (k := original.key) run
  obtain ⟨attributed, sent, reply, pending, rows⟩ := pair c guard
  have reachable : Relation.ReflTransGen GrantRecovery.State.Step .empty before.authority :=
    cut ▸ Journal.steps_of_replay .empty log
  have committed := (resolve_pending pending decision.status).1
  have won := (before.resolve_committed original.key w.claimant w.assignment decision committed).1
  have write : (project before.authority).GuardedWrite (project after.authority)
      original.key w.claimant w.assignment decision.status := by
    rw [before.resolve_forget original.key w.claimant w.assignment decision, GrantRecovery.guarded_write_iff,
      GrantRecovery.sqlite_resolve_refines reachable, GrantRecovery.postgres_resolve_refines reachable]
    simp only [Prod.map, id_eq, committed, and_self]
  have step : EvidencedHistory.execute engine original.key ⟨project before.authority, none, slots⟩ first.call =
      (.resolved .committed, ⟨project after.authority, some decision, slots⟩) := by
    obtain ⟨pg, lite⟩ := (GrantRecovery.guarded_write_iff ..).mp write
    rw [sent]; cases engine <;> simp [EvidencedHistory.execute, pg, lite]
  cases rows with
  | next applied returned tail =>
    rw [step] at applied; cases applied
    have observed : ∀ r, result = .ok r → r = .committed := by
      intro r eq; rw [eq] at reply
      cases saw : first.reply with
      | none => rw [saw] at reply; contradiction
      | some pair => rw [saw, Option.map_some, ← returned pair saw] at reply; cases reply; rfl
    obtain ⟨trusted, admitted, resolved, read, winner, _⟩ :=
      evidenced restriction run cut poll auth check (after := after) (fun _ _ => ⟨Prod.ext won rfl, observed⟩)
    exact ⟨trusted, admitted, resolved, read, winner, observed, ⟨c, attributed, guard⟩,
      cuts.schedule.occurrences.1 (List.mem_cons_self ..), sent, reply, cuts.schedule,
      EvidencedHistory.ordered reachable write tail⟩

end
end Guarded
end Hydra.Controller.DecisionRecovery
