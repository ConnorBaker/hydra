module

public import HydraAdmission.Recoverable
public import HydraAuthorityLaws.Execution.InvocationHistory
import all HydraAdmission.Recoverable
import all HydraCompletionApi.Execution
import all HydraAuthority.AuthorityPromotion
import all HydraCompletionApi.AuthorizedCompletion
import HydraCompletionLaws.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraAuthority.CompletionJournal
import all HydraAuthorityLaws.Execution.InvocationHistory
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import HydraFoundationProof.WP

/-!
# Guarded decision recovery across promotion

The protected journal records commands only. The provider must place an
authoritative terminal read at the interpreted cut and protect that cut
even if the first commit went unanswered. Invocations and returned values
are independent evidence. A serving extension alone need not have an
explanation from submitted commands.
-/

namespace Hydra.Controller.DecisionRecovery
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
      · subst key
        simp [State.reserve, Authorized.State.reserve, terminal]
      · unfold State.reserve Authorized.State.reserve
        split <;> simp [eq, terminal]
    | grant key id r =>
      unfold State.grant
      split
      · change (s.authority.assign key r.expected).2 k = _
        rw [GrantRecovery.State.authority_assign_entry]
        by_cases eq : k = key
        · subst key
          simp [Authorized.State.assign, terminal]
        · simp [eq, terminal]
      · exact terminal
    | resolve key worker a o =>
      unfold State.resolve
      split
      · exact terminal
      · split
        · change (s.authority.resolve key a o).2 k = _
          by_cases eq : k = key
          · subst key
            simp [Authorized.State.resolve, terminal, apply_ite Prod.snd]
          · unfold Authorized.State.resolve
            split <;> first | exact terminal | split <;> simp [eq, terminal]
        · exact terminal
  · cases step with
    | reserve => exact latest
    | resolve =>
      unfold State.resolve
      split
      · exact latest
      · split <;> exact latest
    | grant key id r =>
      unfold State.grant
      split
      · by_cases eq : k = key
        · subst key
          simp [GrantRecovery.State.remember, Authorized.State.assign, terminal, latest]
        · simp [GrantRecovery.State.remember, ite_apply, eq, latest]
      · exact latest

private theorem origin_step (cmd : Journal.Command Op Worker Work)
    (win : Winner (cmd.run s).2 k op req n d) :
    Winner s k op req n d ∨
      cmd = .resolve k req.claimant n d ∧ (cmd.run s).1 = .resolve .committed := by
  cases cmd with
  | reserve key =>
    left
    unfold Winner at win
    change (s.authority.reserve key) k = _ ∧ s.latest k = _ ∧ s.records (k, op) = _ at win
    unfold Authorized.State.reserve at win
    by_cases eq : k = key
    · subst key
      cases h : s.authority k <;> simp [h] at win
      obtain ⟨⟨rfl, rfl⟩, tail⟩ := win
      exact ⟨h, tail⟩
    · cases h : s.authority key <;> simpa [Winner, h, eq] using win
  | grant key id r =>
    left
    simp only [Winner, Journal.Command.run, State.grant] at win
    split at win
    · simp only [Prod.map, id_eq, GrantRecovery.State.remember] at win
      rw [GrantRecovery.State.authority_assign_entry] at win
      by_cases eq : k = key
      · subst key
        cases ha : (s.authority.assign k r.expected).1 with
        | some a => simp [ha] at win
        | none =>
          by_cases same : op = id
          · subst id
            simp [ha] at win
          · simpa [Winner, ha, same] using win
      · simpa [Winner, ite_apply, eq] using win
    · exact win
  | resolve key worker a o =>
    simp only [Winner, Journal.Command.run, State.resolve, Prod.map, id_eq] at win ⊢
    split at win
    · exact .inl win
    · rename_i known
      split at win
      · rename_i allowed
        unfold Authorized.State.resolve at win
        split at win
        · exact .inl win
        · rename_i current pending
          split at win
          · by_cases eq : k = key
            · subst key
              simp at win
              obtain ⟨⟨rfl, rfl⟩, latest, record⟩ := win
              have copy := allowed
              simp [GrantRecovery.State.currentRecord, latest, record] at copy
              right
              simp [Authorized.State.resolve, *]
            · exact .inl (by simpa [eq] using win)
          · exact .inl win
        · split at win <;> exact .inl win
      · exact .inl win

/-- An invocation matching the winning proposal with a first-commit
receipt or no reply. Identical retries need not be distinguishable. -/
@[expose] public def Submitted (i : Invocation (Journal.Command Op Worker Work) Journal.Reply)
    (k : Key) (worker : Worker) (n : Nat) (d : Outcome) : Prop :=
  i.call = .resolve k worker n d ∧ ∀ r ∈ i.reply, r.2 = .resolve .committed

private theorem origin_order {order : List (Invocation (Journal.Command Op Worker Work) Journal.Reply)}
    (agrees : Agrees completion s order)
    (win : Winner (Journal.replayFrom s (order.map Invocation.call)) k op req n d) :
    Winner s k op req n d ∨ ∃ i ∈ order, Submitted i k req.claimant n d := by
  induction order generalizing s with
  | nil => exact .inl win
  | cons i rest ih =>
    rw [Agrees] at agrees
    rcases ih agrees.2 win with prev | ⟨j, hj, submitted⟩
    · rcases origin_step i.call prev with old | ⟨cmd, first⟩
      · exact .inl old
      · exact .inr ⟨i, List.mem_cons_self, cmd, fun r hr => (agrees.1 r hr).symm.trans first⟩
    · exact .inr ⟨j, List.mem_cons_of_mem _ hj, submitted⟩

variable {calls : List (Invocation (Journal.Command Op Worker Work) Journal.Reply)}
  {log : Journal Op Worker Work}

/-- The assigned decision requires an actual grant and a guarded proposal
matching its claimant. Acknowledgement of the grant or decision is optional. -/
public theorem origin (h : Explains completion .empty calls log)
    (win : Winner log.recover k op req n d) :
    (∃ g ∈ calls, g.call = .grant k op req) ∧
      ∃ i ∈ calls, Submitted i k req.claimant n d := by
  refine ⟨InvocationHistory.receipt_invoked h
    (State.lookupGrantReceipt_recorded _ _ _ _ _ win.2.2), ?_⟩
  obtain ⟨order, sch, ok, rfl⟩ := h
  rcases origin_order ok win with bad | ⟨i, hi, actual⟩
  · cases bad.1
  · exact ⟨i, sch.occurrences.1 hi, actual⟩

/-- The protected read may hide the assignment. The protected state
still identifies the operation, exact request and winning assignment. -/
public theorem attributed (observed : log.recover.authority.read k = .terminal d) :
    ∃ op req n, Winner log.recover k op req n d := by
  change (log.recover.authority k).observe = _ at observed
  cases h : log.recover.authority k with
  | unknown | pending => simp [h, Authorized.Entry.observe] at observed
  | terminal a o =>
    simp [h, Authorized.Entry.observe] at observed
    subst o
    obtain ⟨op, req, latest, record⟩ := GrantRecovery.State.recoverable_of_steps
      (Journal.steps_of_replay .empty log) k a
      (by change (log.recover.authority k).assignment = _; rw [h]; rfl)
    exact ⟨op, req, a, h, latest, record⟩

variable {before after : AuthorityPromotion.State (Journal.Command Op Worker Work)}
  {epoch : Nat} {served : Journal Op Worker Work}

/-- Once the exposed decision is protected, an arbitrary suffix cannot
change its assignment, claimant or grant. No suffix provenance follows. -/
public theorem survives (win : Winner (Journal.recover before.protectedLog) k op req n d)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    (available : after.CanServe epoch served) : Winner served.recover k op req n d := by
  obtain ⟨tail, rfl⟩ := AuthorityPromotion.State.served_prefix_of_steps steps available
  have ext := Journal.steps_of_append before.protectedLog tail
  clear available
  generalize Journal.recover (before.protectedLog ++ tail) = t at ext ⊢
  induction ext with
  | refl => exact win
  | tail _ step ih => exact evolve step ih

omit [DecidableEq Op] [DecidableEq Work] in
/-- An exact retry on the winning assignment recovers its receipt.
Changing the outcome instead reports conflict. Neither changes the state. -/
public theorem replay (win : Winner s k op req n d) (attempt : Outcome) :
    s.resolve k req.claimant n attempt =
      (if attempt = d then .alreadyCommitted else .conflict, s) := by
  obtain ⟨terminal, latest, record⟩ := win
  simp [State.resolve, terminal, GrantRecovery.State.currentRecord, latest, record,
    Authorized.State.resolve_recorded _ _ _ _ _ terminal]

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {a : RecoverableStore Op Worker Work} {t u : Token}

section
set_option experimental.vcgen true

omit [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work] in
private theorem base_bind {α β : Type} (x : BaseIO α) (f : α → BaseIO β) (s : Token) :
    (x >>= f) s = f (x s).val (x s).state := by
  cases hx : x s with
  | mk a t =>
    cases hf : f a t with
    | mk b u =>
      apply Triple.BaseIO_of
      vcgen <;> grind

omit [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work] in
private theorem base_pure {α : Type} (x : α) (s : Token) :
    (pure x : BaseIO α) s = ⟨x, s⟩ := by
  apply Triple.BaseIO_of
  vcgen

omit [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work] in
private theorem step_bind {α β γ : Type} (action : IO (Option α))
    (onError : IO.Error → β) (onNone : β) (k : α → ExceptT β BaseIO γ) (s : Token) :
    (Recoverable.step action onError onNone >>= k).run s =
      match action s with
      | .error cause t => ⟨.error (onError cause), t⟩
      | .ok none t => ⟨.error onNone, t⟩
      | .ok (some value) t => (k value).run t := by
  rw [ExceptT.run_bind]
  unfold Recoverable.step
  rw [ExceptT.run_mk, base_bind, base_bind]
  cases ha : action s with
  | error cause t =>
    rw [EIO.toBaseIO_eq_error.mpr ha]
    dsimp only
    rw [base_pure]
    dsimp only
    rw [base_pure]
  | ok opt t =>
    rw [EIO.toBaseIO_eq_ok.mpr ha]
    cases opt with
    | none =>
      dsimp only
      rw [base_pure]
      dsimp only
      rw [base_pure]
    | some value =>
      dsimp only
      rw [base_pure]

omit [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work] in
private theorem lift_pure {α β γ : Type} (x : BaseIO α) (f : α → γ) (s : Token) :
    (ExceptT.run (m := BaseIO) (ε := β) (do let a ← liftM (m := BaseIO) x; return f a)) s =
      ⟨.ok (f (x s).val), (x s).state⟩ := by
  change (ExceptT.run (m := BaseIO) (ε := β) (ExceptT.lift x >>= fun a => pure (f a))) s = _
  rw [ExceptT.run_bind, ExceptT.run_lift]
  simp only [ExceptT.run_pure, map_eq_pure_bind, base_bind, base_pure]

end

/-- A confirmed poll in a protected serving view ends the actual controller
attempt at the poll boundary, independently of the worker and policy. -/
public theorem quiet {Evidence : Type}
    (win : Winner served.recover k op req n d)
    (poll : a.dispatch k t = .ok (served.recover.pendingDispatch k) u)
    (work : Key → GrantRecovery.Dispatch Op Worker Work → IO (Option Evidence))
    (policy : Key → GrantRecovery.Dispatch Op Worker Work → Evidence → IO (Option Outcome)) :
    Recoverable.runClassified a.execution k work policy t = ⟨⟨.noDispatch, ()⟩, u⟩ := by
  have no : served.recover.pendingDispatch k = none := by simp [State.pendingDispatch, win.1]
  rw [no] at poll
  simp only [Recoverable.runClassified, Recoverable.runDecision, RecoverableStore.execution]
  rw [base_bind]
  rw [step_bind, poll]
  dsimp only
  rw [base_pure]

/-- The provider interprets this successful call at one authorized cut.
Each port call can have a different cut, epoch and IO boundaries. -/
@[expose] public def Returned {α : Type}
    (before : AuthorityPromotion.State (Journal.Command Op Worker Work))
    (invoke : IO α) (observe : State Op Worker Work → α) (t u : Token) : Prop :=
  ∃ after epoch served, Relation.ReflTransGen AuthorityPromotion.State.Step before after ∧
    after.CanServe epoch served ∧ invoke t = .ok (observe (Journal.recover served)) u

/-- An interpreted authoritative read exposed a terminal decision at
the protected prefix. The exact grant and guarded proposal came from
the old history, even when the winning proposal went unanswered. Each
successful successor operation is interpreted separately. The only
provenance claimed here is for the protected decision. -/
public theorem recovery
    (allowed : before.CanServe epoch log)
    (h : Explains completion .empty calls log)
    (observed : log.recover.authority.read k = .terminal d)
    (store : RecoverableStore Op Worker Work) :
    let protectedState := before.protect epoch log allowed
    ∃ op req n,
      (∃ g ∈ calls, g.call = .grant k op req) ∧
      (∃ i ∈ calls, Submitted i k req.claimant n d) ∧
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
    rw [terminal] at ok
    exact ok
  · rintro attempt t u ⟨_, _, _, path, available, ok⟩
    dsimp only at ok
    rw [replay (survives win path available) attempt] at ok
    exact ok
  · rintro Evidence work policy t u ⟨_, _, _, path, available, ok⟩
    exact quiet (survives win path available) ok work policy

/-- The protected prefix can be genuine while a promoted suffix has
an uninvoked decision. The old decision remains visible. -/
public theorem invented_suffix :
    let key : Key := ⟨0, 0⟩
    let other : Key := ⟨0, 1⟩
    let finish := fun k => ([.reserve k, .grant k () ⟨(), none, ()⟩,
      .resolve k () 0 .succeeded] : Journal Unit Unit Unit)
    let old : Journal Unit Unit Unit := finish key
    let next : Journal Unit Unit Unit := old ++ finish other
    let first : AuthorityPromotion.State _ := ⟨⟨1, old⟩, old, List.prefix_rfl⟩
    let second : AuthorityPromotion.State _ := ⟨⟨2, next⟩, old, List.prefix_append _ _⟩
    ∃ calls, Explains completion .empty calls old ∧
      first.Step second ∧ second.CanServe 2 next ∧
      old.recover.authority.read key = .terminal .succeeded ∧
      next.recover.authority.read key = .terminal .succeeded ∧
      next.recover.authority.read other = .terminal .succeeded ∧
      (∀ i ∈ calls, ∀ w n, i.call ≠ .resolve other w n .succeeded) ∧
      ¬ Explains completion .empty calls next := by
  intro key other finish old next first second
  let events : List (Invocation (Journal.Command Unit Unit Unit) Journal.Reply) :=
    [⟨0, .reserve key, some (1, .reserved)⟩,
     ⟨2, .grant key () ⟨(), none, ()⟩, some (3, .grant (.recorded (.granted 0)))⟩,
     ⟨4, .resolve key () 0 .succeeded, none⟩]
  refine ⟨events, ⟨events, ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩, ?_, rfl⟩,
    .promote first ⟨2, next⟩ ⟨by decide, second.covers⟩,
    ⟨rfl, second.covers, List.prefix_rfl⟩, rfl, rfl, rfl, ?_, ?_⟩
  · simp [events]
  · simp [events]
  · simp [events]
  · simp [events]
  · simp [events, Agrees]
    exact ⟨rfl, rfl⟩
  · simp [events, key, other]
  · intro fabricated
    have count := fabricated.bounds.2.length_le
    simp [next, old, finish, events] at count

/-- With only the reservation protected, even a successor with a complete
explanation from the same calls and the same terminal assignment cannot
identify the former winning operation. Neither grant nor resolution was
acknowledged. The former terminal entry was never exposed as protected. -/
public theorem unprotected_winner_ambiguous :
    let key : Key := ⟨0, 0⟩
    let request : Request Unit Unit := ⟨(), none, ()⟩
    ∃ (calls : List (Invocation (Journal.Command Bool Unit Unit) Journal.Reply))
      (next : Journal Bool Unit Unit) (second : AuthorityPromotion.State (Journal.Command Bool Unit Unit)),
      (calls.filter (·.reply.isSome)).map Invocation.call = [.reserve key] ∧
      second.CanServe 2 next ∧ Explains completion .empty calls next ∧
      Winner next.recover key false request 0 .succeeded ∧
      ∀ op : Bool, ∃ old : Journal Bool Unit Unit,
        Explains completion .empty calls old ∧
        Winner old.recover key op request 0 .succeeded ∧
        old.recover.records (key, !op) = some ⟨request, .rejected⟩ ∧
        ∃ first : AuthorityPromotion.State (Journal.Command Bool Unit Unit),
          first.writer.observation = old ∧ first.protectedLog = [.reserve key] ∧
          first.writer.epoch = 1 ∧ first.Step second := by
  intro key request
  let reserve : Invocation (Journal.Command Bool Unit Unit) Journal.Reply :=
    ⟨0, .reserve key, some (1, .reserved)⟩
  let grant := fun op : Bool =>
    (⟨if op then 3 else 2, .grant key op request, none⟩ :
      Invocation (Journal.Command Bool Unit Unit) Journal.Reply)
  let finish : Invocation (Journal.Command Bool Unit Unit) Journal.Reply :=
    ⟨4, .resolve key () 0 .succeeded, none⟩
  let order := fun op : Bool => [reserve, grant op, grant (!op), finish]
  let calls := order false
  let journal : Bool → Journal Bool Unit Unit := fun op => (order op).map Invocation.call
  have explains (op : Bool) : Explains completion .empty calls (journal op) := by
    refine ⟨order op, ⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩, ?_, rfl⟩
    · simp [calls, order, reserve, grant, finish]
    · simp [calls, order, reserve, grant, finish]
    · simp only [calls, order, Bool.not_false, Bool.or_true, List.filter_cons, ↓reduceIte,
        List.filter_nil]
      cases op
      · exact List.Perm.refl _
      · exact .cons reserve (.swap _ _ _)
    · simp [order, reserve, grant, finish]
    · simp [order, reserve, grant, finish, Agrees]
      rfl
  have wins (op : Bool) : Winner (journal op).recover key op request 0 .succeeded := by
    cases op <;> exact ⟨rfl, rfl, rfl⟩
  let second : AuthorityPromotion.State _ :=
    ⟨⟨2, journal false⟩, [.reserve key], ⟨[.grant key false request, .grant key true request,
      .resolve key () 0 .succeeded], rfl⟩⟩
  refine ⟨calls, journal false, second, rfl, ⟨rfl, second.covers, List.prefix_rfl⟩,
    explains false, wins false, ?_⟩
  intro op
  let first : AuthorityPromotion.State _ :=
    ⟨⟨1, journal op⟩, [.reserve key], ⟨[.grant key op request, .grant key (!op) request,
      .resolve key () 0 .succeeded], rfl⟩⟩
  exact ⟨journal op, explains op, wins op, by cases op <;> rfl, first, rfl, rfl, rfl,
    .promote first second.writer ⟨Nat.lt_succ_self 1, second.covers⟩⟩

end Hydra.Controller.DecisionRecovery
