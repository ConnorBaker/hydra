module

public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraQueueLaws.NamedEvaluationConsumer.JoinedRetry
public import Cslib.Foundations.Control.Monad.IsMonadHom
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry
import HydraFoundationProof.WP

namespace Hydra.Controller.NamedEvaluationConsumer.JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

end

variable {id : JournalAuthority.Id} {decode : ExecutionDecoder}
  {store : ResourceReservation.Store} {route : Protected E id}
  {q : Seal → IO Bool} {i : Intent} {authorize : Intent → Seal → Bool}
  {transfer : Transfer} {s t : Token} {n : Authorized.Assignment}

/-- A successful fresh transfer calls the provider on exactly the proposal
obtained from inspection. The caller still needs a correct implementation
of the atomic transaction and continuity of the accepted premises. -/
public theorem transferred
    (ran : run decode store route q i authorize transfer s = .ok (.transferred n) t) :
    n = i.assignment.succ ∧ ∃ evidence next u,
      inspect decode store route q i authorize s = .ok (.proposed evidence next) u ∧
      authorize i evidence = true ∧ next.key = i.old.key ∧ next.operation = i.nextOperation ∧
      next.request.expected = some i.assignment ∧
      transfer i.old i.assignment next u = .ok true t := by
  unfold run at ran
  obtain ⟨result, u, seen, ran⟩ := bind_ok.mp ran
  cases result with
  | proposed evidence next =>
    obtain ⟨_, _, encoded, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _, allowed, _⟩ := proposed seen
    obtain ⟨success, v, applied, ran⟩ := bind_ok.mp ran
    cases success with
    | false =>
      have ran : (pure Result.refused : IO Result) v = .ok (.transferred n) t := by
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        exact ran
      rw [pure_apply] at ran; cases ran
    | true =>
      simp only [↓reduceIte] at ran
      rw [pure_apply] at ran; cases ran
      exact ⟨rfl, evidence, i.call encoded, u, seen, allowed, rfl, rfl, rfl, applied⟩
  | refused =>
    have ran : (pure Result.refused : IO Result) u = .ok (.transferred n) t := ran
    rw [pure_apply] at ran; cases ran
  | recorded assignment =>
    have ran : (pure (Result.recorded assignment) : IO Result) u = .ok (.transferred n) t := ran
    rw [pure_apply] at ran; cases ran

/-- Replaying an observed grant never invokes the turnover callback and
preserves the final observation state. -/
public theorem recorded
    (seen : inspect decode store route q i authorize s = .ok (.recorded n) t) :
    run decode store route q i authorize transfer s = .ok (.recorded n) t := by
  unfold run
  exact bind_ok.mpr ⟨_, _, seen, pure_apply _ t⟩

/-- Returning to the same grant operations and assignment after a lost
reply needs only the two exact receipt observations. It does not require
ownership of either charge or another call to the journal. -/
public theorem replay {prior next : Descriptor} {encoded : String} {u : Token}
    (confirmed : NamedCapacity.confirm store (.bound route) i.old s = .ok (.ok (prior, i.assignment)) u)
    (prepared : i.successor prior = .ok (next, encoded))
    (receipt : store.authority.lookupGrantReceipt i.old.key i.nextOperation (i.call encoded).request u =
      .ok (some (.recorded (.granted i.assignment.succ))) t) :
    run decode store route q i authorize transfer s = .ok (.recorded i.assignment.succ) t := by
  apply recorded
  unfold inspect
  refine bind_ok.mpr ⟨_, _, confirmed, ?_⟩
  simp only [ite_true, prepared]
  refine bind_ok.mpr ⟨_, _, receipt, ?_⟩
  simp only [↓reduceIte]
  exact pure_apply _ t

/-- Operation names can recur at another request. A journal excludes both
the exact invocation-attempt pair and reuse of a producer token, even if
the former owner has already released its charge. -/
public theorem available_iff (owners : List (GrantCall × Descriptor)) (next : GrantCall)
    (work : Descriptor) :
    available owners next work = true ↔
      ∀ other prior, (other, prior) ∈ owners →
        (other.key, other.operation) ≠ (next.key, next.operation) ∧
        (prior.authority = work.authority →
          prior.attempt ≠ work.attempt ∧ prior.operation ≠ work.operation) := by
  simp [available, collision, List.all_eq_true, ← imp_iff_not_or]

/-- Provider obligation at the comparison inside this transfer, not at
the earlier journal read. Supply the reservation inventory at that cut.
A postulated empty list does not establish coverage of any writer. -/
@[expose] public def Guarded (transfer : Transfer)
    (inventory : Token → Token → List (GrantCall × Descriptor)) : Prop :=
  ∀ old assignment next u v, transfer old assignment next u = .ok true v →
    ∃ work, NamedCapacity.interpret next.request.descriptor = .ok work ∧
      available (inventory u v) next work = true

/-- A fresh result excludes a collision with every owner covered by the
guard. Include a concurrent winner even if no Start has reached its journal.
An unobserved writer requires separate coordination. -/
public theorem transferred_excludes
    (ran : run decode store route q i authorize transfer s = .ok (.transferred n) t)
    {inventory : Token → Token → List (GrantCall × Descriptor)}
    (guarded : Guarded transfer inventory) :
    ∃ evidence next work u,
      inspect decode store route q i authorize s = .ok (.proposed evidence next) u ∧
      transfer i.old i.assignment next u = .ok true t ∧
      NamedCapacity.interpret next.request.descriptor = .ok work ∧
      ∀ other prior, (other, prior) ∈ inventory u t →
        (other.key, other.operation) ≠ (i.old.key, i.nextOperation) ∧
        (prior.authority = work.authority →
          prior.attempt ≠ work.attempt ∧ prior.operation ≠ work.operation) := by
  obtain ⟨_, evidence, next, u, inspected, _, key, operation, _, applied⟩ := transferred ran
  obtain ⟨work, decoded, free⟩ := guarded _ _ _ _ _ applied
  refine ⟨evidence, next, work, u, inspected, applied, decoded, ?_⟩
  rw [← key, ← operation]
  exact (available_iff _ _ _).mp free

/-- The `IO` inspection `inspect` agrees with `inspectM` on the concrete store
and journal callbacks. -/
public theorem inspect_eq_inspectM {id : JournalAuthority.Id} (decode : ExecutionDecoder)
    (store : ResourceReservation.Store) (route : Protected E id)
    (quiescent : Seal → IO Bool) (intent : Intent) (authorize : Intent → Seal → Bool) :
    inspect decode store route quiescent intent authorize =
      inspectM {
        confirm := Except.toOption <$> NamedCapacity.confirm store (.bound route) intent.old
        lookupReceipt := fun call =>
          store.authority.lookupGrantReceipt call.key call.operation call.request
        authority := store.authority.authority
        observeSeal := fun prior exact =>
          (fun x => x.toOption.join) <$>
            observeSeal decode (descriptor := prior) (.bound route exact) intent.old intent.assignment
        quiescent := quiescent
        unused := fun attempt =>
          (fun | .unknown => true | _ => false) <$> route.reader.reader.readPage attempt 0 1
      } intent authorize := by
  unfold inspect inspectM
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1; funext res
  cases res with
  | error e => rfl
  | ok pair =>
    rcases pair with ⟨prior, recorded⟩
    by_cases hrec : recorded = intent.assignment
    · simp only [Except.toOption, hrec, ↓reduceIte]
      cases intent.successor prior with
      | error e => rfl
      | ok nextPair =>
        dsimp only
        congr 1; funext receipt
        cases receipt with
        | some r =>
          cases r with
          | recorded rec => cases rec <;> rfl
          | _ => rfl
        | none =>
          dsimp only
          congr 1; funext auth
          split
          · by_cases exact : prior.authority = ↑id
            · simp only [dite_eq_left exact]
              congr 1; funext obs
              cases obs with
              | error e => rfl
              | ok optEv =>
                cases optEv with
                | none => rfl
                | some ev =>
                  simp only [Option.join, Option.bind_some, id_eq]
                  cases ev.terminal.outcome with
                  | completed | prelaunchRejected => rfl
                  | commandFailed code diag =>
                    dsimp only
                    by_cases hallow : (ev.joined.isSome && authorize intent ev) = true
                    · simp only [hallow, ↓reduceIte]
                      apply congrArg (Bind.bind (quiescent ev)); funext qres
                      cases qres with
                      | false => rfl
                      | true =>
                        apply congrArg (Bind.bind (route.reader.reader.readPage nextPair.1.attempt 0 1))
                        funext pageRes
                        cases pageRes <;> rfl
                    · simp only [hallow, Bool.false_eq_true, ↓reduceIte]
            · simp only [dite_eq_right exact]
          · rfl
    · simp only [Except.toOption, hrec, ↓reduceIte]

/-- The `IO` runner `run` agrees with `runM`. -/
public theorem run_eq_runM {id : JournalAuthority.Id} (decode : ExecutionDecoder)
    (store : ResourceReservation.Store) (route : Protected E id)
    (quiescent : Seal → IO Bool) (intent : Intent) (authorize : Intent → Seal → Bool)
    (transfer : Transfer) :
    run decode store route quiescent intent authorize transfer =
      runM {
        inspect := {
          confirm := Except.toOption <$> NamedCapacity.confirm store (.bound route) intent.old
          lookupReceipt := fun call =>
            store.authority.lookupGrantReceipt call.key call.operation call.request
          authority := store.authority.authority
          observeSeal := fun prior exact =>
            (fun x => x.toOption.join) <$>
              observeSeal decode (descriptor := prior) (.bound route exact) intent.old intent.assignment
          quiescent := quiescent
          unused := fun attempt =>
            (fun | .unknown => true | _ => false) <$> route.reader.reader.readPage attempt 0 1
        }
        transfer := transfer
      } intent authorize := by
  unfold run runM
  rw [inspect_eq_inspectM]
  rfl

/-- Translating `JoinedRetry.Ops` through a monad homomorphism commutes with `inspectM`. -/
public theorem map_inspectM {m n : Type → Type} [Monad m] [Monad n]
    {authorityId : String} (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : Ops m authorityId) (intent : Intent) (authorize : Intent → Seal → Bool) :
    f (inspectM ops intent authorize) = inspectM (ops.map f) intent authorize := by
  simp only [inspectM, Ops.map, h.map_bind]
  congr 1; funext optConf
  cases optConf with
  | none => exact h.map_pure Inspection.refused
  | some pair =>
    rcases pair with ⟨prior, recorded⟩
    by_cases hrec : recorded = intent.assignment
    · simp only [hrec, ↓reduceIte]
      cases hsucc : intent.successor prior with
      | error e => exact h.map_pure Inspection.refused
      | ok nextPair =>
        rcases nextPair with ⟨next, encoded⟩
        simp only [h.map_bind]
        congr 1; funext receipt
        cases receipt with
        | some r =>
          cases r with
          | recorded outcome =>
            cases outcome with
            | granted k =>
              by_cases hk : k = intent.assignment + 1 <;>
                simp only [hk, ↓reduceIte, h.map_pure]
            | _ => exact h.map_pure Inspection.refused
          | _ => exact h.map_pure Inspection.refused
        | none =>
          simp only [h.map_bind]
          congr 1; funext auth
          by_cases hauth : auth = .pending (some intent.assignment)
          · simp only [hauth, ↓reduceIte]
            by_cases exact : prior.authority = authorityId
            · simp only [dite_eq_left exact, h.map_bind]
              congr 1; funext optEv
              cases optEv with
              | none => exact h.map_pure Inspection.refused
              | some ev =>
                cases hterm : ev.terminal.outcome with
                | completed | prelaunchRejected =>
                  simp only [hterm, h.map_pure]
                | commandFailed code diag =>
                  simp only [hterm]
                  by_cases hallow : (ev.joined.isSome && authorize intent ev) = true
                  · simp only [hallow, ↓reduceIte, h.map_bind]
                    congr 1; funext quiet
                    by_cases hq : quiet = true
                    · simp only [hq, ↓reduceIte, h.map_bind]
                      congr 1; funext free
                      by_cases hfree : free = true <;>
                        simp only [hfree, Bool.false_eq_true, ↓reduceIte, h.map_pure]
                    · simp only [hq, Bool.false_eq_true, ↓reduceIte, h.map_pure]
                  · simp only [hallow, Bool.false_eq_true, ↓reduceIte, h.map_pure]
            · simp only [dite_eq_right exact, h.map_pure]
          · simp only [hauth, ↓reduceIte, h.map_pure]
    · simp only [hrec, ↓reduceIte, h.map_pure]

/-- Translating `JoinedRetry.Apply.Ops` through a monad homomorphism commutes with `runM`. -/
public theorem map_runM {m n : Type → Type} [Monad m] [Monad n]
    {authorityId : String} (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : Apply.Ops m authorityId) (intent : Intent) (authorize : Intent → Seal → Bool) :
    f (runM ops intent authorize) = runM (ops.map f) intent authorize := by
  simp only [runM, Apply.Ops.map, h.map_bind, map_inspectM f h]
  congr 1; funext res
  cases res with
  | refused => exact h.map_pure Result.refused
  | recorded k => exact h.map_pure (Result.recorded k)
  | proposed ev next =>
    simp only [h.map_bind]
    congr 1; funext ok
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_pure]

/-- Running `ReaderT` on `runM` applies the environment uniformly to inspection
and transfer callbacks. -/
public theorem runM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {authorityId : String} (ops : Apply.Ops (ReaderT ρ m) authorityId)
    (intent : Intent) (authorize : Intent → Seal → Bool) (r : ρ) :
    (runM ops intent authorize).run r =
      runM (ops.map fun {_} x => x.run r) intent authorize :=
  map_runM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl))
    ops intent authorize

/-- Lifting an underlying effect into `ExceptT` preserves `runM`. -/
public theorem runM_exceptT_lift {ε : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {authorityId : String} (ops : Apply.Ops m authorityId)
    (intent : Intent) (authorize : Intent → Seal → Bool) :
    (runM (ops.map (MonadLift.monadLift : ∀ {α}, m α → ExceptT ε m α)) intent authorize).run =
      Except.ok <$> runM ops intent authorize := by
  rw [← map_runM MonadLift.monadLift Cslib.IsMonadHom.monadLift ops intent authorize]
  rfl

/-- Pure trace events for `JoinedRetry.runM`. -/
public inductive TraceEvent where
  | confirm
  | lookupReceipt
  | authority
  | observeSeal
  | quiescent
  | unused
  | transfer
  deriving DecidableEq, Repr

/-- Pure execution trace for `JoinedRetry.runM`. -/
public abbrev Trace := List TraceEvent

/-- Pure `StateT Trace Id` instance for `JoinedRetry.runM`. -/
@[expose] public def traceApplyOps {authorityId : String}
    (confirm : Option (Descriptor × Authorized.Assignment))
    (receipt : Option GrantRecovery.Result)
    (authority : Authorized.Entry)
    (ev : Option Seal) (quiescent unused transfer : Bool) :
    Apply.Ops (StateT Trace Id) authorityId where
  inspect := {
    confirm := fun tr => (confirm, tr ++ [.confirm])
    lookupReceipt := fun _ tr => (receipt, tr ++ [.lookupReceipt])
    authority := fun _ tr => (authority, tr ++ [.authority])
    observeSeal := fun _ _ tr => (ev, tr ++ [.observeSeal])
    quiescent := fun _ tr => (quiescent, tr ++ [.quiescent])
    unused := fun _ tr => (unused, tr ++ [.unused])
  }
  transfer := fun _ _ _ tr => (transfer, tr ++ [.transfer])

private theorem stateT_id_bind {σ α β : Type} (x : StateT σ Id α) (f : α → StateT σ Id β)
    (s : σ) : (x >>= f) s = f (x s).1 (x s).2 := rfl

private theorem stateT_id_pure {σ α : Type} (a : α) (s : σ) :
    (pure a : StateT σ Id α) s = (a, s) := rfl

private theorem exceptT_stateT_bind {ε σ α β : Type}
    (x : ExceptT ε (StateT σ Id) α) (f : α → ExceptT ε (StateT σ Id) β) (s : σ) :
    (x >>= f).run s = match x.run s with
      | (.ok a, u) => (f a).run u
      | (.error e, u) => (.error e, u) := by
  change (x.run >>= fun | .ok a => (f a).run | .error e => pure (.error e)) s = _
  rw [stateT_id_bind]
  cases hx : x.run s with
  | mk res u => cases res <;> rfl

private theorem exceptT_run_map_stateT {ε σ α : Type} (x : StateT σ Id α) (s : σ) :
    (ExceptT.lift x : ExceptT ε (StateT σ Id) α).run s = (.ok (x s).1, (x s).2) := rfl

/-- Replaying an existing successor grant stops immediately after
`lookupReceipt` and never touches `authority`, `observeSeal`, `quiescent`,
`unused`, or `transfer`. -/
public theorem trace_recorded {authorityId : String}
    (intent : Intent) (authorize : Intent → Seal → Bool)
    (prior next : Descriptor) (encoded : String)
    (authority : Authorized.Entry)
    (ev : Option Seal) (quiescent unused transfer : Bool)
    (hsucc : intent.successor prior = .ok (next, encoded)) (tr : Trace) :
    (runM (traceApplyOps (authorityId := authorityId)
      (some (prior, intent.assignment)) (some (.recorded (.granted (intent.assignment + 1))))
      authority ev quiescent unused transfer) intent authorize).run tr =
      (.recorded (intent.assignment + 1), tr ++ [.confirm, .lookupReceipt]) := by
  have _ := next
  simp [runM, inspectM, traceApplyOps, hsucc, StateT.run, stateT_id_bind, stateT_id_pure,
    List.append_assoc]

/-- Failing to observe a seal stops before `quiescent`, `unused`, and `transfer`. -/
public theorem trace_missing_seal {authorityId : String}
    (intent : Intent) (authorize : Intent → Seal → Bool)
    (prior next : Descriptor) (encoded : String)
    (hexact : prior.authority = authorityId)
    (hsucc : intent.successor prior = .ok (next, encoded))
    (quiescent unused transfer : Bool) (tr : Trace) :
    (runM (traceApplyOps (authorityId := authorityId)
      (some (prior, intent.assignment)) none (.pending (some intent.assignment))
      none quiescent unused transfer) intent authorize).run tr =
      (.refused, tr ++ [.confirm, .lookupReceipt, .authority, .observeSeal]) := by
  have _ := next
  simp [runM, inspectM, traceApplyOps, hsucc, hexact, StateT.run, stateT_id_bind, stateT_id_pure,
    List.append_assoc]

/-- A failing `observeSeal` in `ExceptT` propagates immediately without invoking
`quiescent`, `unused`, or `transfer`. -/
public theorem trace_observeSeal_error {authorityId : String}
    (intent : Intent) (authorize : Intent → Seal → Bool)
    (prior next : Descriptor) (encoded : String)
    (hexact : prior.authority = authorityId)
    (hsucc : intent.successor prior = .ok (next, encoded))
    (err : String) (tr : Trace) :
    let base := traceApplyOps (authorityId := authorityId)
      (some (prior, intent.assignment)) none (.pending (some intent.assignment))
      none true true true
    let ops : Apply.Ops (ExceptT String (StateT Trace Id)) authorityId :=
      { base.map MonadLift.monadLift with
        inspect := { base.inspect.map MonadLift.monadLift with
          observeSeal := fun _ _ => ExceptT.mk (fun s => (.error err, s)) } }
    (runM ops intent authorize).run.run tr =
      (.error err, tr ++ [.confirm, .lookupReceipt, .authority]) := by
  have _ := next
  unfold runM inspectM
  simp only [Apply.Ops.map, Ops.map, traceApplyOps, hexact, hsucc, ↓reduceIte, dite_eq_left,
    MonadLift.monadLift, StateT.run, ExceptT.mk, exceptT_stateT_bind, exceptT_run_map_stateT]
  simp [ExceptT.run, List.append_assoc]

end Hydra.Controller.NamedEvaluationConsumer.JoinedRetry
