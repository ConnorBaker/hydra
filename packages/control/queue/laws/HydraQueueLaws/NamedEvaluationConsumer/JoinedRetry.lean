module

public import HydraQueue.NamedEvaluationConsumer
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraAdmission.RemoteEvaluationWork.Quiescence
public import HydraAuthorityLaws.Execution.RequestResolution.Retirement
public import HydraFoundation.Config
public import HydraNixApi.ExecutionPolicy
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import HydraFoundationProof.WP
import all HydraQueue.NamedEvaluationConsumer
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
import all HydraAdmission.RemoteEvaluationWork.Quiescence
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraAdmission.RemoteEvaluationWork
import all HydraEvaluationApi.Prelaunch
import all HydraEvaluationApi.ExecutionEvidence
import all HydraAuthorityLaws.Execution.RequestResolution

namespace Hydra.Controller.NamedEvaluationConsumer

section Direct
open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork Hydra.WP Std.WP
set_option experimental.vcgen true

/-- A protected direct success alone takes the waiting branch. This visit
returns at the seal observation, without calling either settlement port. -/
public theorem direct_waits {id : JournalAuthority.Id} {route : Protected ε id}
    {store : ResourceReservation.Store} {call : GrantCall} {assignment : Authorized.Assignment}
    {work : Descriptor} {decode : ExecutionDecoder} {profile : Lean.Json} {s u t : World} {n join}
    (decoded : NamedCapacity.interpret call.request.descriptor = .ok work)
    (same : work.authority = id.val) (claimant : call.request.claimant = route.claimant)
    (receipt : store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) u)
    (read : observeSeal decode (.bound route same) call assignment u =
      .ok (.ok (some ⟨call, assignment, work, ⟨n, .completed⟩, join⟩)) t)
    (binding : Lean.Json.parse work.profileBinding = .ok profile)
    {descriptor : Option Lean.Json}
    (parsed : Hydra.Config.decodeObj profile (Hydra.Config.optField · "bindingDescriptor") = .ok descriptor)
    (direct : ExecutionPolicy.requiresJoin descriptor = .ok false) :
    advance decode store (.bound route) call assignment (·.quiescent false) false s = .ok () t := by
  let evidence : Seal := ⟨call, assignment, work, ⟨n, .completed⟩, join⟩
  have checked : checkedUsing NamedCapacity.interpret store.authority (.bound route) call s =
      .ok (.ok ⟨work, .bound route same, assignment⟩) u := by
    unfold checkedUsing; simp only [decoded]
    refine Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨work, s, EIO.pure_eq _ s, ?_⟩
    simp only [Endpoint.check, Endpoint.claimant, same, ↓reduceDIte, claimant, beq_self_eq_true, ↓reduceIte]
    exact Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨_, u, Hydra.WP.ExceptT.lift_ok_iff.mpr receipt, EIO.pure_eq _ u⟩
  have waiting : evidence.quiescent false t = .ok false t := by apply Triple.ok_of; unfold Seal.quiescent; dsimp only [evidence]; vcgen <;> simp_all
  have stalled : NamedCapacity.settleSupersededWithPolicy decode store (.bound route) call assignment
      (·.quiescent false) false none s = .ok (.ok (.awaitingQuiescence evidence)) t := by
    unfold NamedCapacity.settleSupersededWithPolicy
    refine Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨⟨work, .bound route same, assignment⟩, u, checked, ?_⟩
    dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
    refine Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨.ok (some evidence), t, Hydra.WP.ExceptT.lift_ok_iff.mpr read, ?_⟩
    dsimp only; rw [ite_eq_right (show ¬(IetsJournal.TerminalOutcome.completed == Prelaunch.outcome) = true by decide)]
    exact Hydra.WP.ExceptT.lift_ok_iff.mpr (by apply Triple.ok_of; unfold settleSeal; vcgen <;> simp_all [evidence])
  apply Triple.ok_of; unfold advance advanceWithPolicy; vcgen <;> simp_all

end Direct

namespace JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Replacing every reservation writer leaves inspection unchanged.
Read callbacks still need their provider contracts. -/
public theorem independent_of_writers (decode : ExecutionDecoder)
    (store : ResourceReservation.Store) (other : ReservedStore)
    {id : JournalAuthority.Id} (route : Protected E id)
    (q : Seal → IO Bool) (intent : Intent) (authorize : Intent → Seal → Bool) :
    inspect decode { store with authority := { store.authority with
        reserve := other.reserve, grant := other.grant,
        resolve := other.resolve, release := other.release } }
      route q intent authorize =
    inspect decode store route q intent authorize := by
  rfl

/-- Exact reads along the proposing path, in execution order. Neither a
read of the old receipt nor the stamp establishes a current physical hold. -/
public theorem proposed {id : JournalAuthority.Id} {decode : ExecutionDecoder}
    {store : ResourceReservation.Store} {route : Protected E id} {q : Seal → IO Bool}
    {intent : Intent} {authorize : Intent → Seal → Bool} {evidence : Seal} {call : GrantCall} {s t : World}
    (ran : inspect decode store route q intent authorize s = .ok (.proposed evidence call) t) :
    ∃ (prior next : Descriptor) (encoded : String) (a b c d e : World), ∃ exact : prior.authority = id.val,
      NamedCapacity.confirm store (.bound route) intent.old s = .ok (.ok (prior, intent.assignment)) a ∧
      intent.successor prior = .ok (next, encoded) ∧ call = intent.call encoded ∧
      store.authority.lookupGrantReceipt call.key call.operation call.request a = .ok none b ∧
      store.authority.authority call.key b = .ok (.pending (some intent.assignment)) c ∧
      observeSeal decode (descriptor := prior) (.bound route exact) intent.old intent.assignment c = .ok (.ok (some evidence)) d ∧
      (∃ code diagnostic, evidence.terminal.outcome = .commandFailed code diagnostic) ∧
      evidence.joined.isSome = true ∧ authorize intent evidence = true ∧ q evidence d = .ok true e ∧
      route.reader.reader.readPage next.attempt 0 1 e = .ok .unknown t := by
  apply Triple.of_ok ran; unfold inspect; vcgen <;> try (exfalso; grind)
  subst_vars; obtain ⟨heq, hcall⟩ := Inspection.proposed.inj (by assumption : Inspection.proposed _ _ = Inspection.proposed evidence _)
  cases heq; rw [← hcall]
  have hjoin : evidence.joined.isSome = true ∧ authorize intent evidence = true := by
    simpa [Bool.and_eq_true] using (by assumption : (evidence.joined.isSome && authorize intent evidence) = true)
  exact ⟨_, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, rfl, ‹_›, ‹_›, ‹_›, ⟨_, _, ‹_›⟩, hjoin.1, hjoin.2, ‹_›, ‹_›⟩

open Hydra Hydra.RequestResolution

/-- The predecessor report retains the entire charged grant as provenance.
Its times must come from the provider. -/
@[expose] public def Intent.report (i : Intent) (input : Time) (started : Option Time) :
    Attempt UInt64 GrantCall Time :=
  ⟨i.old.key, i.old.request.claimant, i.assignment, i.old, input, started⟩

/-- Interpret a proposed retry in the execution and decision histories.
The provider must relate authorization to its actual failure policy and
supply the matching worker/work binding and physical history. The pending
stamp and operation freshness must still hold at comparison. This is an
abstract successor step, without a claim of atomicity across observations. -/
public theorem grants_successor {id : JournalAuthority.Id} {decode : ExecutionDecoder}
    {store : ResourceReservation.Store} {route : Protected E id} {q : Seal → IO Bool}
    {i : Intent} {authorize : Intent → Seal → Bool} {evidence : Seal} {call : GrantCall} {s t : World}
    (ran : inspect decode store route q i authorize s = .ok (.proposed evidence call) t)
    {Principal Demand Time Reference : Type} [Preorder Time] [DecidableEq Reference]
    (request : Request Principal Demand Time) (policy : Policy Principal Demand UInt64 GrantCall Time Reference Seal)
    (input : Time) (started : Option Time)
    (abstains : authorize i evidence = true → ¬policy.establishesFailure
      { request with key := i.old.key } (i.report input started) evidence)
    (execution : ExecutionAuthority.State Context)
    (history : { h : Evidenced.State UInt64 UInt64 String Reference // execution.authority = h.authority.authority })
    (placement : ExecutionAuthority.Policy Context Owner Worker Work Resource)
    (held : (i.old.key, i.assignment) ∈ execution.reservation.held) (quiet : execution.phase (i.old.key, i.assignment) = .quiescent)
    (pending : execution.authority i.old.key = .pending (some i.assignment)) (fresh : history.val.authority.records (i.old.key, i.nextOperation) = none)
    (eligible : ExecutionAuthority.Admissible placement (execution.advance (i.old.key, i.assignment) .settle) (i.old.key, i.assignment.succ)) :
    let old := (i.old.key, i.assignment); let next := (call.key, i.assignment.succ)
    let settled := Request.settleJoined { request with key := i.old.key } policy (i.report input started) (.failure evidence) execution old history
    let physical := settled.1.install next call.request.expected; let logical := settled.2.2.grant call.key call.operation call.request
    ExecutionAuthority.Step placement settled.1 physical ∧
      (logical.1, logical.2.authority.authority) = (.recorded (.granted next.2), physical.authority) ∧
      old ∉ physical.reservation.held ∧ next ∈ physical.reservation.held ∧ physical.phase old = .settled := by
  obtain ⟨_, _, encoded, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _, allowed, _⟩ := proposed ran
  apply Request.settleJoined_grants_successor _ _ _ _ _ _ _ placement held quiet _
    pending i.nextOperation (i.call encoded).request rfl fresh eligible
  exact .inr (by simp [Request.propose, Request.admits, abstains allowed])

/-! ### Apply and refusal laws -/

variable {id : JournalAuthority.Id} {decode : ExecutionDecoder}
  {store : ResourceReservation.Store} {route : Protected E id}
  {q : Seal → IO Bool} {i : Intent} {authorize : Intent → Seal → Bool}
  {transfer : Transfer} {s t : World} {n : Authorized.Assignment}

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
  apply Triple.of_ok ran; unfold run; vcgen <;> try (exfalso; grind)
  · subst_vars; cases (Result.transferred.inj (by assumption)); rfl
  · subst_vars
    obtain ⟨_, _, encoded, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _, allowed, _⟩ :=
      proposed (by assumption : inspect decode store route q i authorize s = .ok (.proposed _ _) _)
    exact ⟨_, i.call encoded, _, ‹_›, allowed, rfl, rfl, rfl, ‹_›⟩

/-- Replaying an observed grant never invokes the turnover callback and
preserves the final observation state. -/
public theorem recorded (seen : inspect decode store route q i authorize s = .ok (.recorded n) t) :
    run decode store route q i authorize transfer s = .ok (.recorded n) t := by
  apply Triple.ok_of; unfold run; vcgen <;> grind

/-- Returning to the same grant operations and assignment after a lost
reply needs only the two exact receipt observations. It does not require
ownership of either charge or another call to the journal. -/
public theorem replay {prior next : Descriptor} {encoded : String} {u : World}
    (confirmed : NamedCapacity.confirm store (.bound route) i.old s = .ok (.ok (prior, i.assignment)) u)
    (prepared : i.successor prior = .ok (next, encoded))
    (receipt : store.authority.lookupGrantReceipt i.old.key i.nextOperation (i.call encoded).request u =
      .ok (some (.recorded (.granted i.assignment.succ))) t) :
    run decode store route q i authorize transfer s = .ok (.recorded i.assignment.succ) t := by
  apply recorded; apply Triple.ok_of; unfold inspect; vcgen <;> dsimp +zetaDelta at * <;> grind [Intent.call]

/-- Before any successor receipt, recover the exact original grant and read
its attributed journal. A rejected or open read, an unsupported
terminal kind, or a joined failure that the retained instruction rejects
ends the retry at the journal observation. No check of a successor journal,
quiescence, or turnover runs. The other branches retain their own semantics,
including a replay that obtains the exact successor receipt first. -/
public theorem refused_at_predecessor {prior next : Descriptor} {encoded : String} {a b c : World}
    {result : Except (Error E) (Option Seal)} (exact : prior.authority = id.val)
    (confirmed : NamedCapacity.confirm store (.bound route) i.old s = .ok (.ok (prior, i.assignment)) a)
    (prepared : i.successor prior = .ok (next, encoded))
    (absent : store.authority.lookupGrantReceipt i.old.key i.nextOperation (i.call encoded).request a = .ok none b)
    (pending : store.authority.authority i.old.key b = .ok (.pending (some i.assignment)) c)
    (seen : observeSeal decode (descriptor := prior) (.bound route exact) i.old i.assignment c = .ok result t)
    (rejected : ∀ evidence code diagnostic,
      result = .ok (some evidence) → evidence.terminal.outcome = .commandFailed code diagnostic →
      (evidence.joined.isSome && authorize i evidence) = false) :
    run decode store route q i authorize transfer s = .ok .refused t := by
  apply Triple.ok_of; unfold run inspect; vcgen <;> (try dsimp +zetaDelta at *) <;> grind [Intent.call]

/-- A failed protected read propagates its error and the state at that cut.
No later retry operation, including turnover, is called on this path. -/
public theorem predecessor_read_failed {prior next : Descriptor} {encoded : String}
    {a b c : World} {cause : IO.Error} (exact : prior.authority = id.val)
    (confirmed : NamedCapacity.confirm store (.bound route) i.old s = .ok (.ok (prior, i.assignment)) a)
    (prepared : i.successor prior = .ok (next, encoded))
    (absent : store.authority.lookupGrantReceipt i.old.key i.nextOperation (i.call encoded).request a = .ok none b)
    (pending : store.authority.authority i.old.key b = .ok (.pending (some i.assignment)) c)
    (seen : observeSeal decode (descriptor := prior) (.bound route exact) i.old i.assignment c = .error cause t) :
    run decode store route q i authorize transfer s = .error cause t := by
  apply Triple.error_of; unfold run inspect; vcgen <;> (try dsimp +zetaDelta at *) <;> grind [Intent.call]

end

/-- Operation names can recur at another request. A journal excludes both
the exact invocation-attempt pair and reuse of a producer token, even if
the former owner has already released its charge. -/
public theorem available_iff (owners : List (GrantCall × Descriptor)) (next : GrantCall) (work : Descriptor) :
    available owners next work = true ↔
      ∀ other prior, (other, prior) ∈ owners →
        (other.key, other.operation) ≠ (next.key, next.operation) ∧
        (prior.authority = work.authority → prior.attempt ≠ work.attempt ∧ prior.operation ≠ work.operation) := by
  simp [available, collision, List.all_eq_true, ← imp_iff_not_or]

/-- Provider obligation at the comparison inside this transfer, not at
the earlier journal read. Supply the reservation inventory at that cut.
A postulated empty list does not establish coverage of any writer. -/
@[expose] public def Guarded (transfer : Transfer)
    (inventory : World → World → List (GrantCall × Descriptor)) : Prop :=
  ∀ old assignment next u v, transfer old assignment next u = .ok true v →
    ∃ work, NamedCapacity.interpret next.request.descriptor = .ok work ∧ available (inventory u v) next work = true

/-- A fresh result excludes a collision with every owner covered by the
guard. Include a concurrent winner even if no Start has reached its journal.
An unobserved writer requires separate coordination. -/
public theorem transferred_excludes
    (ran : run decode store route q i authorize transfer s = .ok (.transferred n) t)
    {inventory : World → World → List (GrantCall × Descriptor)} (guarded : Guarded transfer inventory) :
    ∃ evidence next work u,
      inspect decode store route q i authorize s = .ok (.proposed evidence next) u ∧
      transfer i.old i.assignment next u = .ok true t ∧
      NamedCapacity.interpret next.request.descriptor = .ok work ∧
      ∀ other prior, (other, prior) ∈ inventory u t →
        (other.key, other.operation) ≠ (i.old.key, i.nextOperation) ∧
        (prior.authority = work.authority → prior.attempt ≠ work.attempt ∧ prior.operation ≠ work.operation) := by
  obtain ⟨_, evidence, next, u, inspected, _, key, operation, _, applied⟩ := transferred ran
  obtain ⟨work, decoded, free⟩ := guarded _ _ _ _ _ applied
  refine ⟨evidence, next, work, u, inspected, applied, decoded, ?_⟩
  rw [← key, ← operation]; exact (available_iff _ _ _).mp free

/-- The `IO` inspection `inspect` agrees with `inspectM` on the concrete store
and journal callbacks. -/
public theorem inspect_eq_inspectM {id : JournalAuthority.Id} (decode : ExecutionDecoder)
    (store : ResourceReservation.Store) (route : Protected E id)
    (quiescent : Seal → IO Bool) (intent : Intent) (authorize : Intent → Seal → Bool) :
    inspect decode store route quiescent intent authorize =
      inspectM {
        confirm := Except.toOption <$> NamedCapacity.confirm store (.bound route) intent.old
        lookupReceipt := fun call => store.authority.lookupGrantReceipt call.key call.operation call.request
        authority := store.authority.authority
        observeSeal := fun prior exact => (·.toOption.join) <$>
          observeSeal decode (descriptor := prior) (.bound route exact) intent.old intent.assignment
        quiescent := quiescent
        unused := fun attempt => (fun | .unknown => true | _ => false) <$> route.reader.reader.readPage attempt 0 1
      } intent authorize := by
  unfold inspect inspectM; simp only [map_eq_pure_bind, bind_assoc, pure_bind, Except.toOption]
  congr 1; funext res; rcases res with _ | ⟨prior, recorded⟩; · rfl
  by_cases hrec : recorded = intent.assignment <;> simp only [hrec, ↓reduceIte]
  cases intent.successor prior with
  | error => rfl
  | ok nextPair =>
    dsimp only; congr 1; funext receipt; rcases receipt with _ | r
    · dsimp only; congr 1; funext auth; split <;> first | rfl | (
        by_cases exact : prior.authority = ↑id
        · simp only [dite_eq_left exact]; congr 1; funext obs; rcases obs with _ | _ | ev <;> try rfl
          simp only [Option.join, Option.bind_some, id_eq]; cases ev.terminal.outcome <;> try rfl
          dsimp only; by_cases hallow : (ev.joined.isSome && authorize intent ev) = true <;>
            simp only [hallow, Bool.false_eq_true, ↓reduceIte]
          apply congrArg (Bind.bind (quiescent ev)); funext qres; cases qres <;> first | rfl |
            (apply congrArg (Bind.bind (route.reader.reader.readPage nextPair.1.attempt 0 1)); funext pageRes; cases pageRes <;> rfl)
        · simp only [dite_eq_right exact])
    · cases r <;> first | rfl | (rename_i rec; cases rec <;> rfl)

/-- The `IO` runner `run` agrees with `runM`. -/
public theorem run_eq_runM {id : JournalAuthority.Id} (decode : ExecutionDecoder)
    (store : ResourceReservation.Store) (route : Protected E id)
    (quiescent : Seal → IO Bool) (intent : Intent) (authorize : Intent → Seal → Bool) (transfer : Transfer) :
    run decode store route quiescent intent authorize transfer =
      runM {
        inspect := {
          confirm := Except.toOption <$> NamedCapacity.confirm store (.bound route) intent.old
          lookupReceipt := fun call => store.authority.lookupGrantReceipt call.key call.operation call.request
          authority := store.authority.authority
          observeSeal := fun prior exact => (·.toOption.join) <$>
            observeSeal decode (descriptor := prior) (.bound route exact) intent.old intent.assignment
          quiescent := quiescent
          unused := fun attempt => (fun | .unknown => true | _ => false) <$> route.reader.reader.readPage attempt 0 1 }
        transfer := transfer
      } intent authorize := by
  unfold run runM; rw [inspect_eq_inspectM]; rfl

/-- Translating `JoinedRetry.Ops` through a monad homomorphism commutes with `inspectM`. -/
public theorem map_inspectM {m n : Type → Type} [Monad m] [Monad n]
    {authorityId : String} (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : Ops m authorityId) (intent : Intent) (authorize : Intent → Seal → Bool) :
    f (inspectM ops intent authorize) = inspectM (ops.map f) intent authorize := by
  simp only [inspectM, Ops.map, h.map_bind]
  congr 1; funext optConf; rcases optConf with _ | ⟨prior, recorded⟩; · exact h.map_pure _
  by_cases hrec : recorded = intent.assignment <;> simp only [hrec, ↓reduceIte]; swap; · exact h.map_pure _
  cases intent.successor prior with
  | error => exact h.map_pure _
  | ok _ =>
    simp only [h.map_bind]; congr 1; funext receipt; rcases receipt with _ | r
    · simp only [h.map_bind]; congr 1; funext auth; split <;> first | exact h.map_pure _ | (
        by_cases exact : prior.authority = authorityId
        · simp only [dite_eq_left exact, h.map_bind]; congr 1; funext optEv; rcases optEv with _ | ev; · exact h.map_pure _
          cases hterm : ev.terminal.outcome <;> simp only [hterm] <;>
            first | exact h.map_pure _ | (by_cases hallow : (ev.joined.isSome && authorize intent ev) = true <;>
              simp only [hallow, Bool.false_eq_true, ↓reduceIte, h.map_bind])
          · congr 1; funext quiet; cases quiet <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_bind, h.map_pure]
            congr 1; funext free; cases free <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_pure]
          · exact h.map_pure _
        · simp only [dite_eq_right exact, h.map_pure])
    · cases r <;> first | exact h.map_pure _ | (rename_i rec; cases rec <;> exact h.map_pure _)

/-- Translating `JoinedRetry.Apply.Ops` through a monad homomorphism commutes with `runM`. -/
public theorem map_runM {m n : Type → Type} [Monad m] [Monad n]
    {authorityId : String} (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : Apply.Ops m authorityId) (intent : Intent) (authorize : Intent → Seal → Bool) :
    f (runM ops intent authorize) = runM (ops.map f) intent authorize := by
  simp only [runM, Apply.Ops.map, h.map_bind, map_inspectM f h]; congr 1; funext res
  cases res <;> simp only [h.map_bind, h.map_pure]; congr 1; funext ok; cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_pure]

/-- Running `ReaderT` on `runM` applies the environment uniformly to inspection
and transfer callbacks. -/
public theorem runM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {authorityId : String} (ops : Apply.Ops (ReaderT ρ m) authorityId)
    (intent : Intent) (authorize : Intent → Seal → Bool) (r : ρ) :
    (runM ops intent authorize).run r = runM (ops.map fun {_} x => x.run r) intent authorize :=
  map_runM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops intent authorize

/-- Lifting an underlying effect into `ExceptT` preserves `runM`. -/
public theorem runM_exceptT_lift {ε : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {authorityId : String} (ops : Apply.Ops m authorityId) (intent : Intent) (authorize : Intent → Seal → Bool) :
    (runM (ops.map (MonadLift.monadLift : ∀ {α}, m α → ExceptT ε m α)) intent authorize).run = Except.ok <$> runM ops intent authorize := by
  rw [← map_runM MonadLift.monadLift Cslib.IsMonadHom.monadLift ops intent authorize]; rfl

/-- Pure trace events for `JoinedRetry.runM`. -/
public inductive TraceEvent where
  | confirm | lookupReceipt | authority | observeSeal | quiescent | unused | transfer
  deriving DecidableEq, Repr

/-- Pure execution trace for `JoinedRetry.runM`. -/
public abbrev Trace := List TraceEvent

/-- Pure `StateT Trace Id` instance for `JoinedRetry.runM`. -/
@[expose] public def traceApplyOps {authorityId : String} (confirm : Option (Descriptor × Authorized.Assignment))
    (receipt : Option GrantRecovery.Result) (authority : Authorized.Entry)
    (ev : Option Seal) (quiescent unused transfer : Bool) : Apply.Ops (StateT Trace Id) authorityId where
  inspect := {
    confirm := fun tr => (confirm, tr ++ [.confirm]), lookupReceipt := fun _ tr => (receipt, tr ++ [.lookupReceipt])
    authority := fun _ tr => (authority, tr ++ [.authority]), observeSeal := fun _ _ tr => (ev, tr ++ [.observeSeal])
    quiescent := fun _ tr => (quiescent, tr ++ [.quiescent]), unused := fun _ tr => (unused, tr ++ [.unused]) }
  transfer := fun _ _ _ tr => (transfer, tr ++ [.transfer])

/-- Replaying an existing successor grant stops immediately after
`lookupReceipt` and never touches `authority`, `observeSeal`, `quiescent`,
`unused`, or `transfer`. -/
public theorem trace_recorded {authorityId : String} (intent : Intent) (authorize : Intent → Seal → Bool)
    (prior next : Descriptor) (encoded : String) (authority : Authorized.Entry)
    (ev : Option Seal) (quiescent unused transfer : Bool)
    (hsucc : intent.successor prior = .ok (next, encoded)) (tr : Trace) :
    (runM (traceApplyOps (authorityId := authorityId)
      (some (prior, intent.assignment)) (some (.recorded (.granted (intent.assignment + 1))))
      authority ev quiescent unused transfer) intent authorize).run tr =
      (.recorded (intent.assignment + 1), tr ++ [.confirm, .lookupReceipt]) := by
  simp [runM, inspectM, traceApplyOps, hsucc, StateT.run, bind, pure, StateT.bind, StateT.pure, List.append_assoc]

/-- Failing to observe a seal stops before `quiescent`, `unused`, and `transfer`. -/
public theorem trace_missing_seal {authorityId : String} (intent : Intent) (authorize : Intent → Seal → Bool)
    (prior next : Descriptor) (encoded : String) (hexact : prior.authority = authorityId)
    (hsucc : intent.successor prior = .ok (next, encoded)) (quiescent unused transfer : Bool) (tr : Trace) :
    (runM (traceApplyOps (authorityId := authorityId)
      (some (prior, intent.assignment)) none (.pending (some intent.assignment))
      none quiescent unused transfer) intent authorize).run tr =
      (.refused, tr ++ [.confirm, .lookupReceipt, .authority, .observeSeal]) := by
  simp [runM, inspectM, traceApplyOps, hsucc, hexact, StateT.run, bind, pure, StateT.bind, StateT.pure, List.append_assoc]

private theorem exceptT_stateT_bind {ε σ α β : Type}
    (x : ExceptT ε (StateT σ Id) α) (f : α → ExceptT ε (StateT σ Id) β) (s : σ) :
    (x >>= f).run s = match x.run s with | (.ok a, u) => (f a).run u | (.error e, u) => (.error e, u) := by
  change (x.run >>= fun | .ok a => (f a).run | .error e => pure (.error e)) s = _
  cases hx : x.run s with | mk res u => cases res <;> simp [bind, pure, StateT.bind, StateT.pure, hx]

private theorem exceptT_run_map_stateT {ε σ α : Type} (x : StateT σ Id α) (s : σ) :
    (ExceptT.lift x : ExceptT ε (StateT σ Id) α).run s = (.ok (x s).1, (x s).2) := rfl

/-- A failing `observeSeal` in `ExceptT` propagates immediately without invoking
`quiescent`, `unused`, or `transfer`. -/
public theorem trace_observeSeal_error {authorityId : String} (intent : Intent) (authorize : Intent → Seal → Bool)
    (prior next : Descriptor) (encoded : String) (hexact : prior.authority = authorityId)
    (hsucc : intent.successor prior = .ok (next, encoded)) (err : String) (tr : Trace) :
    let base := traceApplyOps (authorityId := authorityId)
      (some (prior, intent.assignment)) none (.pending (some intent.assignment)) none true true true
    let ops : Apply.Ops (ExceptT String (StateT Trace Id)) authorityId :=
      { base.map MonadLift.monadLift with
        inspect := { base.inspect.map MonadLift.monadLift with
          observeSeal := fun _ _ => ExceptT.mk (fun s => (.error err, s)) } }
    (runM ops intent authorize).run.run tr = (.error err, tr ++ [.confirm, .lookupReceipt, .authority]) := by
  unfold runM inspectM
  simp only [Apply.Ops.map, Ops.map, traceApplyOps, hexact, hsucc, ↓reduceIte, dite_eq_left,
    MonadLift.monadLift, StateT.run, ExceptT.mk, exceptT_stateT_bind, exceptT_run_map_stateT]
  simp [ExceptT.run, List.append_assoc]

end JoinedRetry

end Hydra.Controller.NamedEvaluationConsumer
