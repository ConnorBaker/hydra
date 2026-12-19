module
import HydraAdmissionLaws.ReservationGrantTrace
public import HydraAdmission.LiveAdmission
public import HydraAuthorityLaws.Execution.InvocationHistory
import HydraFoundationProof.WP
import all HydraAdmission.LiveAdmission
import all HydraAdmission.PreparedGrant
import all HydraAdmission.ReservationGrantTrace
public import HydraAuthoritySession.Protocol.ReservationGrant
import all HydraAuthoritySession.Protocol.ReservationGrant
import all HydraCompletionApi.GrantRecovery
import all HydraAuthority.CompletionJournal
import all HydraCompletionApi.AuthorizedCompletion
import all HydraAuthorityLaws.Execution.InvocationHistory
import all HydraAuthorityLaws.Execution.ConcurrentGrants
public import HydraAdmissionLaws.LiveAdmission
public import HydraAdmissionLaws.PreparedGrant

/-!
# Recovery after a prepared comparison loses its reply

The live wrapper reserves a generation before submitting the proposal.
The two calls can straddle concurrent work. The provider must associate
the runtime events with the selected invocations, protect the comparison
and interpret the serving observations in one authority. These proofs
do not establish permission to submit, physical capacity or progress.
-/

namespace Hydra.Controller.GrantRecoveryTrace
open Hydra.Completion
open Hydra.Controller
open Hydra.GrantProposal (Call)
open Hydra.Protocol.ReservationGrant (planner exchange_trace endpointLts)
open Hydra.Controller.ReservationGrantTrace (Run)
open Hydra.Completion.GrantRecovery (Receipt)
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld
variable {Op Worker Work : Type}

/-- The authority wrapper in live admission. The reserve and grant have
separate IO boundaries and can observe different states. -/
@[expose] public def reserving (a : ReservedStore Op Worker Work) : ReservedStore Op Worker Work :=
  { a with grant := fun key op request => do
      a.reserve key
      a.grant key op request }

/-- Live admission passes precisely this wrapper to reconciliation.
Selection, authorization and the decision to submit remain separate. -/
public theorem live [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]
    (j : GrantProposalJournal.Journal Op Worker Work) (a : ReservedStore Op Worker Work)
    capacity inventory choose authorize waitNext observe observer refinePlan
    (eligible : Option (IO (Call Op Worker Work → IO Bool)) := none) :
    ∃ plan, LiveAdmission.runUsing j a capacity inventory choose authorize waitNext observe observer refinePlan eligible =
      AdmissionLoop.runPass j (reserving a) plan authorize waitNext observe := by
  have hguard : LiveAdmission.Routes.guard (pure fun _ => true) authorize = authorize := by
    funext call submit s
    rw [LiveAdmission.Routes.guard_run]
    have hp : (pure (fun _ : Call Op Worker Work => true) : IO (LiveAdmission.Routes Op Worker Work)) s =
        .ok (fun _ => true) s := by
      apply Triple.ok_of
      set_option experimental.vcgen true in
      vcgen
    rw [hp]
    rfl
  unfold LiveAdmission.runUsing reserving
  rw [hguard]
  exact ⟨_, rfl⟩

variable {j : GrantProposalJournal.Journal Op Worker Work} {a : ReservedStore Op Worker Work}
  {c : Call Op Worker Work} {s u v t : Token} {e : IO.Error}

section
set_option experimental.vcgen true

private theorem base_pure {α : Type} (x : α) (s : Token) :
    (pure x : BaseIO α) s = ⟨x, s⟩ := by
  apply Triple.BaseIO_of
  vcgen

private theorem base_bind {α β : Type} (x : BaseIO α) (f : α → BaseIO β) (s : Token) :
    (x >>= f) s = f (x s).val (x s).state := by
  cases hx : x s with
  | mk a t =>
    cases hf : f a t with
    | mk b u =>
      apply Triple.BaseIO_of
      vcgen <;> grind

private theorem run_at (store : ReservedStore Op Worker Work) (call : Call Op Worker Work)
    (s : Token) :
    let r := ReservationGrantTrace.run store call s
    ((store.grant call.key call.operation call.request).toBaseIO s =
      ⟨r.val.result, r.state⟩) ∧
      r.val.retries = #[] ∧
      (ReservationGrantTrace.data r.val).action = store.grant call.key call.operation call.request := by
  let action := store.grant call.key call.operation call.request
  let raw := action.toBaseIO s
  have hrun : ReservationGrantTrace.run store call s =
      ⟨(ReservationGrantTrace.representation call).2 ⟨action, #[], raw.val⟩, raw.state⟩ := by
    unfold ReservationGrantTrace.run ReservationGrantTrace.submit
    rw [base_bind, base_pure]
    rfl
  exact ⟨by simp only [hrun, Run.result, ReservationGrantTrace.data, Equiv.symm_apply_apply]; rfl,
    by simp only [hrun, Run.retries, ReservationGrantTrace.data, Equiv.symm_apply_apply],
    by simp only [hrun, ReservationGrantTrace.data, Equiv.symm_apply_apply]; rfl⟩

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem bind_error {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {e : ε} {s t : Token} :
    (x >>= f) s = .error e t ↔ x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t := by
  constructor
  · intro h
    apply Triple.of_error h
    vcgen <;> grind
  · rintro (hx | ⟨a, u, hx, hf⟩)
    · rw [EIO.bind_of_error _ hx]
    · rw [EIO.bind_of_ok _ hx, hf]

end

/-- The wrapper may report a cut even if it never called grant. -/
public theorem cut_iff :
    (reserving a).grant c.key c.operation c.request u = .error e t ↔
      a.reserve c.key u = .error e t ∨
        ∃ v, a.reserve c.key u = .ok () v ∧ a.grant c.key c.operation c.request v = .error e t := by
  rw [show (reserving a).grant c.key c.operation c.request =
      (a.reserve c.key >>= fun _ => a.grant c.key c.operation c.request) from rfl]
  apply bind_error.trans
  exact or_congr Iff.rfl ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

/-- This submission does not attempt local settlement on a cut.
Its planner reports precisely one attempt and no definitive reply. -/
public theorem interrupted (prepared : j.prepare c s = .ok .pending u)
    (cut : (reserving a).grant c.key c.operation c.request u = .error e t) :
    let r := (ReservationGrantTrace.run (reserving a) c u).val
    PreparedGrant.run j (reserving a) c s = ⟨.submitted r none, t⟩ ∧
      r.result = .error e ∧ r.events = [.call c, .transportCut c] ∧ r.phase = .uncertain c := by
  obtain ⟨spec, retries, _⟩ := run_at (reserving a) c u
  rw [EIO.toBaseIO_eq_error.mpr cut] at spec
  obtain ⟨ans, finish⟩ := ST.Out.mk.inj spec
  refine ⟨?_, ans.symm, ?_, ?_⟩
  · simp only [PreparedGrant.run, base_bind, base_pure, EIO.toBaseIO_eq_ok.mpr prepared, ← ans, ← finish]
  · rw [Run.events, retries, ← ans]
    rfl
  · rw [Run.phase, ← ans]
    rfl

/-- Invert an uncertain submission at the public preparation entry point.
The reserve/grant distinction needs the wrapper's intermediate evidence. -/
public theorem uncertain_iff :
    (∃ trace : Run c, PreparedGrant.run j (reserving a) c s = ⟨.submitted trace none, t⟩ ∧
      trace.result = .error e) ↔
      ∃ u, j.prepare c s = .ok .pending u ∧
        (reserving a).grant c.key c.operation c.request u = .error e t := by
  constructor
  · rintro ⟨trace, sent, lost⟩
    simp only [PreparedGrant.run, base_bind] at sent
    cases prepared : j.prepare c s with
    | error => rw [EIO.toBaseIO_eq_error.mpr prepared] at sent; dsimp only at sent; rw [base_pure] at sent; cases sent
    | ok p u =>
      rw [EIO.toBaseIO_eq_ok.mpr prepared] at sent
      cases p with
      | conflict | settled => dsimp only at sent; rw [base_pure] at sent; cases sent
      | pending =>
        refine ⟨u, rfl, ?_⟩
        have spec := (run_at (reserving a) c u).1
        dsimp only at sent
        rw [base_bind] at sent
        generalize (ReservationGrantTrace.run (reserving a) c u).val.result = result at sent
        rcases result with _ | (_ | (_ | _ | _)) <;> simp only [base_bind, base_pure] at sent <;> cases sent
        all_goals
          rw [lost] at spec
          cases eq : (reserving a).grant c.key c.operation c.request u with
          | ok _ _ => rw [EIO.toBaseIO_eq_ok.mpr eq] at spec; cases spec
          | error _ _ => rw [EIO.toBaseIO_eq_error.mpr eq] at spec; cases spec; rfl
  · rintro ⟨u, prepared, cut⟩
    obtain ⟨sent, result, _⟩ := interrupted prepared cut
    exact ⟨_, sent, result⟩

/-- An explicit in-process retry invokes the same wrapper, preserving its
original store, proposal and error. It does not settle the caller journal. -/
public theorem retry_at {s' t' : Token} {answer : GrantRecovery.Result}
    (cut : (reserving a).grant c.key c.operation c.request u = .error e t)
    (reply : (reserving a).grant c.key c.operation c.request s' = .ok (.grant answer) t') :
    let first := (ReservationGrantTrace.run (reserving a) c u).val
    ∃ second : Run c, first.retry s' = ⟨some second, t'⟩ ∧
      second.retries = #[.uncertain e] ∧ second.result = .ok (.grant answer) ∧
      second.events = [.call c, .transportCut c, .call c, .response c (.grant answer)] ∧
      second.phase = .answered c answer ∧ ∀ z, second.retry z = ⟨none, z⟩ := by
  obtain ⟨spec, retries, origin⟩ := run_at (reserving a) c u
  rw [EIO.toBaseIO_eq_error.mpr cut] at spec
  obtain ⟨ans, _⟩ := ST.Out.mk.inj spec
  let action := (reserving a).grant c.key c.operation c.request
  let second : Run c := (ReservationGrantTrace.representation c).2
    ⟨action, #[.uncertain e], .ok (.grant answer)⟩
  have saved : second.retries = #[.uncertain e] := by
    simp [second, Run.retries, ReservationGrantTrace.data]
  have result : second.result = .ok (.grant answer) := by
    simp [second, Run.result, ReservationGrantTrace.data]
  refine ⟨second, ?_, saved, result, ?_, ?_, ?_⟩
  · simp only [Run.retry, ← ans, origin, retries, ReservationGrantTrace.submit, base_bind, base_pure]
    erw [base_bind, base_pure]
    erw [base_bind, base_pure]
    dsimp only [second]
    rw [EIO.toBaseIO_eq_ok.mpr reply]
    rfl
  · rw [Run.events, saved, result]
    rfl
  · rw [Run.phase, result]
    rfl
  · intro z
    rw [Run.retry, result]
    dsimp only
    exact base_pure none z

variable [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]

/-- Reopening a pending preparation and reading an original comparison
attempts local settlement exactly once, preserving even a settlement error. -/
public theorem looked_up {receipt : Receipt}
    (pending : j.lookup c.key c.operation s = .ok (.pending c) u)
    (found : a.lookupGrantReceipt c.key c.operation c.request u =
      .ok (some (.recorded receipt)) v) :
    let settle := (j.settle c (.grant (.recorded receipt))).toBaseIO v
    PreparedGrant.recoverReceipt j (reserving a) c s =
      ⟨.lookedUp (.ok (some (.recorded receipt))) (some settle.val), settle.state⟩ := by
  simp only [PreparedGrant.recoverReceipt, base_bind, base_pure, EIO.toBaseIO_eq_ok.mpr pending, ne_eq,
    not_true_eq_false, ↓reduceIte, reserving, EIO.toBaseIO_eq_ok.mpr found]

open ConcurrentGrants (Invocation Schedule Agrees)
open Hydra.InvocationHistory (completion Explains)

/-- One reserve and one unanswered grant among other invocation occurrences.
The deployment associates these exact occurrences with the actual port calls. -/
public abbrev Visit (Op Worker Work : Type) :=
  Invocation (Journal.Command Op Worker Work) Journal.Reply

/-- One chosen serialization through the lost comparison. The reserve
returned before the grant began. Other commands can intervene. -/
public structure Ordered (c : Call Op Worker Work) where
  /-- All submitted occurrences supplied by the provider for this prefix. -/
  calls : List (Visit Op Worker Work)
  /-- Serialized operations before reservation. -/
  earlier : List (Visit Op Worker Work)
  /-- Position of the reserve call. -/
  start : Nat
  /-- Its confirmation. -/
  confirmed : Nat
  /-- Operations serialized between the two actions. -/
  between : List (Visit Op Worker Work)
  /-- Start position of the unanswered grant. -/
  sent : Nat
  /-- Grant begins after the reservation answer. -/
  precedence : confirmed < sent

namespace Ordered
variable (o : Ordered c)

/-- A common order up to the moment before the comparison. -/
@[expose] public def prior : List (Visit Op Worker Work) :=
  o.earlier ++ [⟨o.start, .reserve c.key, some (o.confirmed, .reserved)⟩] ++ o.between

/-- The comparison occurred even though its caller obtained no receipt. -/
@[expose] public def order : List (Visit Op Worker Work) :=
  o.prior ++ [⟨o.sent, .grant c.key c.operation c.request, none⟩]

/-- Interpret the prefix before comparison, including any intervening work. -/
@[expose] public def before : GrantRecovery.State Op Worker Work :=
  Journal.recover (o.prior.map Invocation.call)

/-- Both successful and refused comparisons produce receipts. -/
@[expose] public def receipt : Receipt :=
  (o.before.authority.assign c.key c.request.expected).1.elim .rejected .granted

/-- Provider evidence of the comparison, protection, and the particular
serving cut. An IO error alone cannot establish this evidence. -/
public structure Covered (served : Journal Op Worker Work) : Prop where
  /-- Occurrence multiplicity and response precedence. -/
  schedule : Schedule o.calls o.order
  /-- The selected order explains definitive responses from one state. -/
  agrees : Agrees completion .empty o.order
  /-- The operation identity is unused when the comparison occurs. -/
  fresh : o.before.records (c.key, c.operation) = none
  /-- Protection covers the comparison and the observed writer serves
  an extension. Physical fencing and durability must be established outside. -/
  retained : o.order.map Invocation.call <+: served

variable {o} {served : Journal Op Worker Work}

/-- The original comparison determines the lookup and exact replay at
the served cut, even if current assignment authority has changed. -/
public theorem Covered.historical (h : o.Covered served) :
    Explains completion .empty o.calls (o.order.map Invocation.call) ∧
    ⟨o.start, .reserve c.key, some (o.confirmed, .reserved)⟩ ∈ o.calls ∧
    ⟨o.sent, .grant c.key c.operation c.request, none⟩ ∈ o.calls ∧
    served.recover.lookupGrantReceipt c.key c.operation c.request = some (.recorded o.receipt) ∧
    served.recover.grant c.key c.operation c.request = (.recorded o.receipt, served.recover) := by
  have first := o.before.fresh_grant_record c.key c.operation c.request h.fresh
  obtain ⟨suffix, rfl⟩ := h.retained
  have mem : (⟨o.sent, .grant c.key c.operation c.request, none⟩ : Visit Op Worker Work) ∈ o.calls :=
    h.schedule.occurrences.1 (by simp [order])
  have post : Journal.recover (o.order.map Invocation.call) =
      (o.before.grant c.key c.operation c.request).2 := by
    rw [order, List.map_append, List.map_singleton]
    exact congrArg Prod.snd (Journal.commit_refines (o.prior.map Invocation.call)
      (.grant c.key c.operation c.request))
  have preserved := Journal.steps_of_append (o.order.map Invocation.call) suffix
  rw [post] at preserved
  have later := GrantRecovery.State.records_survive_steps preserved first
  exact ⟨⟨_, h.schedule, h.agrees, rfl⟩, h.schedule.occurrences.1 (by simp [order, prior]),
    mem, GrantRecovery.State.lookupGrantReceipt_recorded _ _ _ _ _ later,
    GrantRecovery.State.replay _ _ _ _ _ later⟩
end Ordered

variable {o : Ordered c} {served : Journal Op Worker Work}

/-- The comparison projection of a successful authority call. Capacity
can prevent a fresh comparison. Existing records are classified first. -/
@[expose] public def observes (history : Journal Op Worker Work)
    (call : Call Op Worker Work) (answer : ReservedGrant.Result) : Prop :=
  answer = .grant (history.recover.grant call.key call.operation call.request).1 ∨
    (answer = .reservationRefused ∧ history.recover.records (call.key, call.operation) = none)

/-- After a confirmed preparation, reserve and unconfirmed grant, a
replacement may find the same pending proposal. An authoritative reread
then attempts settlement with the historical receipt. -/
public theorem recover {j' : GrantProposalJournal.Journal Op Worker Work}
    {a' : ReservedStore Op Worker Work} {s' u' v' : Token}
    (prepared : j.prepare c s = .ok .pending u)
    (reserved : a.reserve c.key u = .ok () v)
    (lost : a.grant c.key c.operation c.request v = .error e t)
    (h : o.Covered served)
    (pending : j'.lookup c.key c.operation s' = .ok (.pending c) u')
    (read : a'.lookupGrantReceipt c.key c.operation c.request u' =
      .ok (served.recover.lookupGrantReceipt c.key c.operation c.request) v') :
    ∃ first : Run c,
      PreparedGrant.run j (reserving a) c s = ⟨.submitted first none, t⟩ ∧
      first.result = .error e ∧ first.events = [.call c, .transportCut c] ∧
      (planner (observes served)).MTr (.ready c) first.events (.uncertain c) ∧
      let settle := (j'.settle c (.grant (.recorded o.receipt))).toBaseIO v'
      PreparedGrant.recoverReceipt j' (reserving a') c s' =
        ⟨.lookedUp (.ok (some (.recorded o.receipt))) (some settle.val), settle.state⟩ := by
  have cut := cut_iff (a := a) (c := c) |>.mpr (.inr ⟨v, reserved, lost⟩)
  obtain ⟨sent, result, events, phase⟩ := interrupted prepared cut
  obtain ⟨_, _, _, found, _⟩ := h.historical
  rw [found] at read
  refine ⟨_, sent, result, events, ?_, looked_up pending read⟩
  rw [← phase]
  apply Run.plannerTrace
  simp [events]

/-- Independently of caller-journal recovery, a deliberate in-process
retry uses the same store and proposal. The answered session recovers
the first comparison. The replay leaves the modeled grant state unchanged. -/
public theorem retry {s' u' t' : Token} {answer : ReservedGrant.Result}
    (initial : a.reserve c.key u = .ok () v)
    (lost : a.grant c.key c.operation c.request v = .error e t)
    (h : o.Covered served)
    (reserved : a.reserve c.key s' = .ok () u')
    (heard : a.grant c.key c.operation c.request u' = .ok answer t')
    (interpreted : observes served c answer) :
    let first := (ReservationGrantTrace.run (reserving a) c u).val
    ∃ second : Run c, first.retry s' = ⟨some second, t'⟩ ∧
      second.events = [.call c, .transportCut c, .call c, .response c (.grant (.recorded o.receipt))] ∧
      second.result = .ok (.grant (.recorded o.receipt)) ∧
      (planner (observes served)).MTr (.ready c) second.events (.answered c (.recorded o.receipt)) ∧
      (∀ z, second.retry z = ⟨none, z⟩) ∧
      served.recover.grant c.key c.operation c.request = (.recorded o.receipt, served.recover) ∧
      ∃ final, endpointLts.MTr
        (Protocol.ReservationGrant.initial (observes served) c (.proposal c))
        [.com .planner .authority (.proposal c : Protocol.ReservationGrant.Value (Call Op Worker Work)),
         .com .authority .planner (.response (.grant (.recorded o.receipt)) : Protocol.ReservationGrant.Value (Call Op Worker Work))] final ∧
        final.store .planner () = .response (.grant (.recorded o.receipt)) ∧
        ∀ role, final.net role = .nil := by
  have cut := cut_iff (a := a) (c := c) |>.mpr (.inr ⟨v, initial, lost⟩)
  obtain ⟨_, _, _, found, replay⟩ := h.historical
  have eq : answer = .grant (.recorded o.receipt) := by
    rcases interpreted with eq | ⟨_, absent⟩
    · rw [eq, replay]
    · have none := (served.recover.lookupGrantReceipt_eq_none_iff c.key c.operation c.request).mpr absent
      rw [found] at none
      cases none
  subst answer
  have reply : (reserving a).grant c.key c.operation c.request s' =
      .ok (.grant (.recorded o.receipt)) t' :=
    bind_ok.mpr ⟨(), _, reserved, heard⟩
  obtain ⟨second, actual, _, result, events, phase, done⟩ := retry_at cut reply
  refine ⟨second, actual, events, result, ?_, done, replay, exchange_trace _ _ _ _ interpreted⟩
  rw [← phase]
  apply Run.plannerTrace
  simpa [events] using interpreted

/-- Recover a dispatch only at a current pending assignment. The deployment
must relate the actual read to the same served cut and hold observation.
Explaining the whole cut supplies invocation provenance for a successor
operation that need not appear in the earlier protected prefix. -/
public theorem dispatch {key : Key} {assignment : Nat} {calls : List (Visit Op Worker Work)}
    (explained : Explains completion .empty calls served)
    (pending : served.recover.authority key = .pending (some assignment))
    (held : Nat → Bool)
    (read : a.dispatch key s =
      .ok ((served.recover.pendingDispatch key).filter fun d => held d.assignment) t) :
    ∃ op req, (∃ i ∈ calls, i.call = .grant key op req) ∧
      served.recover.records (key, op) = some ⟨req, .granted assignment⟩ ∧
      a.dispatch key s = .ok (if held assignment then
        some ⟨op, req.claimant, assignment, req.descriptor⟩ else none) t := by
  obtain ⟨op, req, recorded, dispatch⟩ := served.pending_dispatch_of_recover key assignment pending
  have invoked := InvocationHistory.receipt_invoked explained
    (served.recover.lookupGrantReceipt_recorded _ _ _ _ recorded)
  refine ⟨op, req, invoked, recorded, ?_⟩
  rw [read, dispatch]
  rfl

/-- Recomputing a comparison for a reused operation can report rejection
although replay must recover the original successful assignment. Both
attempts in this example lost their replies. -/
public theorem freshness_matters :
    let key : Key := ⟨3, 4⟩
    let c : Call Nat Unit Unit := ⟨key, 0, ⟨(), none, ()⟩⟩
    let reserve : Visit Nat Unit Unit := ⟨0, .reserve key, some (1, .reserved)⟩
    let first : Visit Nat Unit Unit := ⟨2, .grant key 0 c.request, none⟩
    let retry : Visit Nat Unit Unit := ⟨3, .grant key 0 c.request, none⟩
    let o : Ordered c := ⟨[reserve, first, retry], [], 0, 1, [first], 3, by decide⟩
    Schedule o.calls o.order ∧ Agrees completion .empty o.order ∧
      o.receipt = .rejected ∧
      (Journal.recover (o.order.map Invocation.call)).lookupGrantReceipt key 0 c.request =
        some (.recorded (.granted 0)) := by
  intro key c reserve first retry o
  refine ⟨⟨?_, ?_, ⟨fun _ => true, ?_⟩, ?_⟩, ?_, rfl, rfl⟩
  all_goals simp [o, Ordered.order, Ordered.prior, reserve, first, retry, c, Agrees]
  rfl

end Hydra.Controller.GrantRecoveryTrace
