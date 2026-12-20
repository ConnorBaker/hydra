module

public import HydraAuthority.SharedAdmission
public import HydraAuthorityLaws.Execution.StandingObligation
public import HydraSemantics.TwoStageLedger
public import HydraEvaluationLaws.Execution.CausalAdmission
public import HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Capacity
import all HydraAuthority.SharedAdmission
import all HydraAuthority.WorkerExecution
import all HydraAuthorityLaws.Execution.StandingObligation
import all HydraEvaluationLaws.Execution.CausalAdmission
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraCompletionApi.ReservedGrant

/-! Check the finite roster against a standing-obligation cut, then use
the existing charged authority to admit one execution on behalf of its
remaining subscribers. -/

namespace Hydra.SharedAdmission.Ledger

open Completion StandingObligation GrantProposal WorkerExecution
open Hydra.Semantics

variable {P O I W D : Type} (ledger : Ledger P O I W D)

/-- Registration checks every field of the prepared call. -/
public theorem registered [DecidableEq I] [DecidableEq W] [DecidableEq D]
    {call : Call I W D} {entries : List (Subscriber P O × Call I W D)}
    (ok : register call entries = some ledger) :
    ledger.execution = call ∧ ledger.members = entries.map Prod.fst ∧
    ledger.withdrawn = [] ∧ ∀ pair ∈ entries, pair.2 = call := by
  simp only [register] at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨rfl, rfl, rfl, by simpa using h.2.2.2.2⟩
  · contradiction

variable [DecidableEq O] (receipts : List (Key × O))

/-- At a cut where all and only the recorded, open occurrences supporting
this execution are registered, filter out the withdrawn generations and
the exact accepted receipts. The complete cut is an adapter obligation. -/
public theorem reasons_iff {Work : Type} (policy : Policy O Work)
    (journal : TwoStageLedger.Journal (Key × O)) (now : Nat) (work : Work)
    (complete : ∀ r, r ∈ ledger.members.map (fun s => (s.key, s.occurrence)) ↔
      r ∈ journal.occurred ∧ policy.opens r ≤ now ∧ now < policy.expires r ∧
        (r, work) ∈ policy.supports)
    (paid : ∀ r, r ∈ receipts ↔ r ∈ journal.acknowledged) (r : Key × O) :
    r ∈ ledger.reasons receipts ↔
      r ∈ liveReasons policy journal now {k | k ∉ ledger.withdrawn} work := by
  simp only [reasons, List.mem_filter, decide_eq_true_eq, complete, paid, liveReasons,
    Set.mem_ofPred_eq, TwoStageLedger.Journal.recover, TwoStageLedger.Journal.pending, Set.mem_sdiff]
  tauto

/-- Under that correspondence, pending revocation requires both
permission and absence of any live reason at the effect. -/
public theorem revoke_iff {Work : Type} {policy : Policy O Work}
    {journal : TwoStageLedger.Journal (Key × O)} {now : Nat} {work : Work}
    (exactCut : ∀ r, r ∈ ledger.reasons receipts ↔
      r ∈ liveReasons policy journal now {k | k ∉ ledger.withdrawn} work)
    (interrupt : Bool) :
    (ledger.check receipts interrupt).2 = .quiescent ↔
      interrupt = true ∧ liveReasons policy journal now {k | k ∉ ledger.withdrawn} work = ∅ := by
  have empty : ledger.reasons receipts = [] ↔
      liveReasons policy journal now {k | k ∉ ledger.withdrawn} work = ∅ := by
    rw [List.eq_nil_iff_forall_not_mem, Set.eq_empty_iff_forall_notMem]
    simp only [exactCut]
  unfold check
  split <;> cases interrupt <;> simp_all [Phase.advance]

/-- One authenticated withdrawal removes exactly that generation's
reasons, even on replay. A surviving occurrence keeps the original call. -/
public theorem withdraw_iff [DecidableEq P] (s : Subscriber P O) (member : s ∈ ledger.members)
    (r : Key × O) :
    r ∈ (ledger.withdraw s.key s.owner).reasons receipts ↔
      r ∈ ledger.reasons receipts ∧ r.1 ≠ s.key := by
  have own : (ledger.members.any fun m => decide (m.key = s.key ∧ m.owner = s.owner)) = true :=
    List.any_eq_true.mpr ⟨s, member, by simp⟩
  unfold withdraw
  split
  · simp [reasons, and_assoc, and_comm]
  · rename_i gone
    simp only [reasons, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨h, fun eq => gone ⟨eq ▸ h.2.1, own⟩⟩, And.left⟩

omit [DecidableEq O] in
/-- Without a matching authenticated owner and generation the ledger
stays unchanged. -/
public theorem refused [DecidableEq P] (key : Key) (owner : P)
    (unknown : ∀ s ∈ ledger.members, ¬ (s.key = key ∧ s.owner = owner)) :
    ledger.withdraw key owner = ledger := by
  unfold withdraw
  split
  · rename_i h
    obtain ⟨s, member, ok⟩ := List.any_eq_true.mp h.2
    exact (unknown s member (of_decide_eq_true ok)).elim
  · rfl

open CausalAdmission

variable {R : Type} [Fintype R]
  (group : Ledger P O Nat Nat (ReservedGrant.Placement Attempt Work Work))

/-- One authority comparison. A candidate from an earlier check cannot
bypass the current demand check or change the bound execution. -/
@[expose] public def compareGrant (s : Scope R) (c : Candidate) :
    Option (ReservedGrant.Result × Scope R) :=
  if (group.check receipts false).1 = some c.call then some (submit s c) else none

/-- A stale offer cannot enter admission after withdrawal of the last
reason, nor can it substitute another call. -/
public theorem suppressed (s : Scope R) (c : Candidate)
    (stale : group.reasons receipts = [] ∨ group.execution ≠ c.call) :
    group.compareGrant receipts s c = none := by
  unfold compareGrant check
  split <;> simp_all

/-- A live sibling after withdrawal keeps a pending launch and the
original grant. Losing that grant reply and submitting again returns the
same receipt with exactly the same state, including all competing holds. -/
public theorem survivor [DecidableEq P]
    {s : Scope R} {c : Candidate} (bound : group.execution = c.call)
    (a : Subscriber P O) (member : a ∈ group.members) (b : Key × O)
    (other : b.1 ≠ a.key) (live : b ∈ group.reasons receipts) (ready : Ready s c) :
    let remaining := group.withdraw a.key a.owner
    let granted := (submit s c).2
    b ∈ remaining.reasons receipts ∧ remaining.check receipts true = (some c.call, .pending) ∧
      remaining.compareGrant receipts s c = some (.grant (.recorded (.granted 0)), granted) ∧
      granted.reservation.held = insert (c.key, 0) s.reservation.held ∧
      remaining.compareGrant receipts granted c = some (.grant (.recorded (.granted 0)), granted) := by
  intro remaining granted
  have kept := (group.withdraw_iff receipts a member b).mpr ⟨live, other⟩
  have same : remaining.execution = c.call := by
    unfold remaining withdraw
    split <;> exact bound
  have retry (flag : Bool) : remaining.check receipts flag = (some c.call, .pending) := by
    rw [check, ite_eq_right (List.ne_nil_of_mem kept), same]
  obtain ⟨ok, installed, held, _⟩ := admit ready
  refine ⟨kept, retry true, ?_, held, ?_⟩
  · simp only [compareGrant, retry, ↓reduceIte, Option.some.injEq]
    exact Prod.ext ok rfl
  · simp only [compareGrant, retry, ↓reduceIte, Option.some.injEq]
    exact granted.replay Context.limit Context.charge authorize eligible c.key c.operation
      c.call.request (.granted 0) installed.1

/-- Two subscribers. The first owner's withdrawal and delayed receipt
spare the second, even with equal occurrence tokens. Lose the grant reply
and retry. After the second withdrawal a stale submission would still fit
the original scope, but the admission check suppresses it. -/
public theorem two_generations [DecidableEq P] {s : Scope R} {c : Candidate}
    (a b : Subscriber P O) (other : b.key ≠ a.key)
    (opened : register c.call [(a, c.call), (b, c.call)] = some group)
    (ready : Ready s c) :
    let ack := [(a.key, a.occurrence)]
    let granted := (submit s c).2
    let remaining := group.withdraw a.key a.owner
    let final := remaining.withdraw b.key b.owner
    (b.key, b.occurrence) ∈ remaining.reasons ack ∧
      remaining.check ack true = (some c.call, .pending) ∧
      remaining.compareGrant ack s c = some (.grant (.recorded (.granted 0)), granted) ∧
      granted.reservation.held = insert (c.key, 0) s.reservation.held ∧
      remaining.compareGrant ack granted c = some (.grant (.recorded (.granted 0)), granted) ∧
      final.check ack true = (none, .quiescent) ∧ final.check ack false = (none, .pending) ∧
      (submit s c).1 = .grant (.recorded (.granted 0)) ∧ final.compareGrant ack s c = none := by
  intro ack granted remaining final
  obtain ⟨bound, members, active, _⟩ := group.registered opened
  have ma : a ∈ group.members := by simp [members]
  have mb : b ∈ remaining.members := by
    unfold remaining withdraw
    split <;> simp [members]
  have hb : (b.key, b.occurrence) ∈ group.reasons ack := by
    simp [reasons, members, active, ack, other]
  obtain ⟨kept, pending, ok, held, replay⟩ :=
    survivor ack group bound a ma _ other hb ready
  have empty : final.reasons ack = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r h
    obtain ⟨prev, neB⟩ := (remaining.withdraw_iff ack b mb r).mp h
    obtain ⟨old, neA⟩ := (group.withdraw_iff ack a ma r).mp prev
    simp [reasons, members] at old
    rcases old.1 with rfl | rfl
    · exact neA rfl
    · exact neB rfl
  refine ⟨kept, pending, ok, held, replay, ?_, ?_, (admit ready).1, final.suppressed ack s c (.inl empty)⟩
  · rw [check, ite_eq_left empty]
    rfl
  · rw [check, ite_eq_left empty]
    rfl

section Interruption

/-- The key and dispatch of the closed group's initial assignment. A
matching handle alone does not establish a grant or permission to stop. -/
@[expose] public def binding : Key × GrantRecovery.Dispatch I W D :=
  (ledger.execution.key, ⟨ledger.execution.operation, ledger.execution.request.claimant,
    0, ledger.execution.request.descriptor⟩)

variable [DecidableEq I] [DecidableEq W] [DecidableEq D]

/-- Recheck the exact binding, current reasons and separate permission to
interrupt at the effect. The authority supplies the phase and protects
this comparison against concurrent changes. No charge is released. -/
@[expose] public def interrupt (observed : Key × GrantRecovery.Dispatch I W D)
    (allowed : Bool) (phase : Phase) : Phase :=
  if observed = ledger.binding ∧ allowed ∧ ledger.reasons receipts = []
    then phase.advance (.revoke : Event Unit)
    else phase

/-- Interrupting a shared execution never changes whether its identity is charged. -/
public theorem interrupt_holds_iff (observed : Key × GrantRecovery.Dispatch I W D)
    (allowed : Bool) (phase : Phase) :
    (ledger.interrupt receipts observed allowed phase).holds ↔ phase.holds := by
  unfold interrupt
  split
  · cases phase <;> simp [Phase.holds, Phase.advance]
  · exact Iff.rfl

/-- Another grant cannot borrow this group's permission to interrupt. -/
public theorem interrupt_mismatch {observed : Key × GrantRecovery.Dispatch I W D}
    (different : observed ≠ ledger.binding) (allowed : Bool) (phase : Phase) :
    ledger.interrupt receipts observed allowed phase = phase := by
  simp [interrupt, different]

/-- On the original pending permission this extends the admission check. -/
public theorem interrupt_pending (allowed : Bool) :
    ledger.interrupt receipts ledger.binding allowed .pending =
      (ledger.check receipts allowed).2 := by
  cases allowed <;> by_cases empty : ledger.reasons receipts = [] <;>
    simp [interrupt, check, empty]

/-- Across all phases, a permitted interruption test agrees with the
independently authorized active set exactly when both tests agree on
emptiness at the effect. This comparison does not cover later changes. -/
public theorem interrupt_iff {Work : Type} (policy : Policy O Work)
    (journal : TwoStageLedger.Journal (Key × O)) (now : Nat) (active : Set Key) (work : Work)
    (allowed : Bool) :
    (∀ phase, ledger.interrupt receipts ledger.binding allowed phase =
      reconcile (allowed = true) (owing policy journal now) active work phase) ↔
    (allowed = true → (ledger.reasons receipts = [] ↔
      liveReasons policy journal now active work = ∅)) := by
  have absent : work ∉ (owing policy journal now).image active ↔
      liveReasons policy journal now active work = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    constructor
    · rintro h ⟨k, o⟩ ⟨live, due⟩
      exact h ⟨k, live, o, due⟩
    · rintro h ⟨k, live, o, due⟩
      exact h (k, o) ⟨live, due⟩
  simp only [interrupt, reconcile, absent, true_and]
  cases allowed
  · simp
  · simp only [true_and, forall_const]
    constructor
    · intro same
      specialize same .pending
      split at same <;> split at same <;> simp_all [Phase.advance]
    · intro eq phase
      simp only [eq]

/-- Both rosters register the same prepared call and the same subscriber
keys and occurrences. Replay the same withdrawals by the first owner and
the same delayed receipt. Changing only the second owner's identity changes
the required interruption, invisible even with the complete dispatch. -/
public theorem owner_matters :
    let call : Call UInt64 UInt64 String := ⟨⟨17, 0⟩, 13, ⟨2, none, "build"⟩⟩
    let a : Subscriber Bool Unit := ⟨⟨5, 1⟩, false, ()⟩
    let b (owner : Bool) : Subscriber Bool Unit := ⟨⟨5, 2⟩, owner, ()⟩
    let initial (owner : Bool) :=
      (register call [(a, call), (b owner, call)]).get (by decide +revert)
    let effect (owner : Bool) := ((initial owner).withdraw a.key a.owner).withdraw (b owner).key a.owner
    let ack := [(a.key, a.occurrence)]
    let next (owner : Bool) := (effect owner).interrupt ack (effect owner).binding true
    (effect true).binding = (effect false).binding ∧
      (effect true).reasons ack = [((b true).key, ())] ∧
      next true .pending = .pending ∧ next true .active = .active ∧
      next false .pending = .quiescent ∧ next false .active = .stopping ∧
      (next false .active).holds ∧ (next false .pending).holds ∧
      ¬ Function.FactorsThrough next (fun owner => (effect owner).binding) := by
  intro call a b initial effect ack next
  have still : (effect true).reasons ack = [((b true).key, ())] := rfl
  have gone : (effect false).reasons ack = [] := rfl
  have kept (phase : Phase) : next true phase = phase := by
    simp [next, interrupt, still]
  have stopped (phase : Phase) :
      next false phase = phase.advance (.revoke : Event Unit) := by
    simp [next, interrupt, gone]
  refine ⟨rfl, still, kept _, kept _, stopped _, stopped _, ?_, ?_, ?_⟩
  · rw [stopped]
    exact fun h => nomatch h
  · rw [stopped]
    exact fun h => nomatch h
  · intro factors
    have eq := congrFun (factors (a := true) (b := false) rfl) .pending
    rw [kept, stopped] at eq
    nomatch eq

end Interruption

section Withdrawals

open RequestResolution (Request)

variable {Intent Time : Type*} [DecidableEq P] [DecidableEq I] [DecidableEq W] [DecidableEq D]

/-- Compare the ledger and the original subscriber requests on the same
withdrawals, including denials and retries. Only registered owners need to
agree. Check the initial correspondence against the receipts, service
windows and sharing relation at the effect. The fold changes none of them. -/
public theorem withdrawal_trace {Work : Type}
    (requests : Key → Request P Intent Time)
    (owners : ∀ s ∈ ledger.members, (requests s.key).authorizesWithdrawal s.key s.owner)
    (policy : Policy O Work) (journal : TwoStageLedger.Journal (Key × O)) (now : Nat)
    (active : Set Key) (work : Work)
    (cut : ∀ r, r ∈ ledger.reasons receipts ↔ r ∈ liveReasons policy journal now active work)
    (commands : List (Key × P)) (allowed : Bool) :
    let current := commands.foldl (fun l c => l.withdraw c.1 c.2) ledger
    let remaining := commands.foldl (fun a c => (requests c.1).withdraw c.1 c.2 a) active
    current.binding = ledger.binding ∧
      (∀ r, r ∈ current.reasons receipts ↔ r ∈ liveReasons policy journal now remaining work) ∧
      ∀ phase, current.interrupt receipts ledger.binding allowed phase =
        reconcile (allowed = true) (owing policy journal now) remaining work phase := by
  intro current remaining
  let related := fun (l : Ledger P O I W D) (a : Set Key) =>
    l.binding = ledger.binding ∧ l.members = ledger.members ∧
      ∀ r, r ∈ l.reasons receipts ↔ r ∈ liveReasons policy journal now a work
  have correct : related current remaining := by
    apply List.foldl_rel (r := related) (l := commands)
      (f := fun l c => l.withdraw c.1 c.2)
      (g := fun a c => (requests c.1).withdraw c.1 c.2 a)
      (a := ledger) (b := active) ⟨rfl, rfl, cut⟩
    rintro ⟨k,p⟩ _ l a ⟨bound,members,live⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold withdraw
      split <;> exact bound
    · unfold withdraw
      split <;> exact members
    · intro r
      by_cases known : ∃ s ∈ l.members, s.key = k ∧ s.owner = p
      · obtain ⟨s, hs, rfl, rfl⟩ := known
        have auth := owners s (members ▸ hs)
        rw [l.withdraw_iff receipts s hs, live]
        simp [RequestResolution.Request.withdraw, auth, liveReasons, and_assoc, and_left_comm, and_comm]
      · push Not at known
        rw [l.refused k p (fun s hs pair => known s hs pair.1 pair.2), live]
        by_cases auth : (requests k).authorizesWithdrawal k p
        · have different : r ∈ liveReasons policy journal now a work → r.1 ≠ k := by
            intro keep eq
            obtain ⟨s, hs, key⟩ := List.mem_map.mp (List.mem_filter.mp ((live r).mpr keep)).1
            have sk : s.key = k := (congrArg Prod.fst key).trans eq
            have own := (owners s (members ▸ hs)).2
            rw [sk] at own
            exact known s hs sk (own.trans auth.2.symm)
          simp only [RequestResolution.Request.withdraw, auth, ↓reduceIte, liveReasons,
            Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun h => ⟨⟨h.1, different h⟩, h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
        · rw [RequestResolution.Request.withdrawal_without_authority _ _ _ _ auth]
  obtain ⟨bound, _, live⟩ := correct
  refine ⟨bound, live, ?_⟩
  rw [← bound]
  apply (current.interrupt_iff receipts policy journal now remaining work allowed).mpr
  intro _
  simp only [List.eq_nil_iff_forall_not_mem, Set.eq_empty_iff_forall_notMem, live]

/-- A live flag is enough for the immediate decision but cannot be replayed
through even one withdrawal. Paying only the sibling beforehand changes
the result after the command while leaving the initial decision equal. -/
public theorem withdrawal_needs_reasons :
    let call : Call UInt64 UInt64 String := ⟨⟨17, 0⟩, 13, ⟨2, none, "build"⟩⟩
    let a : Subscriber Bool Unit := ⟨⟨5, 1⟩, false, ()⟩
    let b : Subscriber Bool Unit := ⟨⟨5, 2⟩, true, ()⟩
    let initial := (register call [(a, call), (b, call)]).get (by decide +revert)
    let paid := [(b.key, b.occurrence)]
    let after := initial.withdraw a.key a.owner
    (∀ phase, initial.interrupt [] initial.binding true phase =
      initial.interrupt paid initial.binding true phase) ∧
    after.reasons [] = [(b.key, ())] ∧ after.reasons paid = [] ∧
    after.interrupt [] initial.binding true .active = .active ∧
    after.interrupt paid initial.binding true .active = .stopping := by
  intro call a b initial paid after
  have both : initial.reasons [] = [(a.key, ()), (b.key, ())] := rfl
  have one : initial.reasons paid = [(a.key, ())] := rfl
  have live : after.reasons [] = [(b.key, ())] := rfl
  have gone : after.reasons paid = [] := rfl
  have same : after.binding = initial.binding := rfl
  exact ⟨by simp [interrupt, both, one], live, gone,
    by simp [interrupt, live], by simp [interrupt, gone, same, Phase.advance]⟩

end Withdrawals

open ExecutionAuthority in
/-- The execution authority alone permits revoking a pending start and
then settling its hold, even when a second subscriber still needs that
start. Cancelling for lack of demand requires the separate ledger check. -/
public theorem safe_history_without_interruption_check :
    let call : Call UInt64 UInt64 String := ⟨⟨17, 0⟩, 0, ⟨0, none, "build"⟩⟩
    let a : Subscriber Bool Unit := ⟨⟨5, 1⟩, false, ()⟩
    let b : Subscriber Bool Unit := ⟨⟨5, 2⟩, true, ()⟩
    let group := (register call [(a, call), (b, call)]).get (by decide +revert)
    let remaining := group.withdraw a.key a.owner
    let paid := [(a.key, a.occurrence)]
    let x : ExecutionAuthority.Attempt := (call.key, 0)
    let policy : ExecutionAuthority.Policy Unit Unit UInt64 String Unit :=
      ⟨fun _ => ((), call.request.descriptor), fun _ => call.request.claimant,
       fun _ _ _ => True, fun _ _ _ => True, fun _ _ _ => True, fun _ _ => 1, fun _ _ => 1⟩
    let empty : ExecutionAuthority.State Unit :=
      ⟨⟨∅, ()⟩, Authorized.State.empty, fun _ => .settled⟩
    let ready := {empty with authority := empty.authority.reserve call.key}
    let issued := ready.install x none
    let pending := issued.advance x .begin
    let revoked := pending.advance x .revoke
    let settled := revoked.advance x .settle
    remaining.binding = group.binding ∧ remaining.reasons paid = [(b.key, b.occurrence)] ∧
      remaining.interrupt paid group.binding true (pending.phase x) = .pending ∧
      Safe policy empty ∧ Step policy empty ready ∧ Step policy ready issued ∧
      Step policy issued pending ∧ pending.phase x = .pending ∧
      Step policy pending revoked ∧ revoked.phase x = .quiescent ∧
      revoked.reservation.held = {x} ∧ Step policy revoked settled ∧
      Safe policy settled ∧ settled.reservation.held = ∅ := by
  intro call a b group remaining paid x policy empty ready issued pending revoked settled
  have kept : remaining.reasons paid = [(b.key, b.occurrence)] := rfl
  have initial : Safe policy empty :=
    ⟨fun r => by simp [empty, Capacity.load, policy], fun y => by simp [empty, Phase.holds]⟩
  have reserve : Step policy empty ready := .reserve empty call.key
  have grant : Step policy ready issued := by
    apply Step.grant
    · simp [ready, empty, x, Authorized.State.assign, Authorized.State.reserve, Authorized.State.empty]
    · rw [Admissible.iff]
      exact ⟨by simp [ready, empty], trivial, trivial,
        fun r => by simp [Capacity.load, policy, ready, empty]⟩
  have held : x ∈ issued.reservation.held := by simp [issued, State.install]
  have launch : Step policy issued pending := by
    apply Step.worker _ _ _ held
    refine ⟨by simp [issued, State.install], ?_, held, trivial, trivial, trivial⟩
    simp [issued, State.install, ready, empty, Authorized.State.assign,
      Authorized.State.reserve, Authorized.State.empty, x]
  have phase : pending.phase x = .pending := by
    simp [pending, ExecutionAuthority.State.advance, issued, State.install, Phase.advance]
  have charged : pending.reservation.held = {x} := by
    simp [pending, ExecutionAuthority.State.advance, issued, State.install, ready, empty, Phase.advance]
  have revoke : Step policy pending revoked := .worker pending x .revoke (by simp [charged]) trivial
  have quiet : revoked.phase x = .quiescent := by
    simp [revoked, ExecutionAuthority.State.advance, phase, Phase.advance]
  have still : revoked.reservation.held = {x} := by
    simp [revoked, ExecutionAuthority.State.advance, phase, Phase.advance, charged]
  have finish : Step policy revoked settled := .worker revoked x .settle (by simp [still]) trivial
  have path := (((Relation.ReflTransGen.single reserve).tail grant).tail launch).tail revoke
  exact ⟨rfl, kept, by simp [interrupt, kept, phase], initial, reserve, grant, launch, phase, revoke,
    quiet, still, finish, safe_history policy (path.tail finish) initial,
    by simp [settled, ExecutionAuthority.State.advance, quiet, still, Phase.advance]⟩

section SubscriberReplay

variable [DecidableEq P]

/-- At a fixed cut of recorded occurrences, distinguish an authenticated
withdrawal attempt from a verified receipt for one particular occurrence. -/
public inductive Change (P O : Type) where
  /-- Ask to remove demand for one generation under its recorded owner. -/
  | withdraw (key : Key) (principal : P)
  /-- Present evidence of the required effect for this generation and occurrence. -/
  | acknowledge (key : Key) (occurrence : O)

/-- Withdrawal changes demand but supplies no receipt. Only a known
occurrence can enter the delivery journal's acknowledgements. -/
@[expose] public def applyChange
    (state : Ledger P O I W D × TwoStageLedger.Journal (Key × O)) (change : Change P O) :
    Ledger P O I W D × TwoStageLedger.Journal (Key × O) :=
  match change with
  | .withdraw key principal => (state.1.withdraw key principal, state.2)
  | .acknowledge key occurrence => (state.1, state.2.acknowledge {(key, occurrence)})

omit [DecidableEq O] in
private theorem withdrawn_iff (a : Subscriber P O) (member : a ∈ ledger.members)
    (key : Key) (principal : P) :
    a.key ∈ (ledger.withdraw key principal).withdrawn ↔
      a.key ∈ ledger.withdrawn ∨ (a.key = key ∧ a.owner = principal) := by
  unfold withdraw
  split
  · rename_i valid
    obtain ⟨b, hb, accepted⟩ := List.any_eq_true.mp valid.2
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true accepted
    simp only [List.mem_cons]
    constructor
    · rintro (same | old)
      · have eq := List.inj_on_of_nodup_map ledger.unique member hb same
        exact .inr ⟨same, congrArg Subscriber.owner eq⟩
      · exact .inl old
    · rintro (old | ⟨same, _⟩)
      · exact .inr old
      · exact .inl same
  · rename_i denied
    refine ⟨Or.inl, ?_⟩
    rintro (old | ⟨rfl, rfl⟩)
    · exact old
    by_contra live
    exact denied ⟨live, List.any_eq_true.mpr ⟨a, member, by simp⟩⟩

variable (journal : TwoStageLedger.Journal (Key × O)) (changes : List (Change P O))
    (a : Subscriber P O) (member : a ∈ ledger.members)
    (known : (a.key, a.occurrence) ∈ journal.occurred)

include member known in
omit [DecidableEq O] in
/-- For a registered and recorded occurrence, recovery distinguishes the
owner's exact withdrawal from payment. Each observation depends only on
membership in the replay, so reordering and duplicates are harmless. -/
public theorem subscriber_replay :
    let final := changes.foldl applyChange (ledger, journal)
    final.1.execution = ledger.execution ∧ final.1.members = ledger.members ∧
    (a.key ∈ final.1.withdrawn ↔
      a.key ∈ ledger.withdrawn ∨ .withdraw a.key a.owner ∈ changes) ∧
    ((a.key, a.occurrence) ∈ final.2.recover.acknowledged ↔
      (a.key, a.occurrence) ∈ journal.acknowledged ∨ .acknowledge a.key a.occurrence ∈ changes) := by
  induction changes generalizing ledger journal with
  | nil => simp [TwoStageLedger.Journal.recover]
  | cons change rest ih =>
    rw [List.foldl_cons]
    cases change with
    | withdraw key owner =>
      have same : (ledger.withdraw key owner).execution = ledger.execution ∧
          (ledger.withdraw key owner).members = ledger.members := by
        unfold withdraw
        split <;> exact ⟨rfl, rfl⟩
      have h := ih (ledger.withdraw key owner) journal (same.2.symm ▸ member) known
      simpa [applyChange, same.1, same.2, withdrawn_iff ledger a member, or_assoc] using h
    | acknowledge key token =>
      have h := ih ledger (journal.acknowledge {(key,token)}) member known
      simpa [applyChange, TwoStageLedger.Journal.acknowledge, known, or_assoc] using h

include member known in
/-- Rebuild receipts for this subscriber from the retained journal.
While its exact reason survives, even permission to interrupt the matched
execution leaves every phase alone and the ledger still proposes the original call. -/
public theorem replay_reason [DecidableEq I] [DecidableEq W] [DecidableEq D] :
    let final := changes.foldl applyChange (ledger, journal)
    ∀ paid : List (Key × O),
      ((a.key, a.occurrence) ∈ paid ↔ (a.key, a.occurrence) ∈ final.2.recover.acknowledged) →
      ((a.key, a.occurrence) ∈ final.1.reasons paid ↔
        a.key ∉ ledger.withdrawn ∧ (a.key, a.occurrence) ∉ journal.acknowledged ∧
        .withdraw a.key a.owner ∉ changes ∧ .acknowledge a.key a.occurrence ∉ changes) ∧
      ((a.key, a.occurrence) ∈ final.1.reasons paid →
        final.1.check paid true = (some ledger.execution, .pending) ∧
        ∀ phase, final.1.interrupt paid ledger.binding true phase = phase) := by
  intro final paid exactReceipt
  obtain ⟨bound, members, gone, ack⟩ := ledger.subscriber_replay journal changes a member known
  constructor
  · have listed : (a.key, a.occurrence) ∈ final.1.members.map (fun s => (s.key, s.occurrence)) :=
      List.mem_map.mpr ⟨a, members.symm ▸ member, rfl⟩
    simp only [reasons, List.mem_filter, listed, true_and, decide_eq_true_eq, exactReceipt]
    tauto
  · intro live
    have nonempty := List.ne_nil_of_mem live
    simp [check, interrupt, nonempty]
    exact bound

/-- Every registered generation was withdrawn by its owner or paid for
its own occurrence, either previously or in this replay. -/
public def Discharged : Prop :=
  ∀ m ∈ ledger.members, m.key ∈ ledger.withdrawn ∨ .withdraw m.key m.owner ∈ changes ∨
    (m.key, m.occurrence) ∈ journal.acknowledged ∨ .acknowledge m.key m.occurrence ∈ changes

omit [DecidableEq O] in
private theorem replay_fixed :
    let final := changes.foldl applyChange (ledger, journal)
    final.1.binding = ledger.binding ∧ final.1.members = ledger.members := by
  induction changes generalizing ledger journal with
  | nil => exact ⟨rfl, rfl⟩
  | cons change rest ih =>
    rw [List.foldl_cons]
    cases change with
    | acknowledge key occurrence => exact ih _ _
    | withdraw key principal =>
      have same : (ledger.withdraw key principal).binding = ledger.binding ∧
          (ledger.withdraw key principal).members = ledger.members := by
        unfold withdraw
        split <;> exact ⟨rfl, rfl⟩
      exact ⟨(ih _ _).1.trans same.1, (ih _ _).2.trans same.2⟩

variable [DecidableEq I] [DecidableEq W] [DecidableEq D]

/-- Recover the test for no remaining reasons and, separately, every
receipt. Even a fully withdrawn roster can still be unpaid. -/
public theorem replay_empty_iff
    (recorded : ∀ m ∈ ledger.members, (m.key, m.occurrence) ∈ journal.occurred)
    (paid : List (Key × O))
    (accurate : ∀ m ∈ ledger.members, (m.key, m.occurrence) ∈ paid ↔
      (m.key, m.occurrence) ∈ (changes.foldl applyChange (ledger, journal)).2.recover.acknowledged) :
    let final := changes.foldl applyChange (ledger, journal)
    (final.1.reasons paid = [] ↔ ledger.Discharged journal changes) ∧
    ∀ m ∈ ledger.members, (m.key, m.occurrence) ∈ paid ↔
      (m.key, m.occurrence) ∈ journal.acknowledged ∨ .acknowledge m.key m.occurrence ∈ changes := by
  intro final
  have each (m) (mem : m ∈ ledger.members) :=
    (ledger.replay_reason journal changes m mem (recorded m mem) paid (accurate m mem)).1
  refine ⟨?_, fun m mem => (accurate m mem).trans
    (ledger.subscriber_replay journal changes m mem (recorded m mem)).2.2.2⟩
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro empty m mem
    have gone := mt (each m mem).mpr (empty _)
    tauto
  · intro done reason live
    have listed : reason ∈ ledger.members.map fun m => (m.key, m.occurrence) := by
      rw [← (ledger.replay_fixed journal changes).2]
      exact (List.mem_filter.mp live).1
    obtain ⟨m, mem, rfl⟩ := List.mem_map.mp listed
    have kept := (each m mem).mp live
    specialize done m mem
    tauto

/-- At one fixed execution authority, compare revocation just before and
just after the pending start. Losing the reply hides which happened.
The caller pairs the exact binding and physical phase at the effect. -/
public theorem replay_start_race
    (recorded : ∀ m ∈ ledger.members, (m.key, m.occurrence) ∈ journal.occurred)
    (paid : List (Key × O))
    (accurate : ∀ m ∈ ledger.members, (m.key, m.occurrence) ∈ paid ↔
      (m.key, m.occurrence) ∈ (changes.foldl applyChange (ledger, journal)).2.recover.acknowledged)
    (observed : Key × GrantRecovery.Dispatch I W D) (allowed : Bool) :
    let final := changes.foldl applyChange (ledger, journal)
    let test := final.1.interrupt paid observed allowed
    let early := (test .pending).observeStart false
    let started := Phase.pending.observeStart false
    let late := test started.2
    early.1 = started.1 ∧ early.2.holds ∧ late.holds ∧
      (early.2 ≠ late ↔ observed = ledger.binding ∧ allowed ∧ ledger.Discharged journal changes) ∧
      ((early.2 = .quiescent ∧ late = .stopping) ∨ (early.2 = .active ∧ late = .active)) := by
  intro final test early started late
  have fixed : final.1.binding = ledger.binding := (ledger.replay_fixed journal changes).1
  have cleared : final.1.reasons paid = [] ↔ ledger.Discharged journal changes :=
    (ledger.replay_empty_iff journal changes recorded paid accurate).1
  by_cases act : observed = ledger.binding ∧ allowed ∧ ledger.Discharged journal changes <;>
    simp only [early, late, started, test, interrupt, fixed, cleared, act] <;> unfold Phase.holds <;> decide

omit [DecidableEq P] in
/-- Natural quiescence on the same active attempt can precede or follow
the interruption check. It retires the attempt without releasing its hold,
even when an unpaid sibling keeps the interruption guard false. -/
public theorem natural_finish (observed : Key × GrantRecovery.Dispatch I W D) (allowed : Bool) :
    let test := ledger.interrupt receipts observed allowed
    let quiet := Event.confirmQuiescence (Reference := Unit)
    (test .active).advance quiet = .quiescent ∧
    test (Phase.active.advance quiet) = .quiescent ∧ Phase.quiescent.holds := by
  unfold interrupt
  split <;> unfold Phase.holds <;> decide

omit [DecidableEq P] [DecidableEq O] [DecidableEq I] [DecidableEq W] [DecidableEq D] in
/-- Completions, repeat starts and attempted settlements cannot remove
the stopping phase without confirmation for this attempt. -/
public theorem stopping_without_confirmation {Reference : Type*} (events : List (Event Reference))
    (missing : .confirmQuiescence ∉ events) :
    events.foldl Phase.advance .stopping = .stopping := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    simp only [List.mem_cons, not_or] at missing
    rw [List.foldl_cons]
    have keep : Phase.stopping.advance e = .stopping := by
      cases e <;> first | rfl | exact (missing.1 rfl).elim
    rw [keep, ih missing.2]

end SubscriberReplay

end Hydra.SharedAdmission.Ledger
