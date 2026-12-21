module

public import HydraCompletionPromotion.Coordinator
public import HydraAuthorityLaws.Execution.GrantAuthorization
public import HydraSemantics.FencedCell
public import HydraCompletionPromotion.Route
public import HydraFoundationProof.WP
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.ClearExcept
import all HydraCompletionPromotion.Coordinator
import all HydraAuthorityLaws.Execution.GrantAuthorization

/-!
# Interpreting a fenced promotion

A deployment supplies the interpretation of its position evidence as
journal prefixes. It must establish a final cut at the resource where
commits and authorization of replies are fenced. For example, a digest
can identify a checkpoint when its binding is verified against the
candidate's applied history. A database cluster name and numeric offset
alone do not establish that binding across divergent timelines.
-/

namespace Hydra.Completion.Promotion

/-- At the resource's closure point, an applied cut for the expected epoch
defines the closed journal state. The deployment linearizes this step with
exclusion of old commits and old reply authorization. -/
public theorem Fence.denotesClose (fence : Fence) (before : AuthorityHandoff.State Entry)
    (journal : Position → List Entry) (draining : before.admission = .draining)
    (appliedCut : before.authority.CanServe fence.request.expected.epoch (journal fence.watermark)) :
    ∃ closed, before.Step closed ∧ closed.admission = .fenced ∧
      closed.route = none ∧ closed.authority.protectedLog = journal fence.watermark :=
  ⟨before.close _ ⟨rfl, appliedCut.2⟩, .close before draining _ ⟨rfl, appliedCut.2⟩, rfl, rfl, rfl⟩

/-- A checked installation at the exact closed cut is an allowed journal
handoff. The successor's journal and protected prefix denote the observed
applied history and exact fence watermark, respectively. Route publication
is the point at which the successor can admit ordinary operations. -/
public theorem VerifiedPromotion.denotesPublish (promotion : VerifiedPromotion) (before : AuthorityHandoff.State Entry)
    (journal : Position → List Entry) (closed : before.admission = .fenced)
    (sameEpoch : before.authority.writer.epoch = promotion.ready.request.expected.epoch)
    (finalCut : before.authority.protectedLog = journal promotion.ready.fence.watermark)
    (prefixSound : ∀ {applied required}, applied.Covers required → journal required <+: journal applied) :
    ∃ after, before.Step after ∧ after.route = some promotion.ready.request.candidate.epoch ∧
      after.authority.protectedLog = journal promotion.ready.fence.watermark ∧
      after.authority.writer.observation = journal promotion.activated.applied :=
  let candidate : Hydra.Semantics.FencedCell.Cell (List Entry) := ⟨promotion.ready.request.candidate.epoch, journal promotion.activated.applied⟩
  have eligible := promotion.denotesCanPromote before.authority journal sameEpoch (finalCut ▸ List.prefix_rfl) prefixSound
  ⟨before.publish candidate eligible, .publish before closed candidate eligible, rfl, finalCut, rfl⟩

/-- Assigning the same lineage name to two divergent histories makes their
offset comparison unsound. The later position of a fork cannot protect
the prefix acknowledged on the other branch. -/
public theorem lineage_name_without_prefix :
    let cut : Position := ⟨"cluster", 2⟩
    let applied : Position := ⟨"cluster", 3⟩
    applied.Covers cut ∧ ¬ ([0, 1] : List Nat) <+: [0, 2, 3] := by decide

end Hydra.Completion.Promotion

/-!
# Atomic promotion routes

A scope has one current writer incarnation, a retained watermark, at most one
pending request, and immutable publication receipts. This executable model
specifies committed route observations. The fence may account for journal
observations from the old writer after reservation and before its admission
actually closes. The journal interpretation and physical fence remain provider
properties.
-/

namespace Hydra.Completion.PromotionRoute

open Hydra.Completion.Promotion Hydra.WP

/-- The committed state of one provisioned routing scope. History is indexed
by operation within this scope. -/
public structure State where
  scope : String
  current : Route
  watermark : Position
  pending : Option Request
  receipt : String → Option Receipt

namespace State

/-- Provision the route before any reservations have been made. -/
public def initial (scope : String) (route : Route) (watermark : Position) : State :=
  ⟨scope, route, watermark, none, fun _ => none⟩

/-- A pending reservation withholds the route, including the route it intends
to replace. Historical receipts confer no routing authority. -/
public def view (state : State) : View :=
  match state.pending with
  | none => .active state.current state.watermark
  | some request => .pending request

/-- Consult the exact operation before comparing the current predecessor.
Otherwise reserve only from the exact route and retained watermark. -/
public def begin (state : State) (request : Request) : Begin × State :=
  if request.scope ≠ state.scope then (.refused, state)
  else match state.receipt request.operation with
  | some receipt =>
    if receipt.request = request then (.completed receipt, state) else (.conflict, state)
  | none =>
    match state.pending with
    | some pending =>
      if pending = request then (.pending, state)
      else if pending.operation = request.operation then (.conflict, state) else (.refused, state)
    | none =>
      if request.valid = true ∧ Matches request state.scope state.current state.watermark then
        (.pending, { state with pending := some request })
      else (.refused, state)

private def publish (state : State) (promotion : VerifiedPromotion) : State :=
  ⟨state.scope, promotion.ready.request.candidate, promotion.ready.fence.watermark, none,
    Function.update state.receipt promotion.ready.request.operation (some promotion.receipt)⟩

/-- Atomically record the checked candidate, final fence, and first receipt.
An exact replay preserves the current state even with newer valid evidence. -/
public def install (state : State) (promotion : VerifiedPromotion) : Install × State :=
  let request := promotion.ready.request
  if request.scope ≠ state.scope then (.refused, state)
  else match state.receipt request.operation with
  | some receipt => if receipt.request = request then (.published receipt, state) else (.conflict, state)
  | none => match state.pending with
    | none => (.refused, state)
    | some pending =>
      if pending.operation ≠ request.operation then (.refused, state)
      else if pending ≠ request then (.conflict, state)
      else if Matches request state.scope state.current state.watermark then (.published promotion.receipt, state.publish promotion)
      else (.refused, state)

/-- The returned pending reservation is exact and withholds routing. -/
public theorem begin_pending {state : State} {request : Request}
    (reserved : (state.begin request).1 = .pending) :
    (state.begin request).2.view = .pending request := by grind [begin, view]

/-- A newly retained reservation denotes withdrawal from the serving state.
The journal and writer epoch persist while previously routed clients drain. -/
public theorem begin_denotesWithdraw {state : State} {request : Request}
    (changed : (state.begin request).2.pending ≠ state.pending)
    (before : AuthorityHandoff.State Entry) (serving : before.admission = .serving)
    (sameEpoch : before.authority.writer.epoch = state.current.epoch) :
    (state.begin request).2.view = .pending request ∧
    ∃ after, before.Step after ∧ after.route = none ∧ after.authority = before.authority ∧
      after.authority.writer.epoch = (state.begin request).2.current.epoch :=
  ⟨begin_pending (by grind [begin]), { before with admission := .draining },
    .withdraw before serving, rfl, rfl, sameEpoch.trans (congrArg Route.epoch (by grind [begin])).symm⟩

/-- While one request is pending a different request cannot reserve the scope. -/
public theorem pending_exclusive {state : State} {held request : Request}
    (pending : state.pending = some held) (different : held ≠ request) :
    (state.begin request).1 ≠ .pending := by grind [begin]

/-- A fresh operation cannot reserve a free route with a stale predecessor
or a stale watermark. -/
public theorem begin_refuses_stale {state : State} {request : Request}
    (available : state.pending = none) (fresh : state.receipt request.operation = none)
    (stale : ¬ Matches request state.scope state.current state.watermark) :
    state.begin request = (.refused, state) := by
  by_cases scope : request.scope = state.scope <;> simp [begin, scope, fresh, available, stale]

/-- The current route alone does not determine whether a reservation is
permitted. With the same writer and epoch, different retained watermarks
can distinguish the exact request. -/
public theorem watermark_matters {request : Request} (valid : request.valid = true)
    (other : Position) (different : request.watermark ≠ other) :
    ((initial request.scope request.expected request.watermark).begin request).1 = .pending ∧
      ((initial request.scope request.expected other).begin request).1 = .refused := by
  simp [initial, begin, valid, Matches, different]

/-- Exact historical operations recover their first receipt without changing
the reservation or granting a route. -/
public theorem begin_replay {state : State} {request : Request} {receipt : Receipt}
    (scope : request.scope = state.scope) (retained : state.receipt request.operation = some receipt)
    (exactRequest : receipt.request = request) :
    state.begin request = (.completed receipt, state) := by simp [begin, scope, retained, exactRequest]

/-- Erasing history can preserve current routing while breaking exact retry.
After the predecessor has advanced, the resulting fresh reservation is refused. -/
public theorem receipt_history_matters {state : State} {request : Request} {receipt : Receipt}
    (scope : request.scope = state.scope) (retained : state.receipt request.operation = some receipt)
    (exactRequest : receipt.request = request) (active : state.pending = none)
    (stale : ¬ Matches request state.scope state.current state.watermark) :
    let forgotten := { state with receipt := fun _ => none }
    forgotten.view = state.view ∧ state.begin request = (.completed receipt, state) ∧
      forgotten.begin request = (.refused, forgotten) :=
  ⟨rfl, begin_replay scope retained exactRequest, begin_refuses_stale active rfl stale⟩

/-- Fresh evidence for the same request recovers the original publication. -/
public theorem install_replay {state : State} {promotion : VerifiedPromotion} {receipt : Receipt}
    (scope : promotion.ready.request.scope = state.scope) (retained : state.receipt promotion.ready.request.operation = some receipt)
    (exactRequest : receipt.request = promotion.ready.request) : state.install promotion = (.published receipt, state) := by
  simp [install, scope, retained, exactRequest]

private theorem first_install {state : State} {promotion : VerifiedPromotion}
    (pending : state.pending = some promotion.ready.request) (unpublished : state.receipt promotion.ready.request.operation = none)
    (exact : Matches promotion.ready.request state.scope state.current state.watermark) :
    state.install promotion = (.published promotion.receipt, state.publish promotion) := by simp [install, pending, unpublished, exact.1, exact]

private theorem install_cases (state : State) (promotion : VerifiedPromotion) :
    (state.install promotion).2 = state ∨ ((state.install promotion).2 = state.publish promotion ∧
      state.pending = some promotion.ready.request ∧ state.receipt promotion.ready.request.operation = none ∧
      Matches promotion.ready.request state.scope state.current state.watermark) := by grind [install]

/-- The first installation of an exact verified reservation publishes both the
route and final fence, and binds the immutable receipt in the same transition. -/
public theorem install_publishes {state : State} {promotion : VerifiedPromotion}
    (pending : state.pending = some promotion.ready.request) (unpublished : state.receipt promotion.ready.request.operation = none)
    (exact : Matches promotion.ready.request state.scope state.current state.watermark) :
    (state.install promotion).1 = .published promotion.receipt ∧
    (state.install promotion).2.view = .active promotion.ready.request.candidate promotion.ready.fence.watermark ∧
    (state.install promotion).2.receipt promotion.ready.request.operation = some promotion.receipt := by
  simp [first_install pending unpublished exact, view, publish, Function.update_self]

/-- A missing install reply is compatible with either side of the commit.
An exact begin returns the retained reservation before the commit and the
immutable receipt after it. Neither recovery read changes its state. -/
public theorem unobserved_install_recovery {state : State} {promotion : VerifiedPromotion}
    (pending : state.pending = some promotion.ready.request)
    (unpublished : state.receipt promotion.ready.request.operation = none)
    (exact : Matches promotion.ready.request state.scope state.current state.watermark) :
    let installed := (state.install promotion).2
    state.view = .pending promotion.ready.request ∧
      installed.view = .active promotion.ready.request.candidate promotion.ready.fence.watermark ∧
      state.begin promotion.ready.request = (.pending, state) ∧
      installed.begin promotion.ready.request = (.completed promotion.receipt, installed) := by
  rw [first_install pending unpublished exact]; simp [view, begin, exact.1, pending, unpublished, publish, VerifiedPromotion.receipt]

/-- A changed current writer came from an exact pending reservation and a
strictly newer checked incarnation. -/
public theorem install_replaces_exactly {state : State} {promotion : VerifiedPromotion}
    (changed : (state.install promotion).2.current ≠ state.current) :
    state.pending = some promotion.ready.request ∧
    Matches promotion.ready.request state.scope state.current state.watermark ∧
    state.current.epoch < (state.install promotion).2.current.epoch :=
  (install_cases state promotion).elim (fun h => (changed (congrArg State.current h)).elim)
    fun ⟨pub, req, _, exact⟩ => ⟨req, exact, pub ▸ exact.2.1 ▸ Request.epoch_advances promotion.ready.valid⟩

/-- A new route installation projects to journal publication at an already
closed cut. The provider must relate the exact fence and applied positions
to authoritative journal prefixes. -/
public theorem install_denotesPublish {state : State} {promotion : VerifiedPromotion}
    (changed : (state.install promotion).2.current ≠ state.current) (before : AuthorityHandoff.State Entry)
    (journal : Position → List Entry) (closed : before.admission = .fenced)
    (sameEpoch : before.authority.writer.epoch = state.current.epoch)
    (finalCut : before.authority.protectedLog = journal promotion.ready.fence.watermark)
    (prefixSound : ∀ {applied required}, applied.Covers required → journal required <+: journal applied) :
    let committed := (state.install promotion).2
    ∃ after, before.Step after ∧ after.route = some committed.current.epoch ∧
      after.authority.protectedLog = journal committed.watermark ∧ after.authority.writer.observation = journal promotion.activated.applied :=
  (install_cases state promotion).elim (fun h => (changed (congrArg State.current h)).elim)
    fun ⟨pub, _, _, exact⟩ => pub ▸ promotion.denotesPublish before journal closed
      (sameEpoch.trans (congrArg Route.epoch exact.2.1).symm) finalCut prefixSound

/-- A committed transition preserves every prior receipt, and does not
decrease the writer epoch or its retained protection. -/
public def Preserves (before after : State) : Prop :=
  before.current.epoch ≤ after.current.epoch ∧ after.watermark.Covers before.watermark ∧
  ∀ key receipt, before.receipt key = some receipt → after.receipt key = some receipt

private theorem Preserves.trans {a b c : State} (ab : Preserves a b) (bc : Preserves b c) : Preserves a c :=
  ⟨Nat.le_trans ab.1 bc.1, bc.2.1.trans ab.2.1, fun k r h => bc.2.2 k r (ab.2.2 k r h)⟩

private theorem install_preserves (state : State) (promotion : VerifiedPromotion) :
    Preserves state (state.install promotion).2 := by
  rcases install_cases state promotion with unchanged | ⟨pub, _, unpub, _, pred, wm⟩
  · rw [unchanged]; exact ⟨Nat.le_refl _, ⟨rfl, Nat.le_refl _⟩, fun _ _ h => h⟩
  · rw [pub]
    refine ⟨pred ▸ Nat.le_of_lt (Request.epoch_advances promotion.ready.valid), wm ▸ promotion.ready.fencedPosition, fun k r ret => ?_⟩
    have other : k ≠ promotion.ready.request.operation := fun same => by subst k; simp [unpub] at ret
    simpa [publish, Function.update_of_ne other] using ret

/-- Changes made by committed begin and install transactions. -/
public inductive Step (state : State) : State → Prop where
  | begin (request : Request) : Step state (state.begin request).2
  | install (promotion : VerifiedPromotion) : Step state (state.install promotion).2

private theorem step_scope {a b : State} (step : Step a b) : b.scope = a.scope := by
  cases step with
  | begin => grind [begin]
  | install p => rcases install_cases a p with u | ⟨pub, _⟩ <;> simp_all [publish]

/-- Any finite history of committed route operations preserves every earlier
receipt, the writer epoch, and the old protected watermark. -/
public theorem history_preserves {before after : State}
    (history : Relation.ReflTransGen Step before after) : Preserves before after := by
  induction history with
  | refl => exact ⟨Nat.le_refl _, ⟨rfl, Nat.le_refl _⟩, fun _ _ h => h⟩
  | tail _ step ih => cases step with
    | begin _ => exact ih.trans (by clear * -; grind [begin, Preserves, Position.Covers])
    | install p => exact ih.trans (install_preserves _ p)

/-- A successful reservation leaves an exact retry pending without mutation. -/
public theorem begin_pending_replay {state : State} {request : Request}
    (reserved : (state.begin request).1 = .pending) :
    (state.begin request).2.begin request = (.pending, (state.begin request).2) := by grind [begin]

/-- A retained reservation can only stay pending or pass to the first
publication of that same request. An unrelated later reservation may then
withhold routing even while this request's historical receipt is available. -/
public theorem reservation_survives {before after : State} {request : Request}
    (held : before.begin request = (.pending, before))
    (history : Relation.ReflTransGen Step before after) :
    after.begin request = (.pending, after) ∨
      ∃ receipt, receipt.request = request ∧ after.begin request = (.completed receipt, after) := by
  induction history with
  | refl => exact .inl held
  | @tail mid _ _ step ih =>
    rcases ih with pending | ⟨receipt, exactRequest, retained⟩
    · have same : mid.pending = some request := by have v := begin_pending (by rw [pending]); rw [pending] at v; grind [State.view]
      cases step with
      | begin other => exact .inl (by rwa [show (mid.begin other).2 = mid from by clear * - same; grind [begin]])
      | install p =>
        rcases install_cases mid p with h | ⟨pub, reserved, _, exact⟩
        · rw [h]; exact .inl pending
        · cases Option.some.inj (reserved.symm.trans same); rw [pub]
          exact .inr ⟨p.receipt, rfl, begin_replay exact.1 (by simp [publish]) rfl⟩
    · have info : request.scope = mid.scope ∧ mid.receipt request.operation = some receipt := by clear * - retained; grind [begin]
      exact .inr ⟨receipt, exactRequest, begin_replay (info.1.trans (step_scope step).symm)
        ((history_preserves (.single step)).2.2 _ _ info.2) exactRequest⟩

/-- Forgetting the reservation alone lets a rival take the very same
predecessor and watermark, even if no publication receipt was lost. -/
public theorem reservation_matters {request rival : Request}
    (valid : request.valid = true) (other : rival.valid = true)
    (same : Matches rival request.scope request.expected request.watermark)
    (different : request ≠ rival) :
    let free := initial request.scope request.expected request.watermark
    let held := (free.begin request).2
    held.current = free.current ∧ held.watermark = free.watermark ∧
      held.receipt = free.receipt ∧ held.view = .pending request ∧
      (held.begin rival).1 ≠ .pending ∧ (free.begin rival).1 = .pending := by
  intro free held
  have reserved : held.pending = some request := by simp [held, free, initial, begin, valid, Matches]
  exact ⟨by simp [held, free, initial, begin, valid, Matches], by simp [held, free, initial, begin, valid, Matches],
    by simp [held, free, initial, begin, valid, Matches], by simp [view, reserved], pending_exclusive reserved different,
    by simp [free, initial, begin, Matches, other, same.1, same.2.1, same.2.2]⟩

end State

/-- Committed transactions on the route authority itself. Its admission
epoch is independent of the data writer incarnation in a request. -/
public inductive Command where
  | begin (request : Request)
  | install (promotion : VerifiedPromotion)

/-- Interpret a log of route transactions from a common provisioning state. -/
public def replay (initial : State) (log : List Command) : State :=
  log.foldl (fun state command => match command with
    | .begin request => (state.begin request).2
    | .install promotion => (state.install promotion).2) initial

/-- Extending a route journal has the same effect as a history of committed
transactions, including any number of exact retries or refusals. -/
public theorem replay_prefix (initial : State) {earlier log : List Command} (h : earlier <+: log) :
    Relation.ReflTransGen State.Step (replay initial earlier) (replay initial log) := by
  obtain ⟨tail, rfl⟩ := h; unfold replay; rw [List.foldl_append]; generalize List.foldl _ initial earlier = state
  induction tail generalizing state with
  | nil => exact .refl
  | cons cmd _ ih => cases cmd <;> exact .head (by constructor) (ih _)

private theorem handoff_recovery {before closed after : AuthorityHandoff.State α} {epoch laterEpoch : Nat} {log laterLog : List α}
    (authorized : before.CanAuthorize epoch log) (drain : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize epoch log authorized) closed)
    (fenced : closed.admission = .fenced) (history : Relation.ReflTransGen AuthorityHandoff.State.Step closed after) (later : after.CanAuthorize laterEpoch laterLog) :
    ¬ after.CanUse epoch ∧ log <+: laterLog :=
  ⟨fun stale => AuthorityHandoff.State.cached_route_fenced fenced history
    ((Nat.le_antisymm (Nat.le_trans (Nat.le_of_eq authorized.1.2) (AuthorityPromotion.State.preserves_of_steps (AuthorityHandoff.State.refines drain)).1)
      (Nat.le_trans (AuthorityPromotion.State.preserves_of_steps (AuthorityHandoff.State.refines history)).1 (Nat.le_of_eq stale.2.symm))) ▸ stale),
    AuthorityHandoff.State.authorized_reply_survives authorized (drain.trans history) later⟩

/-- After the route service closes, a cached client loses admission. Every
later authorized snapshot preserves all prior protected receipts and lets
a coordinator retry an earlier pending request without changing state. -/
public theorem route_service_recovery {before closed after : AuthorityHandoff.State Command}
    {epoch laterEpoch : Nat} {log laterLog : List Command} (authorized : before.CanAuthorize epoch log)
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize epoch log authorized) closed)
    (fenced : closed.admission = .fenced) (history : Relation.ReflTransGen AuthorityHandoff.State.Step closed after)
    (later : after.CanAuthorize laterEpoch laterLog) (initial : State) :
    let original := replay initial log
    let recovered := replay initial laterLog
    ¬ after.CanUse epoch ∧ original.Preserves recovered ∧
      ∀ request, original.begin request = (.pending, original) →
        recovered.begin request = (.pending, recovered) ∨
          ∃ receipt, receipt.request = request ∧ recovered.begin request = (.completed receipt, recovered) :=
  let ⟨excluded, prefixKept⟩ := handoff_recovery authorized drain fenced history later
  ⟨excluded, State.history_preserves (replay_prefix initial prefixKept), fun _ held => State.reservation_survives held (replay_prefix initial prefixKept)⟩

private theorem replay_scope (initial : State) (log : List Command) : (replay initial log).scope = initial.scope := by
  induction log generalizing initial with | nil => rfl | cons cmd _ ih => cases cmd <;> exact (ih _).trans (State.step_scope (by constructor))

private theorem replay_after_install_handoff {before closed after : AuthorityHandoff.State Command}
    {epoch laterEpoch : Nat} {log laterLog : List Command} {initial : State} {p : VerifiedPromotion}
    (pending : (replay initial log).pending = some p.ready.request) (unpublished : (replay initial log).receipt p.ready.request.operation = none)
    (exact : Matches p.ready.request (replay initial log).scope (replay initial log).current (replay initial log).watermark)
    (authorized : before.CanAuthorize epoch (log ++ [.install p]))
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize epoch _ authorized) closed)
    (fenced : closed.admission = .fenced) (history : Relation.ReflTransGen AuthorityHandoff.State.Step closed after)
    (later : after.CanAuthorize laterEpoch laterLog) :
    ¬ after.CanUse epoch ∧ (replay initial laterLog).scope = p.ready.request.scope ∧
    (replay initial laterLog).receipt p.ready.request.operation = some p.receipt ∧
    (replay initial laterLog).begin p.ready.request = (.completed p.receipt, replay initial laterLog) := by
  obtain ⟨excluded, preserved, _⟩ := route_service_recovery authorized drain fenced history later initial
  simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil] at preserved
  have saved := preserved.2.2 _ _ (State.install_publishes pending unpublished exact).2.2
  have scope := exact.1.trans ((replay_scope initial log).trans (replay_scope initial laterLog).symm)
  exact ⟨excluded, scope.symm, saved, State.begin_replay scope saved rfl⟩

private theorem run_completed {routes : Routes} {s t : World} {promotion : VerifiedPromotion}
    (observed : routes.begin promotion.ready.request s = .ok (.completed promotion.receipt) t) (backend : Backend) :
    Promotion.run routes backend promotion.ready.request s = .ok (.published promotion.receipt) t := by
  simp only [Promotion.run, promotion.ready.valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    EIO.bind_of_ok _ observed, replayReceipt, verify_receipt, Option.isSome_some, and_true,
    show promotion.receipt.request = promotion.ready.request from rfl]
  exact EIO.pure_eq _ t

/-- The protected snapshot ends with the first installation of this request.
Even after later commands and a change of route authority, an exact retry
through the coordinator returns that first receipt. The provider supplies
the answer of begin at a later log eligible for authorization. The output token is
the one returned by begin, which need not be its input token. -/
public theorem coordinator_retry_after_handoff {before closed after : AuthorityHandoff.State Command}
    {epoch laterEpoch : Nat} {log laterLog : List Command} {initial : State} {promotion : VerifiedPromotion}
    (pending : (replay initial log).pending = some promotion.ready.request) (unpublished : (replay initial log).receipt promotion.ready.request.operation = none)
    (exact : Matches promotion.ready.request (replay initial log).scope (replay initial log).current (replay initial log).watermark)
    (authorized : before.CanAuthorize epoch (log ++ [.install promotion]))
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize epoch _ authorized) closed)
    (fenced : closed.admission = .fenced) (history : Relation.ReflTransGen AuthorityHandoff.State.Step closed after)
    (later : after.CanAuthorize laterEpoch laterLog) {routes : Routes} {s t : World}
    (observed : routes.begin promotion.ready.request s = .ok ((replay initial laterLog).begin promotion.ready.request).1 t) (backend : Backend) :
    ¬ after.CanUse epoch ∧
    (replay initial laterLog).begin promotion.ready.request =
      (.completed promotion.receipt, replay initial laterLog) ∧
    Promotion.run routes backend promotion.ready.request s = .ok (.published promotion.receipt) t := by
  obtain ⟨excluded, _, _, recovered⟩ := replay_after_install_handoff pending unpublished exact authorized drain fenced history later
  rw [recovered] at observed; exact ⟨excluded, recovered, run_completed observed backend⟩

/-- An active route cannot recur across a state change in one extending
journal. Reservations hide the view and replacement advances the epoch. -/
private theorem State.same_of_active {before after : State} {route : Route} {cut : Position}
    (first : before.current.epoch = route.epoch)
    (steps : Relation.ReflTransGen State.Step before after)
    (last : after.view = .active route cut) : after = before := by
  induction steps with
  | refl => rfl
  | @tail mid _ history step ih => cases step with
    | begin q =>
      have same : (mid.begin q).2 = mid := by grind [State.begin, State.view]
      rw [same] at last ⊢; exact ih last
    | install p =>
      rcases State.install_cases mid p with h | ⟨pub, _, _, m⟩
      · rw [h] at last ⊢; exact ih last
      · have lt : mid.current.epoch < (mid.install p).2.current.epoch := by rw [pub, ← m.2.1]; exact Request.epoch_advances p.ready.valid
        have next : (mid.install p).2.current = route := by grind [State.view]
        rw [next, ← first] at lt; exact (Nat.not_le_of_lt lt (State.history_preserves history).1).elim

/-- Two matching active views in the same history force every intervening
state to agree, including its complete receipt history. -/
public theorem State.active_interval {before middle after : State} {route : Route} {cut : Position}
    (first : before.view = .active route cut)
    (prefixSteps : Relation.ReflTransGen State.Step before middle)
    (suffixSteps : Relation.ReflTransGen State.Step middle after)
    (last : after.view = .active route cut) : middle = before := by
  have start : before.current.epoch = route.epoch := by grind [State.view]
  have finish := State.same_of_active start (prefixSteps.trans suffixSteps) last
  have bound := (State.history_preserves suffixSteps).1; rw [finish] at bound
  exact (State.same_of_active ((Nat.le_antisymm bound (State.history_preserves prefixSteps).1).trans start) suffixSteps last).symm.trans finish

/-- The first installation may lose its reply. At any later committed
observation on this history, retrying the writer release enters the callback
exactly on the unchanged publication. The callback can still fail or lose
its reply, and the authority may move between observation and effect. -/
public theorem release_after_install {state later : State} {promotion : VerifiedPromotion}
    (pending : state.pending = some promotion.ready.request) (unpublished : state.receipt promotion.ready.request.operation = none)
    (exact : Matches promotion.ready.request state.scope state.current state.watermark)
    (steps : Relation.ReflTransGen State.Step (state.install promotion).2 later) {store : Store} {s t : World}
    (read : store.observe promotion.ready.request.scope s = .ok later.view t) (release : Receipt → IO Bool) :
    let issued := store.releaseIfCurrent promotion.receipt release s
    (later = (state.install promotion).2 ∧ issued = (do return some (← release promotion.receipt) : IO (Option Bool)) t) ∨
    (later ≠ (state.install promotion).2 ∧ issued = .ok none t) := by
  have first := (State.install_publishes pending unpublished exact).2.1
  dsimp only [Store.releaseIfCurrent]
  by_cases same : later = (state.install promotion).2
  · exact .inl ⟨same, (Hydra.WP.EIO.bind_of_ok _ read).trans (by simp [same, first, VerifiedPromotion.receipt])⟩
  · have changed : later.view ≠ .active promotion.ready.request.candidate promotion.ready.fence.watermark :=
      fun current => same (State.active_interval first steps .refl current)
    exact .inr ⟨same, (Hydra.WP.EIO.bind_of_ok _ read).trans (by simp [VerifiedPromotion.receipt, changed, EIO.pure_eq])⟩

/-- Two independent histories can expose the same active route and watermark
for the same request yet retain different checked activation observations.
A coordinator getting the exact begin result from each returns distinct
receipts. Agreement on the route view cannot replace a protected history. -/
public theorem same_route_different_retry : ∃ (request : Request) (first other : VerifiedPromotion),
      let initial := State.initial request.scope request.expected request.watermark
      let installed := fun p => replay initial [.begin request, .install p]
      let retry := fun p => Routes.mk (fun r => pure ((installed p).begin r).1) (fun _ => pure .refused)
      first.ready.request = request ∧ other.ready.request = request ∧
      (installed first).view = .active request.candidate request.watermark ∧ (installed first).view = (installed other).view ∧
      (installed first).receipt request.operation = some first.receipt ∧ (installed other).receipt request.operation = some other.receipt ∧
      first.receipt ≠ other.receipt ∧ ∀ (backend : Backend) (s : World),
        Promotion.run (retry first) backend request s = .ok (.published first.receipt) s ∧
        Promotion.run (retry other) backend request s = .ok (.published other.receipt) s := by
  let request : Request := ⟨"retry", "scope", ⟨"old", 0⟩, ⟨"new", 1⟩, ⟨"L", 1⟩⟩
  let ready : Ready := ⟨request, ⟨request, request.watermark⟩, ⟨request, .standby, request.watermark⟩, rfl, rfl, ⟨rfl, Nat.le_refl _⟩, rfl, ⟨rfl, Nat.le_refl _⟩⟩
  let promotion := fun (n : Nat) => VerifiedPromotion.mk ready ⟨request, .writer, ⟨"L", n + 1⟩⟩ rfl rfl ⟨rfl, by change 1 ≤ n + 1; omega⟩
  exact ⟨request, promotion 0, promotion 1, rfl, rfl, rfl, rfl, rfl, rfl, (fun eq => by cases congrArg (fun r => r.activated.applied.offset) eq),
    fun backend s => ⟨run_completed (promotion := promotion 0) (EIO.pure_eq _ s) backend, run_completed (promotion := promotion 1) (EIO.pure_eq _ s) backend⟩⟩
end Hydra.Completion.PromotionRoute

namespace Hydra.Completion.PromotionRoute.Decoded

open Hydra.Completion.Promotion Hydra.WP

/-! Per provisioned scope, interpret the guarded writes to the operations
and routes tables under unique keys, stable comparisons, exact decoding and
atomic companion updates. A successful write changes exactly one row. This
interpretation does not establish that SQL execution satisfies those premises. -/

/-- The mutable route columns and all operations for a single scope.
A missing operation differs from one with a null receipt. -/
public structure Rows where
  scope : String
  current : Route
  watermark : Position
  pending : Option String
  operations : String → Option (Request × Option Receipt)

/-- The pending pointer and the joined operation represent one reservation. -/
public def project (s : State) : Rows :=
  ⟨s.scope, s.current, s.watermark, s.pending.map Request.operation, fun key =>
    match s.receipt key with
    | some r => some (r.request, some r)
    | none => match s.pending with
      | some q => if q.operation = key then some (q, none) else none
      | none => none⟩

private def Held (s : State) : Prop :=
  ∀ q, s.pending = some q → q.valid = true ∧ Matches q s.scope s.current s.watermark ∧
    s.receipt q.operation = none

private theorem held {s : State} {scope : String} {route : Route} {pos : Position}
    (steps : Relation.ReflTransGen State.Step (.initial scope route pos) s) : Held s := by
  induction steps with
  | refl => simp [Held, State.initial]
  | tail _ step ih => cases step with
    | begin => grind [State.begin, Held]
    | install p => rcases State.install_cases _ p with same | ⟨eq, _⟩; rwa [same]; rw [eq]; simp [State.publish, Held]

/-- A pending view requires an exact join. No observation denotes a malformed join. -/
public def Rows.observe (r : Rows) : Option View :=
  match r.pending with
  | none => some (.active r.current r.watermark)
  | some op => match r.operations op with
    | some (q, none) =>
      if q.valid = true ∧ q.operation = op ∧ Matches q r.scope r.current r.watermark then
        some (.pending q)
      else none
    | _ => none

section
variable {s : State} {scope : String} {route : Route} {pos : Position}

/-- A reachable joined snapshot always yields the corresponding routing view. -/
public theorem observe_project (steps : Relation.ReflTransGen State.Step (.initial scope route pos) s) :
    (project s).observe = some s.view := by
  cases h : s.pending with
  | none => simp [Rows.observe, project, State.view, h]
  | some q => obtain ⟨valid, exact, fresh⟩ := held steps q h; simp [Rows.observe, project, State.view, h, fresh, valid, exact]

/-- Insert the eligible operation and set its pending pointer.
On a miss, classify the original operation before consulting the predecessor.
An inconsistent join has no decoded reply. -/
public def Rows.begin (r : Rows) (q : Request) : Option Begin × Rows :=
  if q.scope ≠ r.scope then (some .refused, r)
  else if q.valid = true ∧ r.pending = none ∧ q.expected = r.current ∧ q.watermark = r.watermark ∧ r.operations q.operation = none then
    (some .pending, { r with
      pending := some q.operation
      operations := Function.update r.operations q.operation (some (q, none)) })
  else match r.operations q.operation with
    | none => (some .refused, r)
    | some (original, receipt) =>
      if original ≠ q then (some .conflict, r)
      else match receipt with
        | some saved => (some (.completed saved), r)
        | none => if r.pending = some q.operation ∧ q.expected = r.current ∧ q.watermark = r.watermark then (some .pending, r) else (none, r)

/-- Update an exact unpublished reservation and advance the route only
on a changed row. Historical replies return the first stored evidence. -/
public def Rows.install (r : Rows) (p : VerifiedPromotion) : Install × Rows :=
  let q := p.ready.request
  if q.scope ≠ r.scope then (.refused, r)
  else match r.operations q.operation with
    | none => (.refused, r)
    | some (original, receipt) =>
      if original ≠ q then (.conflict, r)
      else match receipt with
        | some saved => (.published saved, r)
        | none => if r.pending = some q.operation ∧ q.expected = r.current ∧ q.watermark = r.watermark then
            (.published p.receipt, {r with
              current := q.candidate
              watermark := p.ready.fence.watermark
              pending := none
              operations := Function.update r.operations q.operation (some (q, some p.receipt)) })
          else (.refused, r)

/-- The decoded guarded reservation has the same reply and complete successor
as the model, even during a different pending reservation. -/
public theorem begin_project (steps : Relation.ReflTransGen State.Step (.initial scope route pos) s) (q : Request) :
    (project s).begin q = (s.begin q).map some project := by
  by_cases sc : q.scope = s.scope
  · cases saved : s.receipt q.operation with
    | some r => by_cases eq : r.request = q <;> simp [Rows.begin, State.begin, project, sc, saved, eq, Prod.map]
    | none => cases pending : s.pending with
      | none =>
        by_cases eligible : q.valid = true ∧ Matches q s.scope s.current s.watermark
        · simp [Rows.begin, State.begin, project, sc, saved, pending, eligible, eligible.2.2.1, eligible.2.2.2, Prod.map]
          funext k; by_cases eq : k = q.operation <;> simp [eq, saved, Ne.symm]
        · have no : ¬ (q.valid = true ∧ q.expected = s.current ∧ q.watermark = s.watermark) := fun h => eligible ⟨h.1, sc, h.2⟩
          simp [Rows.begin, State.begin, project, sc, saved, pending, Matches, no, Prod.map]
      | some other =>
        obtain ⟨_, ⟨_, route, pos⟩, _⟩ := held steps other pending; by_cases eq : other = q
        · subst other; simp [Rows.begin, State.begin, project, sc, saved, pending, route, pos, Prod.map]
        · by_cases same : other.operation = q.operation <;> simp [Rows.begin, State.begin, project, sc, saved, pending, eq, same, Prod.map]
  · simp [Rows.begin, State.begin, project, sc, Prod.map]

/-- The decoded companion update publishes the first evidence, preserving
the whole operation table on every replay, conflict and refusal. -/
public theorem install_project (steps : Relation.ReflTransGen State.Step (.initial scope route pos) s) (p : VerifiedPromotion) :
    (project s).install p = (s.install p).map id project := by
  by_cases sc : p.ready.request.scope = s.scope
  · cases saved : s.receipt p.ready.request.operation with
    | some r => by_cases eq : r.request = p.ready.request <;> simp [Rows.install, State.install, project, sc, saved, eq, Prod.map]
    | none => cases pending : s.pending with
      | none => simp [Rows.install, State.install, project, sc, saved, pending, Prod.map]
      | some other =>
        by_cases eq : other = p.ready.request
        · subst other; obtain ⟨_, exact, _⟩ := held steps _ pending
          simp [Rows.install, State.install, project, State.publish, sc, saved, pending, exact, exact.2.1, exact.2.2, Prod.map]
          funext k; by_cases h : k = p.ready.request.operation <;> simp [h, VerifiedPromotion.receipt, Ne.symm]
        · by_cases same : other.operation = p.ready.request.operation <;> simp [Rows.install, State.install, project, sc, saved, pending, eq, same, Prod.map]
  · simp [Rows.install, State.install, project, sc, Prod.map]

/-- Apply only committed writes in serialization order, retaining a write
whose reply was lost and omitting a transaction that rolled back. -/
public def Rows.replay (r : Rows) (log : List Command) : Rows :=
  log.foldl (fun rows command => match command with | .begin q => (rows.begin q).2 | .install p => (rows.install p).2) r

/-- Decoding the full committed prefix gives the same operation table,
pending pointer, writer and watermark as replaying the route history. -/
public theorem replay_project (steps : Relation.ReflTransGen State.Step (.initial scope route pos) s) (log : List Command) :
    (project s).replay log = project (replay s log) := by
  induction log generalizing s with | nil => rfl | cons cmd _ ih => cases cmd with
    | begin q => change ((project s).begin q).2.replay _ = _; rw [begin_project steps]; exact ih (steps.tail (.begin q))
    | install p => change ((project s).install p).2.replay _ = _; rw [install_project steps]; exact ih (steps.tail (.install p))

/-- If an exact first install is interrupted, retrying the reservation on
either immediately recovered snapshot reveals which side committed. -/
public theorem interrupted_install (steps : Relation.ReflTransGen State.Step (.initial scope route pos) s)
    (p : VerifiedPromotion) (pending : s.pending = some p.ready.request) :
    let after := ((project s).install p).2
    (project s).begin p.ready.request = (some .pending, project s) ∧
    after.begin p.ready.request = (some (.completed p.receipt), after) ∧
    after.observe = some (.active p.ready.request.candidate p.ready.fence.watermark) := by
  obtain ⟨_, exact, fresh⟩ := held steps _ pending
  obtain ⟨_, view, before, after⟩ := State.unobserved_install_recovery pending fresh exact
  have next := steps.tail (State.Step.install p); dsimp only
  rw [install_project steps]; change _ ∧ (project (s.install p).2).begin _ = _ ∧ (project (s.install p).2).observe = _
  rw [begin_project steps, before, begin_project next, after, observe_project next, view]; exact ⟨rfl, rfl, rfl⟩

/-- Inserting a pending operation without its companion pointer would leave
the old writer visible and the exact retry unable to return a valid answer. -/
public theorem missing_pointer (q : Request) (valid : q.valid = true) :
    let start := project (State.initial q.scope q.expected q.watermark)
    let reserved := (start.begin q).2
    let torn := { reserved with pending := none }
    reserved.observe = some (.pending q) ∧ torn.observe = some (.active q.expected q.watermark) ∧
      (torn.begin q).1 = none := by simp [Rows.begin, Rows.observe, project, State.initial, valid, Matches]

/-- Recover the committed operation row before assuming any retry reply.
The exact join immediately precedes the protected installation. -/
public theorem operation_after_handoff {before closed after : AuthorityHandoff.State Command}
    {epoch laterEpoch : Nat} {log laterLog : List Command} {initial : State} {p : VerifiedPromotion}
    (steps : Relation.ReflTransGen State.Step (.initial scope route pos) initial)
    (pending : ((project initial).replay log).observe = some (.pending p.ready.request))
    (authorized : before.CanAuthorize epoch (log ++ [.install p]))
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize epoch _ authorized) closed)
    (fenced : closed.admission = .fenced) (history : Relation.ReflTransGen AuthorityHandoff.State.Step closed after)
    (later : after.CanAuthorize laterEpoch laterLog) :
    let rows := (project initial).replay laterLog
    ¬ after.CanUse epoch ∧ rows.scope = p.ready.request.scope ∧
      rows.operations p.ready.request.operation = some (p.ready.request, some p.receipt) ∧
      rows.begin p.ready.request = (some (.completed p.receipt), rows) := by
  have reachable (xs : List Command) := steps.trans (replay_prefix initial (List.nil_prefix (l := xs)))
  rw [replay_project steps, observe_project (reachable log)] at pending
  have reserved : (replay initial log).pending = some p.ready.request := by grind [State.view]
  obtain ⟨_, exact, fresh⟩ := held (reachable log) _ reserved
  obtain ⟨excluded, scope, saved, _⟩ := replay_after_install_handoff reserved fresh exact authorized drain fenced history later
  dsimp only; rw [replay_project steps, begin_project (reachable laterLog), State.begin_replay scope.symm saved rfl]
  exact ⟨excluded, scope, by simp [project, saved, VerifiedPromotion.receipt], rfl⟩

/-- A decoded pending join identifies the first installation. Protecting that
commit preserves the exact receipt at any later log eligible for authorization.
The coordinator sees it if begin returns the answer decoded at that log. -/
public theorem retry_after_handoff {before closed after : AuthorityHandoff.State Command}
    {epoch laterEpoch : Nat} {log laterLog : List Command} {initial : State} {p : VerifiedPromotion}
    (steps : Relation.ReflTransGen State.Step (.initial scope route pos) initial)
    (pending : ((project initial).replay log).observe = some (.pending p.ready.request))
    (authorized : before.CanAuthorize epoch (log ++ [.install p]))
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize epoch _ authorized) closed)
    (fenced : closed.admission = .fenced) (history : Relation.ReflTransGen AuthorityHandoff.State.Step closed after)
    (later : after.CanAuthorize laterEpoch laterLog) {routes : Routes} {s t : World} {reply : Begin}
    (decoded : (((project initial).replay laterLog).begin p.ready.request).1 = some reply)
    (observed : routes.begin p.ready.request s = .ok reply t) (backend : Backend) :
    let rows := (project initial).replay laterLog
    ¬ after.CanUse epoch ∧
      rows.begin p.ready.request = (some (.completed p.receipt), rows) ∧
      Promotion.run routes backend p.ready.request s = .ok (.published p.receipt) t := by
  obtain ⟨excluded, _, _, recovered⟩ := operation_after_handoff steps pending authorized drain fenced history later
  rw [recovered] at decoded; cases Option.some.inj decoded; exact ⟨excluded, recovered, run_completed (promotion := p) observed backend⟩

/-- A reservation earlier in the log need not identify the final install
as the first. Different checked evidence for the same request replays the
original receipt when another installation intervenes. -/
public theorem intervening_install : ∃ (q : Request) (first last : VerifiedPromotion),
      let start := project (State.initial q.scope q.expected q.watermark)
      let reserved := (start.begin q).2
      let installed := (reserved.install first).2
      first.ready.request = q ∧ last.ready.request = q ∧ reserved.observe = some (.pending q) ∧
      first.receipt ≠ last.receipt ∧ installed.install last = (.published first.receipt, installed) ∧
      installed.begin q = (some (.completed first.receipt), installed) := by
  obtain ⟨q, first, last, same, other, _, _, saved, _, different, _⟩ := same_route_different_retry
  let start := State.initial q.scope q.expected q.watermark
  have reserved : (start.begin q).2.pending = some q := by simp [start, State.initial, State.begin, same ▸ first.ready.valid, Matches]
  have steps := Relation.ReflTransGen.single (State.Step.begin (state := start) q); have installed := steps.tail (.install first)
  change ((start.begin q).2.install first).2.receipt q.operation = some first.receipt at saved
  have scope : q.scope = ((start.begin q).2.install first).2.scope := (replay_scope start [.begin q, .install first]).symm
  refine ⟨q, first, last, same, other, ?_, different, ?_, ?_⟩ <;>
    rw [begin_project (s := start) (scope := q.scope) (route := q.expected) (pos := q.watermark) .refl] <;> simp only [Prod.map]
  · rw [observe_project steps, State.view, reserved]
  · rw [install_project steps]; simp only [Prod.map]
    rw [install_project installed, State.install_replay (other ▸ scope) (by rw [other]; exact saved) (same.trans other.symm)]; rfl
  · rw [install_project steps]; simp only [Prod.map]; rw [begin_project installed, State.begin_replay scope saved same]; rfl

end

/-! A route database binds each scope independently. Opening an empty schema
starts from no bindings. Reopening a retained schema changes no rows. Work
at the decoded statement boundary with exact blob comparisons and joins.
A failed statement, readback or commit gives no reply. Recovery decides
whether a call without a reply left the precommit or postcommit snapshot. -/

public inductive Call where
  | provision (scope : String) (route : Route) (position : Position)
  | observe (scope : String)
  | begin (request : Request)
  | install (promotion : VerifiedPromotion)

public def Call.scope : Call → String
  | .provision key .. | .observe key => key
  | .begin q => q.scope
  | .install p => p.ready.request.scope

public inductive Reply where
  | provision (answer : Provision)
  | observe (answer : View)
  | begin (answer : Begin)
  | install (answer : Install)

/-- Both immutable initial columns survive every change of the mutable ones. -/
public abbrev Binding (α : Type) := Option (Route × Position × α)

public def encodeBinding : Binding State → Binding Rows
  | none => none
  | some (route, pos, s) => some (route, pos, project s)

public def Reachable (key : String) : Binding State → Prop
  | none => True
  | some (route, pos, s) => Relation.ReflTransGen State.Step (.initial key route pos) s

private def validProvision (key : String) (route : Route) (pos : Position) : Bool :=
  !(key.isEmpty || route.writer.isEmpty || pos.lineage.isEmpty)

/-- Sequential specification including absent scopes and reprovisioning. -/
public def ledger (call : Call) (before : Binding State) : Reply × Binding State :=
  match call with
  | .provision key route pos =>
    if !validProvision key route pos then (.provision .invalid, before)
    else match before with
      | none => (.provision .created, some (route, pos, .initial key route pos))
      | some (initial, cut, _) => (.provision (if route = initial ∧ pos = cut then .existing else .conflict), before)
  | .observe _ => (.observe (before.elim .unknown fun b => b.2.2.view), before)
  | .begin q => match before with | none => (.begin .refused, none) | some (route, pos, s) => (s.begin q).map Reply.begin (some ⟨route, pos, ·⟩)
  | .install p => match before with | none => (.install .refused, none) | some (route, pos, s) => (s.install p).map Reply.install (some ⟨route, pos, ·⟩)

/-- A missing route has no joined operation. A malformed join gives no
decoded answer. A successful insert fills both copies of the initial data.
The guard checks both changed rows on reservation and installation. -/
public def transaction (call : Call) (before : Binding Rows) : Option Reply × Binding Rows :=
  match call with
  | .provision key route pos =>
    if !validProvision key route pos then (some (.provision .invalid), before)
    else match before with
      | none => (some (.provision .created), some (route, pos, ⟨key, route, pos, none, fun _ => none⟩))
      | some (initial, cut, _) => (some (.provision (if initial = route ∧ cut = pos then .existing else .conflict)), before)
  | .observe _ => match before with | none => (some (.observe .unknown), none) | some (_, _, rows) => (rows.observe.map Reply.observe, before)
  | .begin q => match before with
    | none => (some (.begin .refused), none) | some (route, pos, rows) => (rows.begin q).map (Option.map Reply.begin) (some ⟨route, pos, ·⟩)
  | .install p => match before with
    | none => (some (.install .refused), none) | some (route, pos, rows) => (rows.install p).map (some ∘ Reply.install) (some ⟨route, pos, ·⟩)

public theorem transaction_ledger (call : Call) (before : Binding State) (ok : Reachable call.scope before) :
    transaction call (encodeBinding before) = (ledger call before).map some encodeBinding ∧
      Reachable call.scope (ledger call before).2 := by
  rcases before with _ | ⟨initial, cut, s⟩
  · cases call with
    | provision _ _ _ => simp only [transaction, ledger, encodeBinding, Call.scope]; split <;> exact ⟨rfl, by first | trivial | exact .refl⟩
    | _ => exact ⟨rfl, trivial⟩
  · change Relation.ReflTransGen State.Step _ s at ok; cases call with
    | provision key route pos =>
      simp only [transaction, ledger, encodeBinding]; split; · exact ⟨rfl, ok⟩
      by_cases h : initial = route ∧ cut = pos <;> simp [h, eq_comm]
      · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, ok⟩
      · exact ⟨rfl, ok⟩
    | observe _ => simp only [transaction, encodeBinding, observe_project ok]; exact ⟨rfl, ok⟩
    | begin q => simp only [transaction, encodeBinding, begin_project ok]; exact ⟨rfl, ok.tail (.begin q)⟩
    | install p => simp only [transaction, encodeBinding, install_project ok]; exact ⟨rfl, ok.tail (.install p)⟩

public inductive Outcome where
  | rollback
  | lost
  | returned

/-- Use the write commit or the read snapshot, regardless of reply delay.
For a rollback choose any point in the attempt. A lost reply can use the
end of the observation interval as its upper bound. -/
public structure Attempt where
  call : Call
  outcome : Outcome
  invoked : Nat
  point : Nat
  finished : Nat
  started : invoked ≤ point
  bounded : point ≤ finished

public abbrev File (α : Type) := String → Binding α

/-- Collect answers in serialization order, retaining the state change
even when the caller received no answer after commit. -/
public def run (execute : Call → Binding α → Option Reply × Binding α) (file : File α) : List Attempt → List (Option Reply) × File α
  | [] => ([], file)
  | a :: rest =>
    let result := execute a.call (file a.call.scope)
    let next := run execute (match a.outcome with | .rollback => file | .lost | .returned => Function.update file a.call.scope result.2) rest
    ((match a.outcome with | .returned => result.1 | .lost | .rollback => none) :: next.1, next.2)

public def sequential (call : Call) (before : Binding State) : Option Reply × Binding State := (ledger call before).map some id

/-- All scopes, observed answers and the complete recovered snapshot
agree at every finite cut, including cuts after an interrupted commit. -/
public theorem run_ledger (file : File State) (history : List Attempt) (ok : ∀ key, Reachable key (file key)) :
    run transaction (encodeBinding ∘ file) history = (run sequential file history).map id (encodeBinding ∘ ·) ∧
    ∀ key, Reachable key ((run sequential file history).2 key) := by
  induction history generalizing file with
  | nil => exact ⟨rfl, ok⟩
  | cons a _ ih =>
    obtain ⟨step, valid⟩ := transaction_ledger a.call _ (ok a.call.scope)
    let next := Function.update file a.call.scope (ledger a.call (file a.call.scope)).2
    have good : ∀ key, Reachable key (next key) := fun key => by by_cases eq : key = a.call.scope <;> simp [next, eq, valid, ok]
    have update : Function.update (encodeBinding ∘ file) a.call.scope (encodeBinding (ledger a.call (file a.call.scope)).2) =
        encodeBinding ∘ next := funext fun key => by by_cases eq : key = a.call.scope <;> simp [next, eq]
    have changed := ih next good; have same := ih file ok
    cases h : a.outcome <;> simp only [run, h, Function.comp_apply, step, Prod.map, sequential, id_eq, update, changed.1, same.1] <;>
      first | exact ⟨trivial, same.2⟩ | exact ⟨rfl, changed.2⟩

private theorem real_time {history : List Attempt} (order : history.Pairwise fun a b => a.point ≤ b.point) :
    history.Pairwise fun a b => a.invoked ≤ b.finished := order.imp fun {a b} le => Nat.le_trans a.started (Nat.le_trans le b.bounded)

/-- SQLite serializes commits and snapshot acquisition. Sorting by those
points makes the witness respect every non-overlapping pair of calls. -/
public theorem sqlite_linearization (history : List Attempt) (order : history.Pairwise fun a b => a.point ≤ b.point) :
    (history.Pairwise fun a b => a.invoked ≤ b.finished) ∧
    run transaction (fun _ => none) history = (run sequential (fun _ => none) history).map id (encodeBinding ∘ ·) ∧
    ∀ key, Reachable key ((run sequential (fun _ => none) history).2 key) :=
  ⟨real_time order, run_ledger (fun _ => none) history (fun _ => trivial)⟩

private theorem retained_step (file : File State) (call : Call) {key : String} {initial : Route} {cut : Position} {s : State}
    (bound : file key = some (initial, cut, s)) :
    ∃ t, Function.update file call.scope (sequential call (file call.scope)).2 key = some (initial, cut, t) ∧
      Relation.ReflTransGen State.Step s t := by
  by_cases eq : key = call.scope
  · subst key; rw [Function.update_self, bound]; cases call with
    | provision => simp only [sequential, ledger]; split <;> exact ⟨s, rfl, .refl⟩
    | observe => exact ⟨s, rfl, .refl⟩
    | begin q => exact ⟨_, rfl, .single (.begin q)⟩
    | install p => exact ⟨_, rfl, .single (.install p)⟩
  · exact ⟨s, by simpa [eq] using bound, .refl⟩

private theorem extension {file : File State} {key : String} {initial : Route} {cut : Position} {s : State}
    (bound : file key = some (initial, cut, s)) (later : List Attempt) :
    ∃ t, (run sequential file later).2 key = some (initial, cut, t) ∧ Relation.ReflTransGen State.Step s t := by
  induction later generalizing file s with
  | nil => exact ⟨s, bound, .refl⟩
  | cons a _ ih =>
    obtain ⟨t, updated, kept⟩ := retained_step file a.call bound; obtain ⟨u, after, retained⟩ := ih updated
    cases h : a.outcome <;> simp only [run, h]; exact ih bound; all_goals exact ⟨u, after, kept.trans retained⟩

/-- Restart at any committed snapshot. Reprovisioning or operating on
another scope with the same operation name leaves the original binding
and all earlier receipts intact. -/
public theorem recovered_binding {file : File State} (ok : ∀ key, Reachable key (file key)) {key : String}
    {initial : Route} {cut : Position} {s : State} (bound : file key = some (initial, cut, s)) (later : List Attempt) :
    ∃ t, (run transaction (encodeBinding ∘ file) later).2 key = some (initial, cut, project t) ∧ s.Preserves t := by
  rw [(run_ledger file later ok).1]; obtain ⟨t, eq, kept⟩ := extension bound later
  exact ⟨t, by simp [Prod.map, eq, encodeBinding], State.history_preserves kept⟩

private theorem run_append (file : File State) (history rest : List Attempt) :
    (run sequential file (history ++ rest)).2 = (run sequential (run sequential file history).2 rest).2 := by
  induction history generalizing file with | nil => rfl | cons _ _ ih => simp only [List.cons_append, run]; exact ih _

/-- A pending join at the protected point must still withdraw the route
with the same predecessor, or recover the first receipt on exact retry.
A later reservation can coexist with that historical receipt. -/
public theorem retry_extension {key : String} {initial : Route} {cut : Position} {s t : State}
    (ok : Reachable key (some (initial, cut, s))) (steps : Relation.ReflTransGen State.Step s t) (q : Request)
    (pending : (project s).observe = some (.pending q)) :
    ((project t).observe = some (.pending q) ∧ Matches q (project t).scope (project t).current (project t).watermark ∧
      (project t).begin q = (some .pending, project t)) ∨
    ∃ r, r.request = q ∧ (project t).operations q.operation = some (q, some r) ∧
      (project t).begin q = (some (.completed r), project t) := by
  change Relation.ReflTransGen State.Step (.initial key initial cut) s at ok
  rw [observe_project ok] at pending; have same : s.pending = some q := by grind [State.view]
  obtain ⟨_, exact, fresh⟩ := held ok q same
  have prior : s.begin q = (.pending, s) := by simp [State.begin, same, exact.1, fresh]
  rw [begin_project (ok.trans steps)]
  rcases State.reservation_survives prior steps with still | ⟨r, eq, replayed⟩
  · left; have reserved := State.begin_pending (state := t) (request := q) (by rw [still])
    rw [still] at reserved; have pointer : t.pending = some q := by grind [State.view]
    rw [observe_project (ok.trans steps), still]; exact ⟨congrArg some reserved, (held (ok.trans steps) _ pointer).2.1, rfl⟩
  · have saved : t.receipt q.operation = some r := by clear * - replayed; grind [State.begin]
    rw [replayed]; exact .inr ⟨r, eq, by simp [project, saved, eq], rfl⟩

/-- A PostgreSQL route writer may be replaced independently of the data
writer. The entries here describe logical snapshots, including replies
that may still be in flight. They need not be physical WAL records. -/
public theorem postgres_handoff {before closed after : AuthorityHandoff.State Attempt} {epoch laterEpoch : Nat}
    {history later : List Attempt} (authorized : before.CanAuthorize epoch history)
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize epoch history authorized) closed)
    (fenced : closed.admission = .fenced) (handoff : Relation.ReflTransGen AuthorityHandoff.State.Step closed after)
    (ready : after.CanAuthorize laterEpoch later) (ordered : later.Pairwise fun a b => a.point ≤ b.point) :
    ¬ after.CanUse epoch ∧ (later.Pairwise fun a b => a.invoked ≤ b.finished) ∧
    run transaction (fun _ => none) later =
      (run sequential (fun _ => none) later).map id (encodeBinding ∘ ·) ∧
    ∀ key initial cut rows, (run transaction (fun _ => none) history).2 key =
        some (initial, cut, rows) →
      ∃ s t, project s = rows ∧ Reachable key (some (initial, cut, s)) ∧
        (run transaction (fun _ => none) later).2 key = some (initial, cut, project t) ∧
        Relation.ReflTransGen State.Step s t ∧ s.Preserves t := by
  obtain ⟨excluded, rest, rfl⟩ := handoff_recovery authorized drain fenced handoff ready
  have refined := (run_ledger (fun _ => none) (history ++ rest) (fun _ => trivial)).1
  refine ⟨excluded, real_time ordered, refined, fun key initial cut rows bound => ?_⟩
  obtain ⟨start, valid⟩ := run_ledger (fun _ => none) history (fun _ => trivial)
  change (run transaction (encodeBinding ∘ fun _ => none) history).2 key = _ at bound; rw [start] at bound
  change encodeBinding ((run sequential (fun _ => none) history).2 key) = _ at bound; specialize valid key
  rcases h : (run sequential (fun _ => none) history).2 key with _ | ⟨i, c, s⟩
  · rw [h] at bound; contradiction
  · rw [h] at bound valid; simp only [encodeBinding, Option.some.injEq, Prod.mk.injEq] at bound; obtain ⟨rfl, rfl, rfl⟩ := bound
    obtain ⟨t, result, steps⟩ := extension h rest
    exact ⟨s, t, rfl, valid, by change (run transaction (encodeBinding ∘ fun _ => none) _).2 _ = _; rw [refined]; simp [Prod.map, run_append, result, encodeBinding],
      steps, State.history_preserves steps⟩

end Hydra.Completion.PromotionRoute.Decoded
