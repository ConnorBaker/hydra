module

public import HydraCompletionPromotion.Coordinator
public import HydraCompletionLaws.PromotionRoute
import all HydraCompletionPromotion.Coordinator
import all HydraCompletionLaws.PromotionRoute

/-!
# Promotion when the old writer is unreachable

A reply to either a read or a mutation must first protect its snapshot in an
authority that survives loss of the writer. Closing acknowledgement admission
there fixes the last protected prefix. An independent execution authority
then excludes old commits durably. A candidate still has to show that it has
applied the protected prefix.

Closing acknowledgement admission alone can leave the old execution alive.
Excluding the old execution alone can leave the last acknowledged prefix
unknown. The two observations must bind the same retained request.
-/

namespace Hydra.Completion.Promotion.PartitionFence

/-- A frozen acknowledgement watermark for an exact promotion. -/
public structure Cut where
  /-- The operation that closed acknowledgement admission. -/
  request : Request
  /-- The final position protected by that authority. -/
  watermark : Position
  deriving DecidableEq, Repr

/-- The deployment authority confirms durable exclusion of an old incarnation
for this request. No old commit may take effect after confirmation, including
one from an in-flight request or a restarted writer. -/
public structure Exclusion where
  /-- The exact operation and incarnation covered by the exclusion. -/
  request : Request
  deriving DecidableEq, Repr

/-- One incarnation's acknowledgement authority, retained independently of
the writer. Backends implement these transitions at one linearization point. -/
public structure Acknowledgements where
  /-- The authority scope of the protected replies. -/
  scope : String
  /-- The incarnation permitted to authorize replies while open. -/
  writer : Route
  /-- The latest protected prefix on this incarnation's journal. -/
  watermark : Position
  /-- The first exact operation to close this incarnation's admission. -/
  closedBy : Option Request := none

namespace Acknowledgements

/-- Protect the position of a reply before exposing it. The caller supplies a
verified position for the committed or observed snapshot. -/
public def authorize (state : Acknowledgements) (scope : String) (writer : Route) (position : Position) :
    Bool × Acknowledgements :=
  if state.closedBy = none ∧ scope = state.scope ∧ writer = state.writer ∧ position.Covers state.watermark then
    (true, { state with watermark := position })
  else (false, state)

/-- Close acknowledgement admission and capture its current protected
position together. Exact retries recover the same cut. -/
public def close (state : Acknowledgements) (request : Request) : Option Cut × Acknowledgements :=
  match state.closedBy with
  | some original =>
    if original = request then (some ⟨original, state.watermark⟩, state) else (none, state)
  | none =>
    if request.valid = true ∧ request.scope = state.scope ∧ request.expected = state.writer ∧
        state.watermark.Covers request.watermark then
      (some ⟨request, state.watermark⟩, { state with closedBy := some request })
    else (none, state)

private theorem authorize_effect {before after : Acknowledgements} {scope : String}
    {writer : Route} {position : Position} (authorized : before.authorize scope writer position = (true, after)) :
    after.watermark = position ∧ position.Covers before.watermark := by
  unfold authorize at authorized; split at authorized
  · rename_i h; cases authorized; exact ⟨rfl, h.2.2.2⟩
  · cases authorized

private theorem close_effect {before after : Acknowledgements} {operation : Request} {cut : Cut}
    (closed : before.close operation = (some cut, after)) :
    cut = ⟨operation, before.watermark⟩ ∧ after.watermark = before.watermark ∧
      after.closedBy = some operation := by
  cases stored : before.closedBy <;> simp only [close, stored] at closed <;> split at closed <;> cases closed
  · exact ⟨rfl, rfl, rfl⟩
  · subst_vars; exact ⟨rfl, rfl, stored⟩

/-- The authoritative transitions of this incarnation's reply gate. Delivery
or loss of a reply is independent of these effects. -/
public inductive Step : Acknowledgements → Acknowledgements → Prop where
  /-- Protect and authorize delivery of a particular snapshot. -/
  | authorize {before after : Acknowledgements} (scope : String) (writer : Route) (position : Position)
      (authorized : before.authorize scope writer position = (true, after)) : Step before after
  /-- Close admission or replay the already committed close. -/
  | close {before after : Acknowledgements} (operation : Request) (cut : Cut)
      (closed : before.close operation = (some cut, after)) : Step before after

private theorem Step.preserves {before after : Acknowledgements} (step : Step before after) :
    after.watermark.Covers before.watermark := by
  cases step with
  | authorize _ _ _ h => exact (authorize_effect h).1.symm ▸ (authorize_effect h).2
  | close _ _ h => rw [(close_effect h).2.1]; exact ⟨rfl, Nat.le_refl _⟩

private theorem preserves {before after : Acknowledgements} (history : Relation.ReflTransGen Step before after) :
    after.watermark.Covers before.watermark := by
  induction history with
  | refl => exact ⟨rfl, Nat.le_refl _⟩
  | tail _ step ih => exact step.preserves.trans ih

/-- The final reply gate covers every authorization, including a reply
whose delivery is delayed until after close or lost altogether. -/
public theorem authorized_prefix {before next later : Acknowledgements} {scope writer pos}
    (ack : before.authorize scope writer pos = (true, next))
    (steps : Relation.ReflTransGen Step next later) : later.watermark.Covers pos := by
  rw [← (authorize_effect ack).1]; exact preserves steps

/-- Once acknowledgement admission is closed for a request, no subsequent
transition can authorize a new reply, advance the watermark, or accept a
different close request; exact retries return the original cut unchanged. -/
public theorem closed_fences_replies {before next later : Acknowledgements}
    {req : Request} {cut : Cut}
    (closed : before.close req = (some cut, next))
    (history : Relation.ReflTransGen Step next later) :
    later.closedBy = some req ∧
      later.watermark = cut.watermark ∧
      (∀ scope writer pos, later.authorize scope writer pos = (false, later)) ∧
      later.close req = (some cut, later) ∧
      (∀ other, other ≠ req → later.close other = (none, later)) := by
  have ⟨cutEq, wmEq, cbEq⟩ := close_effect closed
  have inv : ∀ {s : Acknowledgements}, s.closedBy = some req → s.watermark = cut.watermark →
      ∀ {t : Acknowledgements}, Relation.ReflTransGen Step s t →
        t.closedBy = some req ∧ t.watermark = cut.watermark := by
    intro s hs hw t steps
    induction steps with
    | refl => exact ⟨hs, hw⟩
    | tail _ step ih =>
      obtain ⟨hclosed, hwm⟩ := ih
      cases step with
      | authorize _ _ _ auth =>
        unfold authorize at auth; simp [hclosed] at auth
      | close op c hcl =>
        simp only [close, hclosed] at hcl
        split at hcl
        · rename_i same; cases hcl; exact ⟨hclosed, hwm⟩
        · cases hcl
  obtain ⟨fc, fw⟩ := inv cbEq (by rw [cutEq, wmEq]) history
  refine ⟨fc, fw, fun scope writer pos => ?_, ?_, fun other ne => ?_⟩
  · simp [authorize, fc]
  · simp [close, fc, fw, cutEq]
  · simp [close, fc, Ne.symm ne]

end Acknowledgements

private def validCut (request : Request) (cut : Cut) : Prop :=
  request.valid = true ∧ cut.request = request ∧ cut.watermark.Covers request.watermark

private instance (request : Request) (cut : Cut) : Decidable (validCut request cut) :=
  inferInstanceAs (Decidable
    (request.valid = true ∧ cut.request = request ∧ cut.watermark.Covers request.watermark))

/-- Join a frozen acknowledgement cut and an independently confirmed durable
execution exclusion. A missing exclusion cannot confirm a fence. -/
public def check (request : Request) (cut : Cut) (excluded : Option Exclusion) : Option Fence :=
  if validCut request cut ∧ excluded = some ⟨request⟩ then
    some ⟨request, cut.watermark⟩
  else none

/-- Every accepted fence comes from the exact joined evidence and retains the
whole acknowledgement cutoff. -/
public theorem check_sound {request : Request} {cut : Cut} {excluded : Option Exclusion} {fence : Fence}
    (accepted : check request cut excluded = some fence) :
    cut.request = request ∧ excluded = some ⟨request⟩ ∧ fence = ⟨request, cut.watermark⟩ ∧
      fence.watermark.Covers request.watermark := by
  unfold check at accepted; split at accepted
  · rename_i joined
    have exactFence := (Option.some.inj accepted).symm
    exact ⟨joined.1.2.1, joined.2, exactFence, exactFence.symm ▸ joined.1.2.2⟩
  · contradiction

/-- The exclusive supervisor for one physical incarnation. A stop observation
covers every backend, including work already admitted. A paused process or a
lost response leaves `stopped` false. The restart hold survives supervisor loss. -/
public structure Supervisor where
  /-- The pinned old incarnation. -/
  writer : Route
  /-- The first request that durably prohibited launches. -/
  heldBy : Option Request
  /-- Positive confirmation that no old execution remains. -/
  stopped : Bool

namespace Supervisor

/-- Only a stopped writer with a retained hold for this operation is excluded. -/
public def confirm (state : Supervisor) (request : Request) : Option Exclusion :=
  if state.writer = request.expected ∧ state.heldBy = some request ∧ state.stopped = true then
    some ⟨request⟩
  else none

/-- A launch is serialized with hold acquisition through process start. A
cached transaction can still commit while the hold is in force, until stop.
Unchanged observations (including lost replies) need no transition. -/
public inductive Step : Supervisor → Supervisor → Prop where
  /-- Reserve the restart prohibition, even while the writer remains live. -/
  | hold {s : Supervisor} (request : Request) (matchesWriter : s.writer = request.expected)
      (free : s.heldBy = none) : Step s { s with heldBy := some request }
  /-- Observe termination of the pinned writer and all its backends. -/
  | stop (s : Supervisor) : Step s { s with stopped := true }
  /-- Launching the old writer invalidates a previous stop observation. -/
  | launch {s : Supervisor} (free : s.heldBy = none) : Step s { s with stopped := false }
  /-- Include the final effects of a transaction admitted before withdrawal. -/
  | commit {s : Supervisor} (live : s.stopped = false) : Step s s

/-- A confirmed exclusion holds permanently across all supervisor transitions:
neither launch nor commit can execute from any reachable successor, and exact
re-confirmation succeeds. -/
public theorem confirm_excludes_commits {s : Supervisor} {req : Request}
    (excluded : s.confirm req = some ⟨req⟩) :
    ∀ later, Relation.ReflTransGen Step s later →
      later.heldBy = some req ∧ later.stopped = true ∧
      later.confirm req = some ⟨req⟩ ∧
      (∀ t, ¬ Step later t ∨ t = later) ∧
      (∀ {t}, Step later t → t.heldBy = some req ∧ t.stopped = true) := by
  have ⟨hw, hh, hs⟩ : s.writer = req.expected ∧ s.heldBy = some req ∧ s.stopped = true := by
    unfold confirm at excluded; split at excluded
    · assumption
    · contradiction
  have stay : ∀ {t : Supervisor}, Relation.ReflTransGen Step s t →
      t.writer = req.expected ∧ t.heldBy = some req ∧ t.stopped = true := by
    intro t steps
    induction steps with
    | refl => exact ⟨hw, hh, hs⟩
    | tail _ step ih =>
      obtain ⟨tw, th, ts⟩ := ih
      cases step with
      | hold _ _ free => simp [th] at free
      | stop => exact ⟨tw, th, rfl⟩
      | launch free => simp [th] at free
      | commit live => simp [ts] at live
  intro later steps
  obtain ⟨lw, lh, ls⟩ := stay steps
  refine ⟨lh, ls, by simp [confirm, lw, lh, ls], fun t => ?_, fun step => (stay (steps.tail step)).2⟩
  by_cases h : Step later t
  · right
    cases h with
    | hold _ _ free => simp [lh] at free
    | stop => cases later; simp only at ls; subst ls; rfl
    | launch free => simp [lh] at free
    | commit live => simp [ls] at live
  · left; exact h

end Supervisor

/-- End-to-end partition promotion refinement: closing the off-writer
acknowledgement register at `cut`, confirming durable exclusion via the
exclusive supervisor for `request`, and verifying applied successor coverage
on the pinned lineage produces a `VerifiedPromotion` that publishes the
successor epoch, serves the applied journal covering the closed watermark,
and permanently fences both the old acknowledgement register and the old
writer incarnation across all subsequent transitions. -/
public theorem provider_promotion_refines {request : Request} {cut : Cut}
    {ackBefore ackNext : Acknowledgements} {sup : Supervisor}
    {replayed activated : Observation} {fence : Fence} {p : VerifiedPromotion}
    {closed : AuthorityHandoff.State Entry}
    (closedAck : ackBefore.close request = (some cut, ackNext))
    (supExcluded : sup.confirm request = some ⟨request⟩)
    (checked : check request cut (sup.confirm request) = some fence)
    (verified : verify ⟨request, fence, replayed, activated⟩ = some p)
    (fenced : closed.admission = .fenced)
    (oldEpoch : closed.authority.writer.epoch = request.expected.epoch)
    (journal : Position → List Entry)
    (atCut : closed.authority.protectedLog = journal cut.watermark)
    (coverage : ∀ {applied required}, applied.Covers required → journal required <+: journal applied) :
    p.ready.request = request ∧ p.ready.fence = fence ∧
      (∃ next, closed.Step next ∧ next.route = some request.candidate.epoch ∧
        next.CanAuthorize request.candidate.epoch (journal activated.applied) ∧
        ¬ next.CanUse request.expected.epoch) ∧
      (∀ ackLater, Relation.ReflTransGen Acknowledgements.Step ackNext ackLater →
        ackLater.watermark = cut.watermark ∧
        ∀ scope writer pos, ackLater.authorize scope writer pos = (false, ackLater)) ∧
      (∀ supLater, Relation.ReflTransGen Supervisor.Step sup supLater →
        supLater.heldBy = some request ∧ supLater.stopped = true) := by
  have ⟨_, _, fenceEq, _⟩ := check_sound checked
  have receipt := receipt_of_verify verified
  simp only [VerifiedPromotion.receipt, Receipt.mk.injEq] at receipt
  have reqEq : p.ready.request = request := receipt.1
  have fenEq : p.ready.fence = fence := receipt.2.1
  have actEq : p.activated = activated := receipt.2.2.2
  have ⟨next, step, route, _, applied⟩ := p.denotesPublish closed journal fenced
    (by rw [reqEq]; exact oldEpoch) (by rw [fenEq, fenceEq]; exact atCut) coverage
  rw [reqEq] at route
  rw [actEq] at applied
  have serving : next.admission = .serving ∧ request.candidate.epoch = next.authority.writer.epoch := by
    unfold AuthorityHandoff.State.route at route; split at route <;> simp_all
  have oldExcluded := AuthorityHandoff.State.cached_route_fenced fenced (.single step)
  rw [oldEpoch] at oldExcluded
  refine ⟨reqEq, fenEq,
    ⟨next, step, route, applied ▸ ⟨⟨by simp [serving.1], serving.2⟩, serving.2, next.authority.covers, List.prefix_rfl⟩, oldExcluded⟩,
    fun ackLater steps =>
      let ⟨_, wm, auth, _⟩ := Acknowledgements.closed_fences_replies closedAck steps
      ⟨wm, auth⟩,
    fun supLater steps =>
      let ⟨lh, ls, _⟩ := Supervisor.confirm_excludes_commits supExcluded supLater steps
      ⟨lh, ls⟩⟩

/-- Independent authority capabilities used in the order required by the
partition handoff. Each must retain its evidence under exact retry. -/
public structure Sources where
  /-- Atomically close and read acknowledgement admission without contacting
  the old SQL endpoint. -/
  closeAcknowledgements : Request → IO (Option Cut)
  /-- Exclude the exact old writer at its execution boundary, or report that
  exclusion cannot be confirmed. The old SQL connection is unnecessary. -/
  excludeWriter : Cut → IO (Option Exclusion)

/-- Obtain the two independent facts for an already reserved promotion.
An invalid or unrelated cut cannot trigger a writer exclusion. -/
public def Sources.fence (sources : Sources) (request : Request) : IO (Option Fence) := do
  if !request.valid then return none
  let some cut ← sources.closeAcknowledgements request | return none
  unless validCut request cut do return none
  return check request cut (← sources.excludeWriter cut)

/-- A hold without a confirmed stop (including a timeout or an unreachable
process) still permits an in-flight commit. Even a valid cut cannot fence it. -/
public theorem Supervisor.live_not_excluded (q : Request) (cut : Cut) :
    let held : Supervisor := ⟨q.expected, some q, false⟩
    held.Step held ∧ held.confirm q = none ∧ check q cut (held.confirm q) = none := by
  intro held
  exact ⟨.commit rfl, by simp [held, confirm], by simp [held, confirm, check]⟩

open Hydra.WP

variable {q : Request} {routes : Routes} {backend : Backend} {a b c d : World}

/-- A partition can prevent progress indefinitely. On an unconfirmed
exclusion the coordinator returns at that exact boundary, without replay,
activation or installation, even after a successful acknowledgement close. -/
public theorem Sources.refuse_unconfirmed {src : Sources} {cut : Cut}
    (valid : q.valid) (pending : routes.begin q a = .ok .pending b)
    (uses : backend.fence = src.fence)
    (closed : src.closeAcknowledgements q b = .ok (some cut) c)
    (same : cut.request = q) (covers : cut.watermark.Covers q.watermark)
    (unknown : src.excludeWriter cut c = .ok none d) :
    run routes backend q a = .ok (.refused .fence) d := by
  have missing : src.fence q b = .ok none d := by
    simp only [fence, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      EIO.bind_of_ok _ closed, validCut, same, covers, and_self, EIO.bind_of_ok _ unknown,
      check, reduceCtorEq, and_false]
    exact EIO.pure_eq _ _
  rw [← uses] at missing
  simp only [run, runM, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    EIO.bind_of_ok _ pending, EIO.bind_of_ok _ missing]
  exact EIO.pure_eq _ _

/-- Replaying the reservation watermark is insufficient if protection
advanced during withdrawal. Wrong lineage also stops before activation. -/
public theorem refuse_stale_replay {cut : Position} {sample : Observation}
    (valid : q.valid) (pending : routes.begin q a = .ok .pending b)
    (closed : backend.fence q b = .ok (some ⟨q, cut⟩) c) (covers : cut.Covers q.watermark)
    (read : backend.replay q c = .ok (some sample) d) (stale : ¬sample.applied.Covers cut) :
    run routes backend q a = .ok (.refused .replay) d := by
  have refused : Ready.check q ⟨q, cut⟩ sample = none := by
    simp only [Ready.check, stale, ↓reduceDIte]; split_ifs <;> rfl
  simp only [run, runM, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    EIO.bind_of_ok _ pending, EIO.bind_of_ok _ closed, validFence, covers, and_self,
    EIO.bind_of_ok _ read, refused]
  exact EIO.pure_eq _ _

end Hydra.Completion.Promotion.PartitionFence
