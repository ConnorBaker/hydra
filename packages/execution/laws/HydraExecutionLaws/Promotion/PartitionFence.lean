module

public import HydraCompletionPromotion.Coordinator
import all HydraCompletionPromotion.Coordinator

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
  unfold authorize at authorized
  split at authorized
  · rename_i allowed
    have same : { before with watermark := position } = after := congrArg Prod.snd authorized
    exact ⟨by rw [← same], allowed.2.2.2⟩
  · simp at authorized

private theorem close_effect {before after : Acknowledgements} {operation : Request} {cut : Cut}
    (closed : before.close operation = (some cut, after)) :
    cut = ⟨operation, before.watermark⟩ ∧ after.watermark = before.watermark ∧
      after.closedBy = some operation := by
  cases stored : before.closedBy with
  | none =>
    simp only [close, stored] at closed
    split at closed
    · simp only [Prod.mk.injEq, Option.some.injEq] at closed
      obtain ⟨rfl, rfl⟩ := closed
      exact ⟨rfl, rfl, rfl⟩
    · simp at closed
  | some original =>
    simp only [close, stored] at closed
    split at closed
    · rename_i exactOperation
      subst original
      simp only [Prod.mk.injEq, Option.some.injEq] at closed
      obtain ⟨rfl, rfl⟩ := closed
      exact ⟨rfl, rfl, stored⟩
    · simp at closed

/-- After a successful close, exact retry returns the first cut, and new
authorizations are refused even if they use the same still-running writer. -/
public theorem close_freezes {before after : Acknowledgements} {operation : Request} {cut : Cut}
    (closed : before.close operation = (some cut, after)) :
    after.close operation = (some cut, after) ∧
      ∀ scope writer position, after.authorize scope writer position = (false, after) := by
  obtain ⟨rfl, watermark, binding⟩ := close_effect closed
  exact ⟨by simp [close, watermark, binding], fun _ _ _ => by simp [authorize, binding]⟩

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
  | authorize _ _ _ authorized =>
    obtain ⟨watermark, covers⟩ := authorize_effect authorized
    exact watermark.symm ▸ covers
  | close _ _ closed =>
    rw [(close_effect closed).2.1]
    exact ⟨rfl, Nat.le_refl _⟩

private theorem preserves {before after : Acknowledgements} (history : Relation.ReflTransGen Step before after) :
    after.watermark.Covers before.watermark := by
  induction history with
  | refl => exact ⟨rfl, Nat.le_refl _⟩
  | tail _ step ih => exact step.preserves.trans ih

/-- The retained cut covers any earlier authorized reply, including one that
has yet to reach its caller. This applies to replies to reads and mutations. -/
public theorem cut_covers_authorized {before authorizedState closing closedState : Acknowledgements}
    {scope : String} {writer : Route} {position : Position} {operation : Request} {cut : Cut}
    (authorized : before.authorize scope writer position = (true, authorizedState))
    (history : Relation.ReflTransGen Step authorizedState closing)
    (closed : closing.close operation = (some cut, closedState)) :
    cut.watermark.Covers position := by
  rw [(close_effect closed).1, ← (authorize_effect authorized).1]
  exact preserves history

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
  unfold check at accepted
  split at accepted
  · rename_i joined
    have exactFence := (Option.some.inj accepted).symm
    exact ⟨joined.1.2.1, joined.2, exactFence, exactFence.symm ▸ joined.1.2.2⟩
  · simp at accepted

/-- The candidate confirmed by the coordinator covers an earlier authorized
reply through a partition. The joined fence must carry the exact frozen cut
from the independent acknowledgement authority. -/
public theorem verified_promotion_covers_authorized
    (promotion : VerifiedPromotion)
    {before authorizedState closing closedState : Acknowledgements}
    {scope : String} {writer : Route} {position : Position} {cut : Cut} {excluded : Option Exclusion}
    (authorized : before.authorize scope writer position = (true, authorizedState))
    (history : Relation.ReflTransGen Acknowledgements.Step authorizedState closing)
    (closed : closing.close promotion.ready.request = (some cut, closedState))
    (joined : check promotion.ready.request cut excluded = some promotion.ready.fence) :
    promotion.activated.applied.Covers position := by
  have watermark := congrArg Fence.watermark (check_sound joined).2.2.1
  have covers := Acknowledgements.cut_covers_authorized authorized history closed
  exact promotion.protects.1.trans (watermark.symm ▸ covers)

/-- An unreachable writer supplies no execution evidence. The controller
cannot manufacture a fence from the acknowledgement cutoff alone. -/
public theorem missing_exclusion (request : Request) (cut : Cut) :
    check request cut none = none := by
  simp [check]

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

end Hydra.Completion.Promotion.PartitionFence
