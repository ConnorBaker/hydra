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

end Supervisor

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
