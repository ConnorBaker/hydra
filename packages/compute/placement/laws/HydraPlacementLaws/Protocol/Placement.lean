module

public import HydraPlanning.PhaseAdvice
public import HydraPlanning.Planning.Scope
public import HydraPlacementSession.Protocol.Placement.Service
public import HydraSessions.RequestReply
import all HydraPlacementSession.Protocol.Placement.Service

/-! Placement service cardinality objective and scoped request-reply gate. -/

namespace Hydra.Protocol.Placement.Service

open Hydra.Scheduler

variable {s : Snapshot} {p : Snapshot.Plan}

/-- Refining placements preserves and reflects the count objective on the
original hard observation, even when a projected solve is partial. This
does not identify which planner produced the refined placement. -/
public theorem maximumCardinality_advice_iff (advice : PhaseAdvice.Advice s p)
    (valid : s.validate p = .ok ()) :
    Delivered maximumCardinality s advice.result.1 ↔ Delivered maximumCardinality s p := by
  obtain ⟨work, checked⟩ := advice.result_refines valid
  have count : advice.result.1.selected.size = p.selected.size := by
    simpa only [Array.size_map] using congrArg Array.size work
  rw [exchange_iff, exchange_iff, and_iff_left ((s.validate_iff _).mp checked),
    and_iff_left ((s.validate_iff _).mp valid)]
  simp only [maximumCardinality, count]

end Hydra.Protocol.Placement.Service

/-! A caller asks for observations under one comparison tag. This models
the local reply check and its pure continuation. The caller must allocate
different tags to different comparisons and verify the source separately. -/

namespace Hydra.Protocol.Placement.Scope

open Hydra.Controller.Planning (Offers)
open Hydra.Controller.Planning.Scope (Tag Capture)
open Hydra.Scheduler (Snapshot)
open Hydra.Scheduler.PhaseAdvice (Advice)

variable {OperationId Claimant Descriptor α : Type} {offers : Offers OperationId Claimant Descriptor}

/-- The response includes the echoed challenge and the observation payload. -/
public abbrev caller (tag : Tag) (α : Type) :=
  RequestReply.caller tag fun request (reply : Tag × α) => request.Valid ∧ reply.1 = request

/-- Extraction succeeds exactly for a legal two-event exchange carrying
the original request and the received response. -/
public theorem check_iff_trace (c : Capture offers) (echo : Tag) (payload : α) :
    c.check echo payload = some payload ↔
      (caller c.tag α).MTr .ready [.request c.tag, .response (echo, payload)]
        (.accepted (echo, payload)) := by
  rw [Capture.check_eq_some_iff]
  exact ⟨fun h => RequestReply.response_trace ⟨h.1, h.2.1⟩,
    fun trace => ⟨(RequestReply.accepted_trace trace).2.1, (RequestReply.accepted_trace trace).2.2, rfl⟩⟩

/-- Even with different traces or payloads, a single echo can be accepted
for only one tag. Distinct challenges therefore separate repeated calls. -/
public theorem accepted_unique {first second echo : Tag} {a b : α}
    {xs ys : List (RequestReply.Event Tag (Tag × α))}
    (left : (caller first α).MTr .ready xs (.accepted (echo, a)))
    (right : (caller second α).MTr .ready ys (.accepted (echo, b))) :
    first = second :=
  (RequestReply.accepted_trace left).2.2.symm.trans (RequestReply.accepted_trace right).2.2

/-- A pure interpretation of the gate followed by any local comparison
for the captured offers and incumbent. Rejection skips the comparison. -/
public def advise (c : Capture offers) (echo : Tag) (payload : α) {incumbent : Snapshot.Plan}
    (compare : α → Advice offers.snapshot incumbent) : Advice offers.snapshot incumbent :=
  match c.check echo payload with
  | none => .unavailable
  | some value => compare value

/-- Any placement change requires a correlated observation response and
the exact payload's comparison must itself report a change. -/
public theorem changed_trace (c : Capture offers) (echo : Tag) (payload : α)
    {incumbent : Snapshot.Plan} (compare : α → Advice offers.snapshot incumbent)
    (changed : (advise c echo payload compare).result.1 ≠ incumbent) :
    (caller c.tag α).MTr .ready [.request c.tag, .response (echo, payload)]
      (.accepted (echo, payload)) ∧ (compare payload).result.2 = some .changed := by
  unfold advise at changed
  cases checked : c.check echo payload with
  | none => simp [checked, Advice.unavailable_plan] at changed
  | some value =>
    obtain ⟨_, _, rfl⟩ := (c.check_eq_some_iff ..).mp checked
    exact ⟨(check_iff_trace ..).mp checked, (Advice.changed_iff _).mpr (by simpa [checked] using changed)⟩

/-- A reply for another authority, pool or challenge cannot change
placement, regardless of the downstream comparison policy. -/
public theorem unchanged_of_mismatch (c : Capture offers) (echo : Tag) (payload : α)
    {incumbent : Snapshot.Plan} (compare : α → Advice offers.snapshot incumbent)
    (different : echo ≠ c.tag) :
    (advise c echo payload compare).result.1 = incumbent := by
  by_contra changed
  exact different (RequestReply.accepted_trace (changed_trace c echo payload compare changed).1).2.2

end Hydra.Protocol.Placement.Scope
