module

public import HydraCompletionLaws.PromotionRefinement
public import Mathlib.Data.List.Perm.Basic
import all HydraCompletionPromotion.Coordinator
import all HydraAuthority.AuthorityHandoff

/-!
# Shared writer promotion

Several independently observed journals can share a physical writer. One
physical promotion then affects every scope on that writer. Its preparation
needs an exact fence and an applied successor observation for each affected
scope. The deployment supplies a frozen inventory for that effect and checks
that all observations concern the chosen physical candidate.

The inventory and observations may be listed in either order. A checked
inventory gives no common commit order for the journals. If callers observe
invariants across scopes, those observations need a shared authority.
-/

namespace Hydra.Completion.Promotion.SharedWriter

/-- One checked pre-activation observation for each request in a frozen
inventory. Each affected scope occurs once. -/
public structure Prepared (inventory : List Request) where
  private mk ::
  /-- Checked fencing and applied replay observations. -/
  evidence : List Ready
  /-- A physical promotion must have a declared scope. -/
  nonempty : inventory ≠ []
  /-- The inventory identifies each affected scope exactly once. -/
  uniqueScopes : (inventory.map Request.scope).Nodup
  /-- The observations correspond to exactly the retained requests. -/
  permutation : (evidence.map Ready.request).Perm inventory

/-- Check the observations against the whole supplied inventory before
triggering one physical promotion. The provider freezes membership until
the effect and validates the writer and candidate identities. -/
public def check (inventory : List Request) (evidence : List Ready) : Option (Prepared inventory) :=
  if covered : inventory ≠ [] ∧ (inventory.map Request.scope).Nodup ∧
      (evidence.map Ready.request).Perm inventory then
    some ⟨evidence, covered.1, covered.2.1, covered.2.2⟩
  else none

/-- A checked batch contains evidence for the exact request of every affected
scope. The full request includes its expected epoch, candidate and watermark. -/
public theorem Prepared.readyFor {inventory : List Request} (prepared : Prepared inventory)
    {request : Request} (affected : request ∈ inventory) :
    ∃ evidence ∈ prepared.evidence, evidence.request = request :=
  List.mem_map.mp (prepared.permutation.mem_iff.mpr affected)

/-- One missing exact observation prevents activation of the shared writer. -/
public theorem check_rejects_omission {inventory : List Request} {evidence : List Ready} {request : Request}
    (affected : request ∈ inventory) (omitted : request ∉ evidence.map Ready.request) :
    check inventory evidence = none := by
  unfold check
  split
  · rename_i accepted
    exact (omitted (accepted.2.2.mem_iff.mpr affected)).elim
  · rfl

/-- If each retained cut denotes its closed scope and the applied observations
denote covering prefixes, one activation has the journal precondition of
every affected scope. This covers the scopes independently. -/
public theorem Prepared.permits_all {inventory : List Request} (prepared : Prepared inventory)
    (before : Request → AuthorityHandoff.State Entry) (journal : Request → Position → List Entry)
    (closed : ∀ evidence ∈ prepared.evidence, (before evidence.request).admission = .fenced)
    (oldEpoch : ∀ evidence ∈ prepared.evidence,
      (before evidence.request).authority.writer.epoch = evidence.request.expected.epoch)
    (finalCut : ∀ evidence ∈ prepared.evidence,
      (before evidence.request).authority.protectedLog = journal evidence.request evidence.fence.watermark)
    (appliedPrefix : ∀ evidence ∈ prepared.evidence,
      evidence.replayed.applied.Covers evidence.fence.watermark →
      journal evidence.request evidence.fence.watermark <+: journal evidence.request evidence.replayed.applied) :
    ∀ request ∈ inventory, ∃ evidence ∈ prepared.evidence, evidence.request = request ∧
      (before request).admission = .fenced ∧
      (before request).authority.CanPromote
        ⟨request.candidate.epoch, journal request evidence.replayed.applied⟩ := by
  intro request affected
  obtain ⟨evidence, member, rfl⟩ := prepared.readyFor affected
  refine ⟨evidence, member, rfl, closed evidence member, ?_, ?_⟩
  · exact oldEpoch evidence member ▸ Request.epoch_advances evidence.valid
  · rw [finalCut evidence member]
    exact appliedPrefix evidence member evidence.replayedPosition

/-- Two scopes can share a writer while protecting different journal
prefixes. Fencing and covering one can leave a cached old route authoritative
for the other, whose observations the candidate would lose. -/
public theorem scope_fence_does_not_cover_shared_writer :
    ∃ (fenced omitted : AuthorityHandoff.State Nat) (candidate : Fencing.State (List Nat)),
      fenced.admission = .fenced ∧ fenced.authority.CanPromote candidate ∧
      omitted.CanAuthorize 0 [1] ∧ ¬ omitted.authority.CanPromote candidate := by
  let fenced : AuthorityHandoff.State Nat := ⟨⟨⟨0, [0]⟩, [0], List.prefix_rfl⟩, .fenced⟩
  let omitted : AuthorityHandoff.State Nat := ⟨⟨⟨0, [1]⟩, [1], List.prefix_rfl⟩, .serving⟩
  let candidate : Fencing.State (List Nat) := ⟨1, [0]⟩
  have lost : ¬ ([1] : List Nat) <+: [0] := by decide
  exact ⟨fenced, omitted, candidate, rfl, ⟨Nat.zero_lt_one, List.prefix_rfl⟩,
    ⟨⟨AuthorityHandoff.Admission.noConfusion, rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩,
    fun allowed => lost allowed.2⟩

end Hydra.Completion.Promotion.SharedWriter
