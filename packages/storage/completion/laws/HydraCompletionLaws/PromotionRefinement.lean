module

public import HydraCompletionPromotion.Coordinator
public import HydraAuthorityLaws.AuthorityHandoff
public import HydraSemantics.FencedCell
import all HydraCompletionPromotion.Coordinator
import all HydraAuthorityLaws.AuthorityHandoff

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
public theorem Fence.denotesClose
    (fence : Fence) (before : AuthorityHandoff.State Entry)
    (journal : Position → List Entry) (draining : before.admission = .draining)
    (appliedCut : before.authority.CanServe fence.request.expected.epoch (journal fence.watermark)) :
    ∃ closed, before.Step closed ∧ closed.admission = .fenced ∧
      closed.route = none ∧ closed.authority.protectedLog = journal fence.watermark := by
  have cut : before.authority.CanServe before.authority.writer.epoch (journal fence.watermark) :=
    ⟨rfl, appliedCut.2⟩
  exact ⟨before.close _ cut, .close before draining _ cut, rfl, rfl, rfl⟩

/-- A checked installation at the exact closed cut is an allowed journal
handoff. The successor's journal and protected prefix denote the observed
applied history and exact fence watermark, respectively. Route publication
is the point at which the successor can admit ordinary operations. -/
public theorem VerifiedPromotion.denotesPublish
    (promotion : VerifiedPromotion) (before : AuthorityHandoff.State Entry)
    (journal : Position → List Entry) (closed : before.admission = .fenced)
    (sameEpoch : before.authority.writer.epoch = promotion.ready.request.expected.epoch)
    (finalCut : before.authority.protectedLog = journal promotion.ready.fence.watermark)
    (prefixSound : ∀ {applied required}, applied.Covers required → journal required <+: journal applied) :
    ∃ after, before.Step after ∧ after.route = some promotion.ready.request.candidate.epoch ∧
      after.authority.protectedLog = journal promotion.ready.fence.watermark ∧
      after.authority.writer.observation = journal promotion.activated.applied := by
  let candidate : Hydra.Semantics.FencedCell.Cell (List Entry) :=
    ⟨promotion.ready.request.candidate.epoch, journal promotion.activated.applied⟩
  have eligible : before.authority.CanPromote candidate :=
    promotion.denotesCanPromote before.authority journal sameEpoch (finalCut ▸ List.prefix_rfl) prefixSound
  exact ⟨before.publish candidate eligible, .publish before closed candidate eligible, rfl, finalCut, rfl⟩

/-- Assigning the same lineage name to two divergent histories makes their
offset comparison unsound. The later position of a fork cannot protect
the prefix acknowledged on the other branch. -/
public theorem lineage_name_without_prefix :
    let cut : Position := ⟨"cluster", 2⟩
    let applied : Position := ⟨"cluster", 3⟩
    applied.Covers cut ∧ ¬ ([0, 1] : List Nat) <+: [0, 2, 3] := by decide

end Hydra.Completion.Promotion
