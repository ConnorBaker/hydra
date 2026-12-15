module

public import HydraMetering.PhaseRecording
public import HydraMetering.ProfileCharge
public import HydraMetering.UsageHistory
import all HydraMetering.ProfileCharge
import all HydraMetering.UsageHistory

/-! Resume one elapsed CPU stream against the last accepted recording.
The caller fixes the source, the reference event and the owner roster. -/

namespace Hydra.Usage.PhaseRecording

open PhaseProfile PhaseSampler

deriving instance DecidableEq for Point
deriving instance DecidableEq for RetainedProfile
deriving instance DecidableEq for Recording

/-- A policy assigns whole CPU microseconds to each owner in the roster. -/
public structure Allocation (Owner : Type) where
  /-- The measured segment associated with this allocation. -/
  recording : Recording
  /-- Whole CPU microseconds assigned to each roster member by the caller. -/
  share : Owner → Nat

namespace Allocation

variable {Owner : Type}

/-- Exclusive end on the reference event's elapsed clock. -/
@[expose] public def finish (r : Allocation Owner) : Nat :=
  r.recording.offsetUsec + (r.recording.profile.points.toList.map Point.runningUsec).sum

/-- The accepted share total must equal measured CPU. Neither time spent
before the first reading nor an unavailable increment supplies CPU. -/
@[expose] public def Matches (src : Source) (ref : Reference) (owners : Finset Owner)
    (r : Allocation Owner) : Prop :=
  let p := r.recording.profile
  src.clock = .elapsed ∧ r.recording.reference = ref ∧ r.recording.validate.isOk ∧
    p.citation.build = src.incarnation ∧ r.recording.offsetUsec < r.finish ∧
    p.cpuFor src.scope src.clock src.execution src.kind src.worker src.workKey =
      some (∑ o ∈ owners, r.share o)

public instance (src : Source) (ref : Reference) (owners : Finset Owner)
    (r : Allocation Owner) : Decidable (Matches src ref owners r) := by
  delta Matches
  infer_instance

/-- One unexpired charge, keyed by its starting offset within this stream.
The caller must keep distinct streams in separate histories. -/
@[expose] public def batch (r : Allocation Owner) : UsageWindow.Batch Nat Nat :=
  ⟨0, {r.recording.offsetUsec}⟩

/-- Accept only an exact replay of the latest recording and shares on
this roster, or a contiguous successor. Recheck both against the source.
The returned pair gives the new cursor and the delivery for the window. -/
@[expose] public def resume (src : Source) (ref : Reference) (owners : Finset Owner)
    (prior next : Allocation Owner) : Option (Allocation Owner × UsageWindow.Batch Nat Nat) :=
  if Matches src ref owners prior ∧ Matches src ref owners next then
    if next.recording = prior.recording ∧ ∀ o ∈ owners, next.share o = prior.share o then
      some (prior, prior.batch)
    else if prior.finish = next.recording.offsetUsec then some (next, next.batch)
    else none
  else none

variable {src : Source} {ref : Reference} {owners : Finset Owner}
  {prior next r : Allocation Owner} {delivery : UsageWindow.Batch Nat Nat}

/-- Matching rules out changing the reported population or occurrence
while reusing the incarnation. It cannot detect reuse of every label. -/
public theorem Matches.identity (valid : Matches src ref owners r) :
    let p := r.recording.profile
    p.scope = some src.scope ∧ p.clock = some .elapsed ∧ p.execution = src.execution ∧
    p.kind = src.kind ∧ p.citation.worker = src.worker ∧ p.citation.key = src.workKey ∧
    p.citation.build = src.incarnation ∧ r.recording.reference = ref := by
  obtain ⟨elapsed, reference, _, incarnation, _, charge⟩ := valid
  unfold RetainedProfile.cpuFor at charge
  split at charge <;> try contradiction
  split at charge <;> try contradiction
  rename_i matched
  rw [elapsed] at matched
  exact ⟨matched.1, matched.2.1, matched.2.2.1, matched.2.2.2.1,
    matched.2.2.2.2.1, matched.2.2.2.2.2, incarnation, reference⟩

/-- A repeated offset requires identical data. A new offset starts at the
previous end. Thus conflicting overlaps, gaps and share revisions fail. -/
public theorem resume_iff :
    resume src ref owners prior next = some (r, delivery) ↔
      Matches src ref owners prior ∧ Matches src ref owners next ∧ delivery = r.batch ∧
      ((next.recording = prior.recording ∧ (∀ o ∈ owners, next.share o = prior.share o) ∧
        r = prior) ∨ (prior.finish = next.recording.offsetUsec ∧ r = next)) := by
  unfold resume
  split
  · rename_i valid
    obtain ⟨left, right⟩ := valid
    simp only [left, right, true_and]
    split
    · rename_i same
      have lt := left.2.2.2.2.1
      rw [same.1]
      grind
    · rename_i different
      split <;> grind
  · grind

/-- Bind charges at the two successive keys. Only these keys occur in
the two-segment window below. -/
@[expose] public def charges (prior next : Allocation Owner) (owner : Owner) (key : Nat) : Nat :=
  if key = prior.recording.offsetUsec then prior.share owner
  else if key = next.recording.offsetUsec then next.share owner
  else 0

/-- The cache reconstructed from the single retained allocation. -/
@[expose] public def initial (prior : Allocation Owner) : UsageWindow.Cache Nat Nat Owner Nat :=
  UsageWindow.rebuild id (charges prior prior) prior.batch

/-- Restart from the retained first segment. Append the checked successor
and redeliver its actual batch after a lost response. Each owner's cache
contains exactly the two shares, including when one of them is zero. -/
public theorem resume_totals
    (accepted : resume src ref owners prior next = some (r, delivery))
    (fresh : prior.recording.offsetUsec ≠ next.recording.offsetUsec) :
    let charge := charges prior next
    let base := prior.initial
    let post := UsageWindow.ingest id charge base delivery
    r = next ∧ resume src ref owners r next = some (r, delivery) ∧
      UsageWindow.ingest id charge post delivery = post ∧
      ∀ o ∈ owners, post.totals o = prior.share o + next.share o := by
  obtain ⟨_, right, batch, same | ⟨_, eq⟩⟩ := resume_iff.mp accepted
  · exact (fresh (congrArg Recording.offsetUsec same.1.symm)).elim
  subst r delivery
  have before : prior.initial = UsageWindow.rebuild id (charges prior next) prior.batch := by
    simp [initial, UsageWindow.rebuild, batch, charges]
  rw [before]
  refine ⟨rfl, resume_iff.mpr ⟨right, right, rfl, .inl ⟨rfl, by simp, rfl⟩⟩, ?_, ?_⟩
  · exact UsageWindow.ingest_replay id (charges prior next) prior.batch next.batch [] []
  · intro o _
    rw [UsageWindow.ingest_rebuild]
    simp [UsageWindow.rebuild, UsageWindow.Batch.merge, Allocation.batch, fresh, fresh.symm,
      charges, Finset.sum_insert]

end Allocation
end Hydra.Usage.PhaseRecording
