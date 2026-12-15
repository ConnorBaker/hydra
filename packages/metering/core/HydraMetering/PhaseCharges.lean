module

public import HydraMetering.PhaseRecording
public import HydraMetering.ProfileCharge
public import HydraMetering.UsageHistory
public import HydraMetering.ProviderUsage
public import Mathlib.Order.Interval.Finset.Nat
import all HydraMetering.ProviderUsage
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

open UsageWindow

variable {first last : Allocation Owner} {offers rows : List (Allocation Owner)}

/-- The offered allocations and returned cursors after a validated first
allocation. A replay retains the prior cursor, including its original shares.
Feed every returned cursor to the next call on this same stream. -/
public inductive Applied (src : Source) (ref : Reference) (owners : Finset Owner)
    (first : Allocation Owner) : List (Allocation Owner) → List (Allocation Owner) →
      Allocation Owner → Prop where
  /-- The initial retained segment passes the same checks as its successors. -/
  | start (ok : Matches src ref owners first) : Applied src ref owners first [] [] first
  /-- Keep the actual returned cursor and batch for each successful call. -/
  | step {offers rows prior offered current}
      (before : Applied src ref owners first offers rows prior)
      (accepted : resume src ref owners prior offered = some (current, current.batch)) :
      Applied src ref owners first (offers ++ [offered]) (rows ++ [current]) current

private theorem Matches.positive (ok : Matches src ref owners r) :
    r.recording.offsetUsec < r.finish := ok.2.2.2.2.1

private theorem Applied.index (h : Applied src ref owners first offers rows last) :
    last ∈ first :: rows ∧
    (∀ r ∈ first :: rows, Matches src ref owners r ∧ r.finish ≤ last.finish) ∧
    ∃ book : Nat → Allocation Owner, ∀ r ∈ first :: rows, book r.recording.offsetUsec = r := by
  induction h with
  | start ok => exact ⟨by simp, by simpa, fun _ => first, by simp⟩
  | @step _ rs prior offered current _ accepted ih =>
    obtain ⟨mem, bounded, book, exactAt⟩ := ih
    rw [← List.cons_append]
    refine ⟨by simp, ?_, ?_⟩
    · intro r hr
      obtain ⟨_, matched, _, same | ⟨adjacent, rfl⟩⟩ := resume_iff.mp accepted
      · rw [same.2.2] at hr ⊢
        exact bounded r ((List.mem_append.mp hr).elim id fun m => List.mem_singleton.mp m ▸ mem)
      rcases List.mem_append.mp hr with old | new
      · exact ⟨(bounded r old).1, (bounded r old).2.trans (adjacent.le.trans matched.positive.le)⟩
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨matched, le_rfl⟩
    · obtain ⟨_, _, _, same | ⟨adjacent, rfl⟩⟩ := resume_iff.mp accepted
      · rw [same.2.2]
        refine ⟨book, fun r hr => exactAt r ?_⟩
        exact (List.mem_append.mp hr).elim id fun m => List.mem_singleton.mp m ▸ mem
      refine ⟨Function.update book current.recording.offsetUsec current, fun r hr => ?_⟩
      rcases List.mem_append.mp hr with old | new
      · have lt := (bounded r old).1.positive.trans_le ((bounded r old).2.trans adjacent.le)
        rw [Function.update_of_ne lt.ne]
        exact exactAt r old
      · obtain rfl := List.mem_singleton.mp new
        exact Function.update_self ..

private theorem Applied.partition (h : Applied src ref owners first offers rows last)
    (book : Nat → Allocation Owner)
    (bound : ∀ r ∈ first :: rows, book r.recording.offsetUsec = r) :
    Partitions (((first :: rows).map (·.recording.offsetUsec)).toFinset)
      (fun k => Finset.Ico k (book k).finish)
      (Finset.Ico first.recording.offsetUsec last.finish) := by
  induction h with
  | start _ =>
    simp [Partitions, bound first (by simp)]
  | @step _ rs prior offered current before accepted ih =>
    rw [← List.cons_append] at bound ⊢
    specialize ih (fun r m => bound r (List.mem_append_left _ m))
    rw [List.map_append, List.toFinset_append]
    rw [List.map_singleton, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
    obtain ⟨_, matched, _, same | ⟨adjacent, rfl⟩⟩ := resume_iff.mp accepted
    · rw [same.2.2, Finset.union_singleton, Finset.insert_eq_of_mem]
      · exact ih
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨prior, before.index.1, rfl⟩)
    have span := before.index.2.1 first List.mem_cons_self
    have le := span.1.positive.le.trans span.2
    have single : Partitions {current.recording.offsetUsec}
        (fun k => Finset.Ico k (book k).finish)
        (Finset.Ico prior.finish current.finish) := by
      simp [Partitions, adjacent, bound current (by simp)]
    rw [← Finset.Ico_union_Ico_eq_Ico le (adjacent.le.trans matched.positive.le)]
    apply (ih.union_iff single).mpr
    rw [Finset.disjoint_iff_inter_eq_empty.mp (Finset.Ico_disjoint_Ico_consecutive ..)]
    exact Finset.empty_subset _

private theorem batches (start : Batch Nat Nat) :
    (rows.map batch).foldl Batch.merge start =
      ⟨start.cutoff, start.keys ∪ (rows.map (·.recording.offsetUsec)).toFinset⟩ := by
  induction rows generalizing start with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    simp [batch, Batch.merge]

/-- Every accepted cursor has an unambiguous entry at its starting offset.
The distinct offsets partition the elapsed interval covered by this stream.
Ingesting every delivery from the first retained allocation charges exactly
the measured CPU once per offset, with each owner's declared shares. -/
public theorem Applied.reconstruct (h : Applied src ref owners first offers rows last) :
    let keys := ((first :: rows).map (·.recording.offsetUsec)).toFinset
    ∃ book : Nat → Allocation Owner,
      let bill := fun o k => (book k).share o
      let cache := (rows.map batch).foldl (ingest id bill) first.initial
      (∀ r ∈ first :: rows, book r.recording.offsetUsec = r) ∧
      Partitions keys (fun k => Finset.Ico k (book k).finish)
        (Finset.Ico first.recording.offsetUsec last.finish) ∧
      cache.active.keys = keys ∧
      (∀ o ∈ owners, cache.totals o = ∑ k ∈ keys, bill o k) ∧
      ∃ measured : Nat → Nat,
        (∀ k ∈ keys, (book k).recording.profile.cpuFor src.scope src.clock src.execution
          src.kind src.worker src.workKey = some (measured k)) ∧
        (∑ o ∈ owners, cache.totals o) = ∑ k ∈ keys, measured k := by
  intro keys
  obtain ⟨_, valid, book, bound⟩ := h.index
  refine ⟨book, ?_⟩
  intro bill cache
  have init : first.initial = rebuild id bill first.batch := by
    simp [initial, rebuild, batch, charges, bill, bound first List.mem_cons_self]
  have state : cache = rebuild id bill ⟨0, keys⟩ := by
    unfold cache
    rw [init, ingest_exact, batches]
    simp [keys, batch]
  have totals (o) : cache.totals o = ∑ k ∈ keys, bill o k := by
    simp [state, rebuild]
  refine ⟨bound, h.partition book bound, by simp [state, rebuild], fun o _ => totals o,
    fun k => ∑ o ∈ owners, bill o k, ?_, ?_⟩
  · intro k hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    simp only [bill, bound r hr]
    exact (valid r hr).1.2.2.2.2.2
  · simp only [totals]
    exact Finset.sum_comm

/-- A later recording cannot skip a gap, even for a measured zero. -/
public theorem resume_gap {prior next : Allocation Owner}
    (gap : prior.finish < next.recording.offsetUsec) :
    resume src ref owners prior next = none := by
  cases applied : resume src ref owners prior next with
  | none => rfl
  | some p =>
    obtain ⟨r, d⟩ := p
    obtain ⟨valid, _, _, same | ⟨continuous, _⟩⟩ := resume_iff.mp applied
    · rw [same.1] at gap
      exact absurd gap (not_lt.mpr valid.positive.le)
    exact absurd gap continuous.not_lt

/-- A changed split at the same recording can still follow a stale cursor.
Advancing the cursor prevents both answers from entering one history. -/
public theorem stale_split {prior left right : Allocation Owner}
    (priorOk : Matches src ref owners prior)
    (leftOk : Matches src ref owners left) (rightOk : Matches src ref owners right)
    (adjacent : prior.finish = left.recording.offsetUsec)
    (same : right.recording = left.recording)
    (changed : ∃ o ∈ owners, right.share o ≠ left.share o) :
    resume src ref owners prior left = some (left, left.batch) ∧
    resume src ref owners prior right = some (right, right.batch) ∧
    resume src ref owners left right = none := by
  refine ⟨resume_iff.mpr ⟨priorOk, leftOk, rfl, .inr ⟨adjacent, rfl⟩⟩,
    resume_iff.mpr ⟨priorOk, rightOk, rfl, .inr ⟨by rw [same, adjacent], rfl⟩⟩, ?_⟩
  cases applied : resume src ref owners left right with
  | none => rfl
  | some p =>
    obtain ⟨r, d⟩ := p
    obtain ⟨_, _, _, replay | ⟨continuous, _⟩⟩ := resume_iff.mp applied
    · obtain ⟨o, member, different⟩ := changed
      exact (different (replay.2.1 o member)).elim
    rw [same] at continuous
    exact (leftOk.positive.ne continuous.symm).elim

/-- A legacy profile without scope or a missing CPU measurement cannot
supply an allocation, even when the requested shares all vanish. -/
public theorem resume_unmeasured {prior next : Allocation Owner}
    (missing : next.recording.profile.scope = none ∨
      next.recording.profile.cpuFor src.scope src.clock src.execution src.kind
        src.worker src.workKey = none) :
    resume src ref owners prior next = none := by
  cases applied : resume src ref owners prior next with
  | none => rfl
  | some p =>
    obtain ⟨r, d⟩ := p
    have valid := (resume_iff.mp applied).2.1
    rcases missing with absent | unknown
    · rw [valid.identity.1] at absent
      contradiction
    · rw [valid.2.2.2.2.2] at unknown
      contradiction

end Allocation
end Hydra.Usage.PhaseRecording
