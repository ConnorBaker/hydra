module

public import HydraMetering.PhaseRecording
public import HydraMeteringLaws.ProfileCharge
public import HydraMeteringLaws.UsageHistory
public import HydraMeteringLaws.ProviderUsage
public import Cslib.Foundations.Data.FinFun.Basic
public import Cslib.Foundations.Data.FinFun.Update
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Order.Interval.Finset.Nat
import all HydraMeteringLaws.ProviderUsage
import all HydraMeteringLaws.ProfileCharge
import all HydraMeteringLaws.UsageHistory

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

open Cslib (FinFun)
open scoped Cslib.FinFun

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

/-- Finite-support view of an allocation's owner shares over `owners`. -/
@[expose] public def finShare [DecidableEq Owner] (owners : Finset Owner)
    (r : Allocation Owner) : Owner →₀ Nat :=
  r.share ↾₀ owners

/-- Finite-support view of `charges prior next owner`, supported on the two segment offsets. -/
@[expose] public def finCharges (prior next : Allocation Owner) (owner : Owner) : Nat →₀ Nat :=
  (charges prior next owner) ↾₀ {prior.recording.offsetUsec, next.recording.offsetUsec}

/-- Two allocations agree on all listed owners iff their finite-support share views are equal. -/
public theorem finShare_eq_iff [DecidableEq Owner] {owners : Finset Owner}
    {a b : Allocation Owner} :
    a.finShare owners = b.finShare owners ↔ ∀ o ∈ owners, a.share o = b.share o := by
  constructor
  · intro h o ho
    have hcongr := FinFun.congrFinFun h o
    simpa [finShare, FinFun.coe_eq_fn, FinFun.fromFun_fn, ho] using hcongr
  · intro h
    apply FinFun.ext
    intro o
    by_cases ho : o ∈ owners
    · simp [finShare, FinFun.coe_eq_fn, FinFun.fromFun_fn, ho, h o ho]
    · simp [finShare, FinFun.coe_eq_fn, FinFun.fromFun_fn, ho]

/-- `resume_iff` phrased using the finite-support `finShare` equality. -/
public theorem resume_iff_finShare [DecidableEq Owner] :
    resume src ref owners prior next = some (r, delivery) ↔
      Matches src ref owners prior ∧ Matches src ref owners next ∧ delivery = r.batch ∧
      ((next.recording = prior.recording ∧ next.finShare owners = prior.finShare owners ∧
        r = prior) ∨ (prior.finish = next.recording.offsetUsec ∧ r = next)) := by
  rw [resume_iff, finShare_eq_iff]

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

private theorem same_incarnation {a z : Reading} {tail : List Reading} {points : List Point}
    (chain : PhaseAccounting.Chain a tail points z) : a.incarnation = z.incarnation := by
  induction chain with
  | nil => rfl
  | cons step rest ih =>
    exact (List.isChain_cons_cons.mp (PhaseAccounting.Chain.cons step rest).comparable).1.1.trans ih

private theorem Applied.telescope (h : Applied src ref owners first offers rows last)
    (counter : Nat → Option Nat) (used : Nat → Nat)
    (segment : ∀ r ∈ first :: rows, ∃ n, counter r.recording.offsetUsec = some n ∧
      counter r.finish = some (n + used r.recording.offsetUsec)) :
    ∃ n, counter first.recording.offsetUsec = some n ∧
      counter last.finish = some (n + ∑ k ∈ ((first :: rows).map (·.recording.offsetUsec)).toFinset,
        used k) := by
  induction h with
  | start _ => simpa using segment first List.mem_cons_self
  | @step _ rs prior offered current before accepted ih =>
    rw [← List.cons_append] at segment ⊢
    obtain ⟨n, initial, total⟩ := ih (fun r hr => segment r (List.mem_append_left _ hr))
    refine ⟨n, initial, ?_⟩
    rw [List.map_append, List.toFinset_append, List.map_singleton, List.toFinset_cons,
      List.toFinset_nil, Finset.insert_empty, Finset.union_singleton]
    obtain ⟨_, _, _, same | ⟨adjacent, rfl⟩⟩ := resume_iff.mp accepted
    · rw [same.2.2, Finset.insert_eq_of_mem]
      · exact total
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨prior, before.index.1, rfl⟩)
    have fresh : current.recording.offsetUsec ∉
        ((first :: rs).map (·.recording.offsetUsec)).toFinset := by
      intro member
      obtain ⟨r, hr, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
      obtain ⟨ok, le⟩ := before.index.2.1 r hr
      exact (ok.positive.trans_le (le.trans adjacent.le)).ne eq
    obtain ⟨boundary, start, finish⟩ := segment current (by simp)
    rw [adjacent, start] at total
    rw [finish, Option.some.inj total, Finset.sum_insert fresh, add_comm (used _), add_assoc]

/-- Across any finite accepted history, reconcile the actual roster cache
with an independently supplied counter on the source's elapsed clock.
The provider attests the sampled chains, event time and endpoint values
within one uninterrupted epoch, even if the collector was replaced. -/
public theorem Applied.endpoint_bill (h : Applied src ref owners first offers rows last)
    (event : Nat) (meter : String → Nat → Option Nat)
    (sampled : ∀ r ∈ first :: rows, ∃ a tail z,
      PhaseAccounting.Chain a tail r.recording.profile.points.toList z ∧
      a.incarnation = r.recording.profile.citation.build ∧ a.clockUsec = event + r.recording.offsetUsec ∧
      meter a.incarnation a.clockUsec = a.cpuUsec ∧ meter z.incarnation z.clockUsec = z.cpuUsec) :
    ∃ book : Nat → Allocation Owner,
      let bill := fun o k => (book k).share o
      let cache := (rows.map batch).foldl (ingest id bill) first.initial
      (∀ r ∈ first :: rows, book r.recording.offsetUsec = r) ∧
      ∃ start, meter src.incarnation (event + first.recording.offsetUsec) = some start ∧
        meter src.incarnation (event + last.finish) = some (start + ∑ o ∈ owners, cache.totals o) := by
  obtain ⟨book, bound, _, _, _, used, measured, total⟩ := h.reconstruct
  refine ⟨book, bound, ?_⟩
  rw [total]
  apply h.telescope (fun k => meter src.incarnation (event + k)) used
  intro r hr
  obtain ⟨a, tail, z, chain, cited, begins, left, right⟩ := sampled r hr
  have source := cited.trans (h.index.2.1 r hr).1.2.2.2.1
  rw [source] at left
  rw [← same_incarnation chain, source] at right
  have charge := measured _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩))
  rw [bound r hr] at charge
  obtain ⟨_, _, _, _, _, _, _, _, _, n, initial, final⟩ :=
    (RetainedProfile.cpuFor_eq_some_iff _ _ _ _ _ _ _ chain _).mp charge
  refine ⟨n, ?_, ?_⟩
  · rw [← begins, left, initial]
  · rw [finish, ← Nat.add_assoc, ← begins, chain.elapsed, right, final]

/-- Check a fixed cumulative allocation rule against independent CPU readings
at the two offsets of this segment. The rule counts microseconds owed since
the meter epoch. Check additions to reject decreases, even at zero cost. -/
public def checksShares (owners : Finset Owner) (due : Owner → Nat → Nat)
    (counter : Nat → Option Nat) (r : Allocation Owner) : Bool :=
  match counter r.recording.offsetUsec, counter r.finish with
  | some a, some b => decide (b = a + ∑ o ∈ owners, r.share o) &&
      decide (∀ o ∈ owners, due o b = due o a + r.share o)
  | _, _ => false

/-- After checking every retained allocation, the unexpired cache agrees
with the counter increase and each listed owner's cumulative rule. Both
depend only on the two outer readings, even with intermediate replays.
The provider must authenticate the counter, epoch and policy. -/
public theorem Applied.owner_bill (h : Applied src ref owners first offers rows last)
    (due : Owner → Nat → Nat) (counter : Nat → Option Nat)
    (checked : ∀ r ∈ first :: rows, checksShares owners due counter r) :
    ∃ book : Nat → Allocation Owner,
      let bill := fun o k => (book k).share o
      let cache := (rows.map batch).foldl (ingest id bill) first.initial
      (∀ r ∈ first :: rows, book r.recording.offsetUsec = r) ∧
      ∃ a b, counter first.recording.offsetUsec = some a ∧ counter last.finish = some b ∧
        b = a + (∑ o ∈ owners, cache.totals o) ∧
        ∀ o ∈ owners, due o b = due o a + cache.totals o := by
  obtain ⟨book, bound, _, _, totals, _⟩ := h.reconstruct
  refine ⟨book, bound, ?_⟩
  have segment (r) (hr : r ∈ first :: rows) :
      ∃ a b, counter r.recording.offsetUsec = some a ∧ counter r.finish = some b ∧
        b = a + (∑ o ∈ owners, r.share o) ∧
        ∀ o ∈ owners, due o b = due o a + r.share o := by
    have ok := checked r hr
    unfold checksShares at ok
    split at ok
    · rename_i a b left right
      exact ⟨a, b, left, right, by simpa using ok⟩
    · contradiction
  obtain ⟨a, left, right⟩ := h.telescope counter (fun k => ∑ o ∈ owners, (book k).share o)
    (by
      intro r hr
      obtain ⟨n, b, firstRead, lastRead, amount, _⟩ := segment r hr
      exact ⟨n, firstRead, by rw [bound r hr, lastRead, amount]⟩)
  refine ⟨a, _, left, right, ?_, ?_⟩
  · rw [Finset.sum_congr rfl totals, Finset.sum_comm]
  · intro o ho
    obtain ⟨n, start, stop⟩ := h.telescope (fun k => (counter k).map (due o))
      (fun k => (book k).share o) (by
        intro r hr
        obtain ⟨x, y, l, u, _, shares⟩ := segment r hr
        exact ⟨due o x, by simp [l], by simp [u, shares o ho, bound r hr]⟩)
    rw [left, Option.map_some] at start
    rw [right, Option.map_some] at stop
    rw [totals o ho, Option.some.inj start]
    exact Option.some.inj stop

/-- On a nine-unit successor, rounding the first owner's half up locally
gives five. Starting at counter 111 the same cumulative rule gives four.
Both splits pass the ordinary resume guard against the same predecessor. -/
public theorem reset_rounding {p q : Allocation Bool} (counter : Nat → Option Nat)
    (priorOk : Matches src ref {true, false} p) (nextOk : Matches src ref {true, false} q)
    (adjacent : p.finish = q.recording.offsetUsec)
    (nine : (∑ o ∈ ({true, false} : Finset Bool), q.share o) = 9)
    (left : counter q.recording.offsetUsec = some 111) (right : counter q.finish = some 120) :
    let due := fun (o : Bool) (n : Nat) => if o then (n + 1) / 2 else n / 2
    let reset := { q with share := fun o => if o then 5 else 4 }
    let fixed := { q with share := fun o => if o then 4 else 5 }
    resume src ref {true, false} p reset = some (reset, reset.batch) ∧
    resume src ref {true, false} p fixed = some (fixed, fixed.batch) ∧
    checksShares {true, false} due counter reset = false ∧
    checksShares {true, false} due counter fixed = true := by
  intro due reset fixed
  have accept (r : Allocation Bool) (same : r.recording = q.recording)
      (sum : (∑ o ∈ ({true, false} : Finset Bool), r.share o) = 9) :
      resume src ref {true, false} p r = some (r, r.batch) := by
    refine resume_iff.mpr ⟨priorOk, ?_, rfl, .inr ⟨same.symm ▸ adjacent, rfl⟩⟩
    unfold Matches at nextOk ⊢
    simp only [finish, same, nine, sum] at nextOk ⊢
    exact nextOk
  refine ⟨accept reset rfl (by simp [reset]), accept fixed rfl (by simp [fixed]), ?_⟩
  unfold finish at right
  simp [checksShares, reset, fixed, due, finish, left, right]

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

/-- A CPU comparison for one occurrence over a common elapsed interval.
The caller identifies the same physical event across all meters and supplies
an independent roster of incarnations, including any departed members. -/
public structure CpuWindow where
  /-- Physical occurrence shared by the roster. -/
  execution : Execution
  /-- Worker hosting the measured execution. -/
  worker : String
  /-- Workload class supplied by the caller. -/
  workKey : String
  /-- Evaluation or realization, fixed across all members. -/
  kind : Kind
  /-- Event from which both elapsed offsets are measured. -/
  reference : Reference
  /-- Offset of the first reading in microseconds. -/
  startUsec : Nat
  /-- Offset of the final reading in microseconds. -/
  endUsec : Nat

namespace CpuWindow

/-- One member must cover the requested interval exactly. Short prefixes
remain useful for other windows. Stop reasons carry no coverage evidence. -/
public def charge (w : CpuWindow) (id : String) (scope : Scope)
    (recording : Option Recording) : Option Nat := do
  let r ← recording
  guard (r.validate.isOk ∧ r.profile.citation.build = id ∧ r.reference = w.reference ∧
    r.offsetUsec = w.startUsec ∧ w.startUsec < w.endUsec ∧
    r.offsetUsec + (r.profile.points.toList.map Point.runningUsec).sum = w.endUsec)
  r.profile.cpuFor scope .elapsed w.execution w.kind w.worker w.workKey

/-- For a sampler chain the window checks the actual retained span and every
counter transition. A later counter cannot bridge a missing middle one.
The provider binds the chain to the incarnation named by the citation. -/
public theorem charge_iff {w : CpuWindow} {id : String} {scope : Scope} {r : Recording}
    {first last : Reading} {tail : List Reading} {n : Nat}
    (chain : PhaseAccounting.Chain first tail r.profile.points.toList last) :
    w.charge id scope (some r) = some n ↔
      (r.validate.isOk ∧ r.profile.citation.build = id ∧ r.reference = w.reference ∧
        r.offsetUsec = w.startUsec ∧ w.startUsec < w.endUsec ∧
        r.offsetUsec + last.clockUsec = w.endUsec + first.clockUsec) ∧
      r.profile.validate = .ok () ∧ r.profile.scope = some scope ∧
      r.profile.clock = some .elapsed ∧ r.profile.execution = w.execution ∧
      r.profile.kind = w.kind ∧ r.profile.citation.worker = w.worker ∧
      r.profile.citation.key = w.workKey ∧ r.profile.points.toList ≠ [] ∧
      (first :: tail).IsChain PhaseAccounting.Advances ∧
      ∃ start, first.cpuUsec = some start ∧ last.cpuUsec = some (start + n) := by
  have span : r.offsetUsec + (r.profile.points.toList.map Point.runningUsec).sum = w.endUsec ↔
      r.offsetUsec + last.clockUsec = w.endUsec + first.clockUsec := by
    have := chain.elapsed
    omega
  rw [← RetainedProfile.cpuFor_eq_some_iff _ _ _ _ _ _ _ chain]
  simp [charge, guard, span]
  split
  · rename_i h
    rw [and_iff_right h]
    rfl
  · rename_i h
    simp [h]

/-- Sum each expected member once. Neither an empty roster nor a missing
member supplies a measured zero. Different sampling cadences are allowed. -/
public def total (w : CpuWindow) (members : Finset String) (scope : String → Scope)
    (recording : String → Option Recording) : Option Nat :=
  let read := fun id => w.charge id (scope id) (recording id)
  if members.Nonempty ∧ ∀ id ∈ members, (read id).isSome then
    some (∑ id ∈ members, (read id).getD 0)
  else none

variable {w : CpuWindow} {members : Finset String} {scope : String → Scope}
  {recording : String → Option Recording} {n : Nat}

/-- Successful reconciliation has a measured charge for every member.
The sum alone does not determine an allocation to owners. -/
public theorem total_iff :
    w.total members scope recording = some n ↔ members.Nonempty ∧
      ∃ used : String → Nat, (∀ id ∈ members,
        w.charge id (scope id) (recording id) = some (used id)) ∧
        (∑ id ∈ members, used id) = n := by
  unfold total
  dsimp only
  split
  · rename_i valid
    constructor
    · intro h
      refine ⟨valid.1, fun id => (w.charge id (scope id) (recording id)).getD 0,
        ?_, Option.some.inj h⟩
      intro id member
      obtain ⟨value, measured⟩ := Option.isSome_iff_exists.mp (valid.2 id member)
      simp [measured]
    · rintro ⟨_, used, measured, rfl⟩
      congr 1
      exact Finset.sum_congr rfl fun id member => by simp [measured id member]
  · rename_i invalid
    refine ⟨by simp, ?_⟩
    rintro ⟨nonempty, used, measured, _⟩
    exact (invalid ⟨nonempty, fun id member =>
      Option.isSome_iff_exists.mpr ⟨_, measured id member⟩⟩).elim

/-- Given a disjoint cover of the same physical increments and faithful
CPU values whenever present, the only possible total is their sum. Even
a missing member with no physical cost leaves the comparison unavailable. -/
public theorem reconcile {Atom : Type*} [DecidableEq Atom]
    {population : String → Finset Atom} {physical : Finset Atom}
    (partition : UsageWindow.Partitions members population physical)
    (cost : Atom → Nat)
    (faithful : ∀ id ∈ members, ∀ value,
      w.charge id (scope id) (recording id) = some value →
        value = ∑ a ∈ population id, cost a) :
    w.total members scope recording = some n ↔ members.Nonempty ∧
      (∀ id ∈ members, (w.charge id (scope id) (recording id)).isSome) ∧
      (∑ a ∈ physical, cost a) = n := by
  rw [total_iff, ← (UsageWindow.partitions_iff _ _ _).mp partition cost]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨used, measured, rfl⟩
    exact ⟨fun id h => Option.isSome_iff_exists.mpr ⟨_, measured id h⟩,
      Finset.sum_congr rfl fun id h => (faithful id h _ (measured id h)).symm⟩
  · rintro ⟨available, rfl⟩
    refine ⟨fun id => ∑ a ∈ population id, cost a, ?_, rfl⟩
    intro id h
    obtain ⟨value, measured⟩ := Option.isSome_iff_exists.mp (available id h)
    exact measured.trans (congrArg some (faithful id h value measured))

/-- An observed zero cannot be dropped when all other charges survive.
The two calls differ only in the availability of this one recording. -/
public theorem omit_zero {id : String} (present : id ∈ members)
    (zero : w.charge id (scope id) (recording id) = some 0)
    (complete : ∀ i ∈ members, i ≠ id →
      (w.charge i (scope i) (recording i)).isSome) :
    (w.total members scope recording).isSome ∧
    w.total members scope (fun i => if i = id then none else recording i) = none := by
  have measured : ∀ i ∈ members, (w.charge i (scope i) (recording i)).isSome := by
    intro i hi
    by_cases same : i = id
    · simp [same, zero]
    exact complete i hi same
  refine ⟨?_, ?_⟩
  · simp [total]
    exact ⟨⟨id, present⟩, measured⟩
  unfold total
  dsimp only
  split
  · rename_i valid
    simpa [charge] using valid.2 id present
  · rfl

/-- `WithTop Nat` view of a single member's CPU charge (`⊤` when absent). -/
@[expose] public def chargeTop (w : CpuWindow) (id : String) (scope : Scope)
    (recording : Option Recording) : WithTop Nat :=
  match w.charge id scope recording with
  | some n => (n : WithTop Nat)
  | none => ⊤

/-- Total CPU microseconds across a nonempty roster in `WithTop Nat`.
An empty roster or any missing member yields `⊤`. -/
@[expose] public def totalTop (w : CpuWindow) (members : Finset String) (scope : String → Scope)
    (recording : String → Option Recording) : WithTop Nat :=
  if members.Nonempty then ∑ id ∈ members, w.chargeTop id (scope id) (recording id) else ⊤

private theorem chargeTop_eq_coe_iff {id : String} {s : Scope} {rec : Option Recording} {m : Nat} :
    w.chargeTop id s rec = (m : WithTop Nat) ↔ w.charge id s rec = some m := by
  unfold chargeTop
  cases h : w.charge id s rec <;> simp

private theorem chargeTop_eq_top_iff {id : String} {s : Scope} {rec : Option Recording} :
    w.chargeTop id s rec = ⊤ ↔ w.charge id s rec = none := by
  unfold chargeTop
  cases h : w.charge id s rec <;> simp

/-- `total` returns `some n` iff `totalTop` equals `(n : WithTop Nat)`. -/
public theorem total_eq_some_iff_totalTop :
    w.total members scope recording = some n ↔
      w.totalTop members scope recording = (n : WithTop Nat) := by
  rw [total_iff]
  unfold totalTop
  split
  · rename_i nonempty
    simp only [nonempty, true_and]
    constructor
    · rintro ⟨used, measured, rfl⟩
      have hcoe : (∑ id ∈ members, w.chargeTop id (scope id) (recording id)) =
          ∑ id ∈ members, (used id : WithTop Nat) :=
        Finset.sum_congr rfl fun id hi => (chargeTop_eq_coe_iff (w := w)).mpr (measured id hi)
      exact hcoe.trans (WithTop.coe_sum members used).symm
    · intro hsum
      have hne : ∑ id ∈ members, w.chargeTop id (scope id) (recording id) ≠ ⊤ := by
        rw [hsum]; exact WithTop.coe_ne_top
      have hmem : ∀ id ∈ members, w.chargeTop id (scope id) (recording id) ≠ ⊤ :=
        WithTop.sum_ne_top.mp hne
      have hex : ∀ id ∈ members, ∃ u, w.charge id (scope id) (recording id) = some u := by
        intro id hi
        have hnot := mt (chargeTop_eq_top_iff (w := w)).mpr (hmem id hi)
        exact Option.ne_none_iff_exists'.mp hnot
      refine ⟨fun id => (w.charge id (scope id) (recording id)).getD 0, ?_, ?_⟩
      · intro id hi
        obtain ⟨u, hu⟩ := hex id hi
        simp [hu]
      · have hcoe : ∑ id ∈ members, w.chargeTop id (scope id) (recording id) =
            ((∑ id ∈ members, (w.charge id (scope id) (recording id)).getD 0 : Nat) : WithTop Nat) := by
          refine (Finset.sum_congr rfl fun id hi => ?_).trans (WithTop.coe_sum members _).symm
          obtain ⟨u, hu⟩ := hex id hi
          simp [chargeTop, hu]
        rw [hcoe] at hsum
        exact WithTop.coe_inj.mp hsum
  · rename_i empty
    simp [empty]

/-- `totalTop` equals `⊤` iff the roster is empty or some member is unmeasured. -/
public theorem totalTop_eq_top_iff :
    w.totalTop members scope recording = ⊤ ↔
      members = ∅ ∨ ∃ id ∈ members, w.charge id (scope id) (recording id) = none := by
  unfold totalTop
  split
  · rename_i nonempty
    rw [WithTop.sum_eq_top]
    simp [nonempty.ne_empty, chargeTop_eq_top_iff]
  · rename_i empty
    simp [Finset.not_nonempty_iff_eq_empty.mp empty]

/-- `WithTop Nat` version of `reconcile`. -/
public theorem reconcile_top {Atom : Type*} [DecidableEq Atom]
    {population : String → Finset Atom} {physical : Finset Atom}
    (partition : UsageWindow.Partitions members population physical)
    (cost : Atom → Nat)
    (faithful : ∀ id ∈ members, ∀ value,
      w.charge id (scope id) (recording id) = some value →
        value = ∑ a ∈ population id, cost a) :
    w.totalTop members scope recording = (n : WithTop Nat) ↔ members.Nonempty ∧
      (∀ id ∈ members, (w.charge id (scope id) (recording id)).isSome) ∧
      (∑ a ∈ physical, cost a) = n := by
  rw [← total_eq_some_iff_totalTop]
  exact reconcile partition cost faithful

/-- An observed zero cannot be dropped when all other charges survive (`WithTop Nat` view). -/
public theorem omit_zero_top {id : String} (present : id ∈ members)
    (zero : w.charge id (scope id) (recording id) = some 0)
    (complete : ∀ i ∈ members, i ≠ id →
      (w.charge i (scope i) (recording i)).isSome) :
    w.totalTop members scope recording ≠ ⊤ ∧
    w.totalTop members scope (fun i => if i = id then none else recording i) = ⊤ := by
  obtain ⟨someTotal, _⟩ := omit_zero present zero complete
  obtain ⟨totalVal, htot⟩ := Option.isSome_iff_exists.mp someTotal
  refine ⟨?_, ?_⟩
  · rw [total_eq_some_iff_totalTop.mp htot]
    exact WithTop.coe_ne_top
  · apply totalTop_eq_top_iff.mpr
    right
    exact ⟨id, present, by simp [charge]⟩

end CpuWindow
end Hydra.Usage.PhaseRecording
