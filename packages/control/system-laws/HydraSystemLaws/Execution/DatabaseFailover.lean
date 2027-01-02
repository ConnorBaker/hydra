module

public import HydraCompletionLaws.Execution.Persistence
public import HydraCompletionLaws.PromotionRoute
import all HydraCompletionLaws.Execution.Persistence
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraCompletionApi.Completion
import all HydraCompletionPromotion.Coordinator
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraAuthority.AuthorityPromotion
import HydraSemantics.FencedCell

/-!
# Reconstructing a completion history across a database handoff

Logical snapshots include authoritative reads as well as mutations. They
need not coincide with physical WAL entries. A deployment supplies their
interpretation, the single-writer fence and evidence for the calls on
each side of the protected boundary, plus cooperative handoff auditing.
-/

namespace Hydra.Persistence.Failover

open Completion ConcurrentGrants Sql
open Completion.Promotion (VerifiedPromotion Position Route)
open Hydra.Semantics.FencedCell (Cell)

/-- At the exact closed cut a checked promotion permits publication of
the applied candidate. Its snapshot covers every protected observation,
and the closed epoch cannot authorize even a new read. This statement
does not grant admission to a privately staged database. -/
public theorem publish {closed : AuthorityHandoff.State Call}
    (p : VerifiedPromotion) (journal : Position → List Call)
    (fenced : closed.admission = .fenced)
    (same : closed.authority.writer.epoch = p.ready.request.expected.epoch)
    (cut : closed.authority.protectedLog = journal p.ready.fence.watermark)
    (coverage : ∀ {applied required}, applied.Covers required → journal required <+: journal applied) :
    ∃ next, closed.Step next ∧ next.route = some p.ready.request.candidate.epoch ∧
      next.CanAuthorize p.ready.request.candidate.epoch (journal p.activated.applied) ∧
      ¬ next.CanUse p.ready.request.expected.epoch :=
  let ⟨next, step, route, _, _, serving, excluded⟩ := p.denotesPublish closed journal fenced same cut coverage
  ⟨next, step, route, serving, excluded⟩

-- Fold the actual SQL result pairs, not functions that can re-run a step on
-- every lookup. Only the history component is consumed (no reply for []).
private def run (snapshot : List Call) : Reply × History :=
  snapshot.foldl (fun acc c => basic .postgres acc.2 c) (Reply.reserved, History.empty)

/-- Replay just the logical transactions in a served snapshot. -/
public def replay (snapshot : List Call) : History := (run snapshot).2

public theorem replay_eq (snapshot : List Call) :
    replay snapshot = snapshot.foldl (fun s c => (step s c).2) History.empty := by
  rw [replay, run, basic_step]; exact (List.foldl_hom Prod.snd (fun _ _ => rfl)).symm

local notation "Calls" => List (Invocation Call Reply)

/-- The replacement has applied a snapshot that extends the authorized
one. Every additional entry, including any copied but previously
unanswered commit, must come from the second cohort's invocations.
Calls are grouped by effect, so an old reply can arrive after a new one. -/
public theorem history {before closed after : AuthorityHandoff.State Call} {old fresh : Nat} {snapshot : List Call}
    {calls order more suffix : Calls} {prior final : History} {boundary : Nat}
    (first : Cuts calls order) (last : Cuts more suffix)
    (distinct : (calls.map Invocation.start).Disjoint (more.map Invocation.start))
    (started : ∀ i ∈ calls, i.start ≤ boundary) (later : ∀ j ∈ suffix, boundary ≤ last.point j.start)
    (original : Batches (basic .postgres) History.empty order prior) (allowed : before.CanAuthorize old (order.map Invocation.call))
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize old _ allowed) closed)
    (fenced : closed.admission = .fenced) (transfer : Relation.ReflTransGen AuthorityHandoff.State.Step closed after)
    (served : after.CanAuthorize fresh snapshot) (accounted : suffix.map Invocation.call = snapshot.drop order.length)
    (recovered : Batches (basic .postgres) (replay (snapshot.take order.length)) suffix final) :
    old < fresh ∧ ¬ after.CanUse old ∧ order.map Invocation.call <+: snapshot ∧
      prior = replay (snapshot.take order.length) ∧ final = replay snapshot ∧
      InvocationHistory.Explains step History.empty (calls ++ more) snapshot ∧ Retains (calls ++ more) := by
  have kept := AuthorityHandoff.State.authorized_reply_survives allowed (drain.trans transfer) served
  have excluded := AuthorityHandoff.State.cached_route_fenced fenced transfer
  have older := (AuthorityHandoff.State.projection.preserves_of_steps drain).1
  have advance : closed.authority.writer.epoch < fresh := Nat.lt_of_le_of_ne
    ((AuthorityHandoff.State.projection.preserves_of_steps transfer).1.trans_eq served.1.2.symm)
    fun eq => excluded (eq.symm ▸ served.1)
  have lt := Nat.lt_of_le_of_lt (allowed.1.2.trans_le older) advance
  refine ⟨lt, fun stale => lt.ne (stale.2.trans served.1.2.symm), kept, ?_⟩
  obtain ⟨rest, rfl⟩ := kept
  rw [← List.length_map (f := Invocation.call) (as := order), List.drop_left] at accounted
  rw [← List.length_map (f := Invocation.call) (as := order), List.take_left] at recovered ⊢
  obtain ⟨earlier, _, eq⟩ := basic_history .postgres first original
  rw [basic_step, replay_eq] at recovered
  obtain ⟨answers, result⟩ := batches_agree recovered
  have combined := earlier.append (later := more) (suffix := rest)
    ⟨suffix, last.schedule, answers, accounted⟩ distinct fun i hi j hj r hr =>
      let mem := last.schedule.occurrences.2.2 j hj (by simp only [show j.reply = some r from hr, Option.isSome_some])
      (started i hi).trans ((later j mem).trans (last.observed j mem r hr))
  exact ⟨by simpa only [replay_eq, List.foldl_map, List.foldl_append] using eq,
    by rw [← accounted]; simpa only [replay_eq, List.foldl_map, List.foldl_append] using result,
    combined, retains_of_explains combined⟩

private theorem retain {s : History Outcome} {k : Key} {d : Outcome}
    (seen : (k, d) ∈ s.decisions) (rest : List Call) :
    (k, d) ∈ (rest.foldl (fun rows c => (step rows c).2) s).decisions :=
  rest.foldlRecOn (fun rows c => (step rows c).2) (b := s)
    (motive := fun rows : History Outcome => (k, d) ∈ rows.decisions) seen
    fun rows earlier c _ => preserves rows c earlier

private theorem exposed {s : History} {i : Invocation Call Reply} {time : Nat}
    {answer : Reply} {k : Key} {d : Outcome} {order : Calls}
    (agrees : Agrees step s order) (member : i ∈ order)
    (response : i.reply = some (time, answer)) (seen : Exposes i.call answer k d) :
    (k, d) ∈ ((order.map Invocation.call).foldl (fun rows c => (step rows c).2) s).decisions := by
  induction order generalizing s with
  | nil => contradiction
  | cons j _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact retain (established _ seen (agrees.1 (time, answer) response)) _
    · exact ih agrees.2 later

private theorem terminal_retry {rows : History} {k : Key} {d : Outcome}
    (fixed : rows.read k = .terminal d) (proposed : Outcome) :
    basic .postgres rows (.resolve k proposed) =
      (Reply.resolved (if proposed = d then .alreadyCommitted else .conflict), rows) := by
  rw [basic_step]; simp [step, History.resolve, fixed, Prod.map]

/-- In particular, the exposure may be a terminal read with no
acknowledgement from the resolver. Any retry at this recovered snapshot
only compares against that outcome, leaving every generation unchanged. -/
public theorem retry_after_exposure {calls : Calls} {snapshot : List Call} {rows : History}
    (explained : InvocationHistory.Explains step History.empty calls snapshot)
    (recovered : rows = replay snapshot)
    {i : Invocation Call Reply} (called : i ∈ calls) {time : Nat} {answer : Reply}
    (received : i.reply = some (time, answer)) {k : Key} {d : Outcome}
    (seen : Exposes i.call answer k d) :
    rows.read k = .terminal d ∧ ∀ proposed,
      basic .postgres rows (.resolve k proposed) =
        (Reply.resolved (if proposed = d then .alreadyCommitted else .conflict), rows) := by
  obtain ⟨order, schedule, agrees, rfl⟩ := explained
  have fixed : rows.read k = .terminal d := by
    rw [recovered, replay_eq]
    exact exposed agrees (schedule.occurrences.2.2 i called (by simp [received])) received seen
  exact ⟨fixed, terminal_retry fixed⟩

/-- Pin an endpoint incarnation independently of the logical route. -/
public structure Writer where
  /-- One completion authority. -/
  scope : String
  /-- Endpoint and admission epoch. -/
  route : Route
  /-- Independent identity of the physical writer. -/
  incarnation : String
  deriving DecidableEq

/-- Capture at the admitted transaction, including the result when its
delivery was lost. The provider must preserve rows outside this call. -/
public structure Transaction where
  /-- Writer observed at the serialization point. -/
  writer : Writer
  /-- Actual command and its optional delivered reply. -/
  invocation : Invocation Call Reply
  /-- Touched generation before the call. -/
  prior : Observation
  /-- Decoded result at the writer. -/
  result : Reply
  /-- Touched generation after the call. -/
  committed : Observation

private def key : Call → Key
  | .reserve k | .resolve k _ | .read k => k

deriving instance DecidableEq for Call, Reply, Invocation, Transaction

-- Pass the validated state forward without replaying the prefix. A failed
-- transaction stops the scan before any test at the next cut.
private def auditTo (pin : Writer) (finish : History → Bool) (rows : History) : List Transaction → Bool
  | [] => finish rows
  | tx :: rest =>
    let i := tx.invocation
    let (reply, next) := basic .postgres rows i.call
    decide (tx.writer = pin ∧ tx.prior = rows (key i.call) ∧ tx.committed = next (key i.call)) &&
      decide (reply = tx.result) &&
      (i.reply.all fun r => decide (tx.result = r.2)) && auditTo pin finish next rest

/-- Compare both observations and every returned answer with a replay
starting at the previous protected image. -/
public def audit (pin : Writer) (rows : History) (xs : List Transaction) : Bool :=
  auditTo pin (fun _ => true) rows xs

/-- Logical order including reads. -/
public def Transaction.calls (xs : List Transaction) := (xs.map Transaction.invocation).map Invocation.call

private theorem auditTo_eq (pin : Writer) (finish : History → Bool) (rows : History) (xs : List Transaction) :
    auditTo pin finish rows xs =
      (audit pin rows xs && finish ((Transaction.calls xs).foldl (fun h c => (step h c).2) rows)) := by
  induction xs generalizing rows with
  | nil => rfl
  | cons tx xs ih =>
    simp only [auditTo, basic_step, ih, Transaction.calls, List.map_cons, List.foldl_cons]
    simp only [audit, auditTo, basic_step, Bool.and_assoc]

-- A single traversal explains the caller-visible batches and the definitive
-- results, including those whose replies did not escape.
private theorem audited {pin : Writer} {xs : List Transaction} {rows : History}
    (ok : audit pin rows xs) :
    let final := (Transaction.calls xs).foldl (fun h c => (step h c).2) rows
    (∀ tx ∈ xs, tx.writer = pin) ∧ Batches (basic .postgres) rows (xs.map Transaction.invocation) final ∧
    ∀ tx ∈ xs, ∀ {k d}, Exposes tx.invocation.call tx.result k d → (k, d) ∈ final.decisions := by
  rw [basic_step]
  induction xs generalizing rows with
  | nil => exact ⟨by simp, .empty _, by simp⟩
  | cons tx xs ih =>
    simp only [audit, auditTo, basic_step, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at ok
    obtain ⟨⟨⟨⟨same, _, _⟩, result⟩, returned⟩, rest⟩ := ok
    obtain ⟨pins, batches, exposes⟩ := ih rest
    refine ⟨List.forall_mem_cons.mpr ⟨same, pins⟩,
      .next (Prod.eta _).symm (fun r hr => result.trans (returned r hr)) batches, ?_⟩
    intro x member k d seen
    rcases List.mem_cons.mp member with rfl | later
    · exact retain (established rows seen result) (Transaction.calls xs)
    · exact exposes _ later seen

/-- All present generations at a single snapshot. An omitted row is unknown. -/
public structure Image where
  /-- Physical source of this snapshot. -/
  writer : Writer
  /-- Applied journal position on its verified lineage. -/
  position : Position
  /-- Present generation rows in any order. -/
  rows : List (Key × Observation)

/-- Decode a present generation or return unknown. -/
public def Image.decode (image : Image) : History :=
  fun k => ((image.rows.find? fun r => decide (k = r.1)).map Prod.snd).getD .unknown

-- Prefer the already audited state. Replay once only when checking an
-- image independently, and only after the representation checks succeed.
private def Image.matchesAt (image : Image) (pin : Writer) (position : Position)
    (calls : List Call) (audited : Option History) : Bool :=
  decide (image.writer = pin ∧ image.position = position ∧ (image.rows.map Prod.fst).Nodup ∧
    ∀ row ∈ image.rows, row.2 ≠ .unknown) &&
  let compare := fun (saved : History) =>
    calls.all (fun c => decide (image.decode (key c) = saved (key c))) &&
      image.rows.all fun row => decide (row.2 = saved row.1)
  match audited with | some saved => compare saved | none => compare (run calls).2

/-- The support of a snapshot is contained in the called and stored keys.
Read each stored observation directly rather than looking its key up again.
Duplicate and explicitly unknown rows are not valid representations. -/
public def Image.check (image : Image) (pin : Writer) (position : Position)
    (calls : List Call) : Bool :=
  image.matchesAt pin position calls none

private theorem Image.replayed {im : Image} {pin : Writer} {pos : Position} {cs : List Call} :
    im.matchesAt pin pos cs (some (cs.foldl (fun h c => (step h c).2) History.empty)) = im.check pin pos cs := by
  rw [← replay_eq]; rfl

/-- Agreement extends to every key, even one absent on both sides. -/
public theorem Image.checked {image : Image} {pin : Writer} {position : Position} {calls : List Call}
    (ok : image.check pin position calls) :
    image.writer = pin ∧ image.position = position ∧ image.decode = replay calls := by
  simp only [check, matchesAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1.1, ok.1.2.1, funext fun k => ?_⟩
  by_cases called : k ∈ calls.map key
  · obtain ⟨_, mem, rfl⟩ := List.mem_map.mp called; exact ok.2.1 _ mem
  unfold decode
  cases found : image.rows.find? (fun r => decide (k = r.1)) with
  | some row =>
    have same := List.find?_some found
    exact (of_decide_eq_true same) ▸ ok.2.2 row (List.mem_of_find?_eq_some found)
  | none =>
    rw [replay_eq]; symm
    refine calls.foldlRecOn (fun h c => (step h c).2) (b := History.empty)
      (motive := fun rows : History Outcome => rows.read k = .unknown) rfl ?_
    intro rows prior call mem
    have other : k ≠ key call := fun eq => called (eq ▸ List.mem_map_of_mem mem)
    cases call with
    | read => exact prior
    | reserve => exact (rows.read_reserve_of_ne other).trans prior
    | resolve => exact (rows.read_resolve_of_ne other _).trans prior

/-- Decoded evidence at the closed cut, on the activated writer before
new work, and after reopening that writer at a retained position. Include
all committed transactions on each side, even with unanswered requests. -/
public structure Transfer where
  /-- Original writer transactions in serialization order. -/
  earlier : List Transaction
  /-- Frozen table at the definitive stop (possibly later than reply closure). -/
  closed : Image
  /-- Replacement before serving new calls. -/
  activated : Image
  /-- Replacement transactions in serialization order. -/
  later : List Transaction
  /-- Table recovered after the replacement restarts. -/
  reopened : Image

private def pins (p : VerifiedPromotion) (old fresh : Writer)
    (protectedAt : Position) : Bool :=
  let request := p.ready.request
  decide (old.scope = request.scope ∧ fresh.scope = request.scope ∧
    old.route = request.expected ∧ fresh.route = request.candidate ∧
    old.incarnation ≠ "" ∧ fresh.incarnation ≠ "" ∧ old.incarnation ≠ fresh.incarnation ∧
    protectedAt.Covers p.activated.applied)

-- Check the remaining source transactions; compare *all* images against
-- their full logs even when incremental auditing starts at the gate.
private def Transfer.checkFrom (x : Transfer) (p : VerifiedPromotion) (old fresh : Writer)
    (stoppedAt protectedAt : Position) (rows : History) (remaining : List Transaction) : Bool :=
  pins p old fresh protectedAt &&
  auditTo old (fun saved =>
    let calls := Transaction.calls x.earlier
    -- At an unchanged position the reopened image must also match the
    -- original cohort. Reuse its audited history, not a second replay.
    decide (protectedAt = p.activated.applied → x.reopened.matchesAt fresh protectedAt calls (some saved) = true) &&
    x.closed.matchesAt old stoppedAt calls (some saved) &&
    x.activated.matchesAt fresh p.activated.applied calls (some saved) &&
    auditTo fresh (fun current => x.reopened.matchesAt fresh protectedAt
      (calls ++ Transaction.calls x.later) (some current)) x.activated.decode x.later) rows remaining

/-- The pins and the restart watermark are supplied independently of the
decoded transactions and copied tables. Require an exact copy at activation. -/
public def Transfer.checkAt (x : Transfer) (p : VerifiedPromotion) (old fresh : Writer)
    (stoppedAt protectedAt : Position) : Bool :=
  x.checkFrom p old fresh stoppedAt protectedAt History.empty x.earlier

/-- Original one-cut profile: no extra commits after acknowledgement closure. -/
@[expose] public def Transfer.check (x : Transfer) (p : VerifiedPromotion) (old fresh : Writer)
    (protectedAt : Position) : Bool :=
  x.checkAt p old fresh p.ready.fence.watermark protectedAt

/-- The reply gate and the stopped writer may have different images. The
exact acknowledged prefix is supplied by the independent stream projection.
Only unanswered transactions can occur after reply authorization closes. -/
public def Transfer.checkStopped (x : Transfer) (p : VerifiedPromotion) (old fresh : Writer)
    (stoppedAt protectedAt : Position) (gate : Image) (prior : List Transaction) : Bool :=
  decide (stoppedAt.Covers p.ready.fence.watermark ∧ p.activated.applied.Covers stoppedAt ∧
    prior <+: x.earlier ∧ (stoppedAt = p.ready.fence.watermark → prior = x.earlier)) &&
  let rest := x.earlier.drop prior.length
  rest.all (·.invocation.reply.isNone) &&
  auditTo old (fun rows =>
    gate.matchesAt old p.ready.fence.watermark (Transaction.calls prior) (some rows) &&
    x.checkFrom p old fresh stoppedAt protectedAt rows rest) History.empty prior

variable {x : Transfer} {p : VerifiedPromotion} {old fresh : Writer} {protectedAt : Position}

-- Auditing the replacement from the actual activated image recovers the
-- full replay exactly because that image passed the earlier comparison.
private theorem Transfer.checkAt_eq (x : Transfer) (p : VerifiedPromotion) (old fresh : Writer)
    (stop protectedAt : Position) :
    x.checkAt p old fresh stop protectedAt =
      (pins p old fresh protectedAt && audit old History.empty x.earlier &&
       decide (protectedAt = p.activated.applied → x.reopened.check fresh protectedAt (Transaction.calls x.earlier) = true) &&
       x.closed.check old stop (Transaction.calls x.earlier) &&
       x.activated.check fresh p.activated.applied (Transaction.calls x.earlier) &&
       audit fresh x.activated.decode x.later &&
       x.reopened.check fresh protectedAt (Transaction.calls x.earlier ++ Transaction.calls x.later)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkAt, checkFrom, auditTo_eq, Image.replayed, Bool.and_eq_true, and_assoc, and_congr_right_iff]
  intro _ _ _ _ copy _
  rw [(Image.checked copy).2.2, replay_eq, ← List.foldl_append, Image.replayed]

/-- The stopped audit checks the same evidence as independent audits of
both the gate prefix and the entire stopped log, including on rejection. -/
public theorem Transfer.checkStopped_eq (x : Transfer) (p : VerifiedPromotion) (old fresh : Writer)
    (stoppedAt protectedAt : Position) (gate : Image) (prior : List Transaction) :
    x.checkStopped p old fresh stoppedAt protectedAt gate prior =
    (decide (stoppedAt.Covers p.ready.fence.watermark ∧ p.activated.applied.Covers stoppedAt ∧
       prior <+: x.earlier ∧ (stoppedAt = p.ready.fence.watermark → prior = x.earlier)) &&
     (x.earlier.drop prior.length).all (·.invocation.reply.isNone) &&
     audit old History.empty prior &&
     gate.check old p.ready.fence.watermark (Transaction.calls prior) &&
     x.checkAt p old fresh stoppedAt protectedAt) := by
  by_cases pre : prior <+: x.earlier
  · have append (f : History → Bool) (rows : History) (xs ys : List Transaction) :
        auditTo old f rows (xs ++ ys) = auditTo old (fun h => auditTo old f h ys) rows xs := by
      induction xs generalizing rows with
      | nil => rfl
      | cons tx xs ih => simp only [List.cons_append, auditTo, ih]
    simp only [checkStopped, checkAt, checkFrom]
    have eq := fun f => append f History.empty prior (x.earlier.drop prior.length)
    rw [List.prefix_iff_eq_append.mp pre] at eq
    simp only [eq, auditTo_eq, Image.replayed]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true]
    tauto
  · simp only [checkStopped, pre, false_and, and_false, decide_false, Bool.false_and]

/-- The writer observations tied to a single verified transfer. The
writer stop coincides with the fence only in the simultaneous profile. -/
@[expose] public def Transfer.Writers (x : Transfer) (p : VerifiedPromotion) (old fresh : Writer)
    (stop protectedAt : Position) : Prop :=
  old.scope = p.ready.request.scope ∧ fresh.scope = p.ready.request.scope ∧
  old.route = p.ready.request.expected ∧ fresh.route = p.ready.request.candidate ∧
  old.incarnation ≠ fresh.incarnation ∧
  (∀ tx ∈ x.earlier, tx.writer = old) ∧ x.closed.writer = old ∧
  x.closed.position = stop ∧
  x.activated.writer = fresh ∧ x.activated.position = p.activated.applied ∧
  (∀ tx ∈ x.later, tx.writer = fresh) ∧ x.reopened.writer = fresh ∧
  x.reopened.position = protectedAt ∧ protectedAt.Covers p.activated.applied

/-- A stale or substituted writer cannot pass by retaining only the scope,
route, numeric offset or even the complete decoded table. -/
public theorem Transfer.writersAt {stop : Position} (ok : x.checkAt p old fresh stop protectedAt) :
    x.Writers p old fresh stop protectedAt := by
  simp only [checkAt_eq, pins, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b, c, d, _, _, e, f⟩, prior⟩, _⟩, closed⟩, copy⟩, later⟩, current⟩ := ok
  exact ⟨a, b, c, d, e, (audited prior).1, (Image.checked closed).1, (Image.checked closed).2.1,
    (Image.checked copy).1, (Image.checked copy).2.1, (audited later).1,
    (Image.checked current).1, (Image.checked current).2.1, f⟩

/-- A serial provider records every admitted invocation independently of
transaction order. All these calls took effect, even if delivery was lost.
The point may be the transaction return when no other call intervenes. -/
public structure Serial where
  /-- Caller observations on the old route. -/
  earlier : Calls
  /-- Caller observations on the replacement. -/
  later : Calls
  /-- Logical point indexed by the invocation start. -/
  point : Nat → Nat
  /-- End of the first batch, before the replacement starts. -/
  boundary : Nat

private def aligned (point : Nat → Nat) (calls : Calls) (xs : List Transaction) : Bool :=
  decide (calls = xs.map Transaction.invocation ∧ (calls.map Invocation.start).Nodup ∧
    (∀ i ∈ calls, i.start ≤ point i.start ∧ ∀ r ∈ i.reply, point i.start ≤ r.1) ∧
    calls.Pairwise fun i j => point i.start < j.start)

/-- Require independent caller order, exact delivered responses and a
point within each call. Delayed delivery may cross the handoff. -/
public def Serial.check (s : Serial) (x : Transfer) : Bool :=
  aligned s.point s.earlier x.earlier && aligned s.point s.later x.later &&
    decide ((∀ i ∈ s.earlier, s.point i.start ≤ s.boundary) ∧
      (∀ i ∈ s.later, s.boundary < i.start))

private theorem aligned_cuts {point : Nat → Nat} {calls : Calls} {xs : List Transaction}
    (h : aligned point calls xs) :
    ∃ cuts : Cuts calls (xs.map Transaction.invocation), cuts.point = point := by
  simp only [aligned, decide_eq_true_eq] at h
  obtain ⟨rfl, unique, within, ordered⟩ := h
  exact ⟨⟨point, fun _ => true, unique, by simp, fun i hi => (within i hi).1,
    fun i hi => (within i hi).2, ordered.imp_of_mem fun _ hj lt =>
      lt.le.trans (within _ hj).1⟩, rfl⟩

/-- Supply exactly the scheduling premises of `Transfer.historyAt`. Physical
custody, completeness and the closed authority state are still external. -/
public theorem Serial.cuts {s : Serial} (ok : s.check x) :
    ∃ (first : Cuts s.earlier (x.earlier.map Transaction.invocation))
      (last : Cuts s.later (x.later.map Transaction.invocation)),
      (s.earlier.map Invocation.start).Disjoint (s.later.map Invocation.start) ∧
      (∀ i ∈ s.earlier, max i.start (first.point i.start) ≤ s.boundary) ∧
      (∀ i ∈ x.later.map Transaction.invocation, s.boundary ≤ last.point i.start) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨a, b⟩, left, right⟩ := ok
  obtain ⟨first, h⟩ := aligned_cuts a; obtain ⟨last, k⟩ := aligned_cuts b
  simp only [aligned, decide_eq_true_eq] at a b
  refine ⟨first, last, fun t ht hu => ?_, fun i hi => by rw [h, max_eq_right (a.2.2.1 i hi).1]; exact left i hi,
    fun i hi => by rw [k]; rw [← b.1] at hi; exact (right i hi).le.trans (b.2.2.1 i hi).1⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  obtain ⟨j, hj, same⟩ := List.mem_map.mp hu
  exact (right j hj).not_ge (same ▸ ((a.2.2.1 i hi).1.trans (left i hi)))

/-- One protected retry point for both cohorts. Index it by the actual
successor so a continuation cannot choose another state with the same route.
The protected log need only be a prefix of the writer's observation. -/
public structure Transfer.Recovered (x : Transfer) (before : AuthorityHandoff.State Call)
    (old fresh : Writer) (calls : Calls) (after : AuthorityHandoff.State Call) : Prop where
  copied : x.closed.decode = x.activated.decode
  reopened : x.reopened.decode = replay after.authority.protectedLog
  explained : InvocationHistory.Explains step History.empty calls after.authority.protectedLog
  steps : Relation.ReflTransGen AuthorityHandoff.State.Step before after
  route : after.route = some fresh.route.epoch
  protectedLog : after.authority.protectedLog = Transaction.calls x.earlier ++ Transaction.calls x.later
  future : ∀ next, Relation.ReflTransGen AuthorityHandoff.State.Step after next → ¬ next.CanUse old.route.epoch ∧
    ∀ epoch snapshot, next.CanAuthorize epoch snapshot → after.authority.protectedLog <+: snapshot

/-- A verified full copy binds the closed and restarted tables to a
single legal history. The old calls can receive delayed answers. After
protecting the successor checkpoint, every later admitted snapshot in
this history extends it and the old route remains fenced. -/
public theorem Transfer.historyAt {stop : Position} {before : AuthorityHandoff.State Call} {calls more : Calls} {boundary : Nat}
    (ok : x.checkAt p old fresh stop protectedAt)
    (first : Cuts calls (x.earlier.map Transaction.invocation)) (last : Cuts more (x.later.map Transaction.invocation))
    (distinct : (calls.map Invocation.start).Disjoint (more.map Invocation.start))
    (started : ∀ i ∈ calls, max i.start (first.point i.start) ≤ boundary)
    (later : ∀ i ∈ x.later.map Transaction.invocation, boundary ≤ last.point i.start)
    (draining : before.admission = .draining) (epochAtClose : old.route.epoch = before.authority.writer.epoch)
    (complete : before.authority.writer.observation = Transaction.calls x.earlier) :
    ∃ after, x.Recovered before old fresh (calls ++ more) after := by
  simp only [checkAt_eq, pins, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _, expected, candidate, _⟩, original⟩, _⟩, frozen⟩, copy⟩, tail⟩, current⟩ := ok
  have advance := expected ▸ candidate ▸ Completion.Promotion.Request.epoch_advances p.ready.valid
  have allowed : before.CanAuthorize old.route.epoch (Transaction.calls x.earlier) :=
    ⟨⟨by rw [draining]; decide, epochAtClose⟩, epochAtClose, complete ▸ before.authority.covers, by rw [complete]⟩
  -- Close the old prefix, publish its copy and append only the replacement cohort.
  let prior := Transaction.calls x.earlier
  let moreCalls := Transaction.calls x.later
  let saved := before.authorize old.route.epoch prior allowed
  have cut : saved.authority.CanServe saved.authority.writer.epoch prior := ⟨rfl, List.prefix_rfl, allowed.2.2.2⟩
  let closed := saved.close prior cut
  have close := AuthorityHandoff.State.Step.close saved draining prior cut
  let target : Cell (List Call) := ⟨fresh.route.epoch, prior⟩
  have eligible : closed.authority.CanPromote target := ⟨lt_of_eq_of_lt epochAtClose.symm advance, List.prefix_rfl⟩
  let installed := closed.publish target eligible
  have useNew : installed.CanUse fresh.route.epoch := ⟨by change AuthorityHandoff.Admission.serving ≠ .fenced; decide, rfl⟩
  let next := {installed with authority := installed.authority.append fresh.route.epoch moreCalls}
  have steps := (Relation.ReflTransGen.single (.publish closed rfl target eligible : closed.Step installed)).tail
    (.append installed _ moreCalls useNew)
  have served : next.CanAuthorize fresh.route.epoch (prior ++ moreCalls) := by
    refine ⟨⟨useNew.1, ?_⟩, ?_, List.prefix_append prior moreCalls, ?_⟩ <;>
      simp only [next, AuthorityPromotion.State.append, installed, AuthorityHandoff.State.publish,
        AuthorityPromotion.State.promote, Cell.publish, target, ↓reduceIte, List.prefix_rfl]
  have same := (Image.checked copy).2.2; rw [same, replay_eq] at tail
  have len : (x.earlier.map Transaction.invocation).length = (Transaction.calls x.earlier).length := (List.length_map ..).symm
  obtain ⟨_, _, _, _, _, explained, _⟩ := Failover.history first last distinct
    (fun i hi => (le_max_left _ _).trans (started i hi)) later (audited original).2.1 allowed (.single close) rfl steps served
    (by rw [len, List.drop_left]; rfl) (by rw [len, List.take_left, replay_eq]; exact (audited tail).2.1)
  -- Protect the full log at the same cut used to explain both cohorts.
  have protect := AuthorityHandoff.State.Step.authorize _ _ _ served
  refine ⟨_, (Image.checked frozen).2.2.trans same.symm, (Image.checked current).2.2, explained,
    (((Relation.ReflTransGen.single (.authorize _ _ _ allowed)).tail close).trans steps).tail protect,
    congrArg some served.1.2.symm, rfl,
    fun future continuation => ⟨by
      rw [epochAtClose]
      exact AuthorityHandoff.State.cached_route_fenced (before := closed) rfl ((steps.tail protect).trans continuation),
      fun _ _ auth => AuthorityHandoff.State.authorized_reply_survives served continuation auth⟩⟩

/-- Retrying an exposed decision is a comparison; a pending generation
can still commit. Both cases use the *same* recovered state. -/
@[expose] public def ResolutionCases (rows : History) (calls : Calls) : Prop :=
  (∀ {i : Invocation Call Reply} (_ : i ∈ calls) {time : Nat} {answer : Reply}
      (_ : i.reply = some (time, answer)) {k : Key} {d : Outcome},
      Exposes i.call answer k d →
      rows.read k = .terminal d ∧
        rows.read k ≠ .pending ∧
        ∀ proposed, basic .postgres rows (.resolve k proposed) =
          (.resolved (if proposed = d then .alreadyCommitted else .conflict), rows)) ∧
  (∀ {k : Key}, rows.read k = .pending → ∀ (proposed : Outcome),
    basic .postgres rows (.resolve k proposed) =
      (.resolved .committed, Function.update rows k (.terminal proposed)))

/-- Resolution needs only the explained history at this retry point. -/
public theorem Transfer.Recovered.resolutions {before old fresh calls after}
    (recovered : x.Recovered before old fresh calls after) : ResolutionCases x.reopened.decode calls := by
  constructor
  · intro i hi time answer hr k d seen
    obtain ⟨fixed, retry⟩ := retry_after_exposure recovered.explained recovered.reopened hi hr seen
    exact ⟨fixed, (by rw [fixed]; simp only [ne_eq, reduceCtorEq, not_false_eq_true]), retry⟩
  · intro k pending proposed
    rw [basic_step]; simp only [step, History.resolve, pending, Prod.map, id_eq]

/-- The acknowledged and stopped images are checked independently. -/
public theorem Transfer.stopped_images {stop : Position} {gate : Image} {prior : List Transaction}
    (ok : x.checkStopped p old fresh stop protectedAt gate prior) :
    gate.decode = replay (Transaction.calls prior) ∧ prior <+: x.earlier ∧
    x.checkAt p old fresh stop protectedAt := by
  simp only [checkStopped_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨(Image.checked ok.1.2).2.2, ok.1.1.1.1.2.2.1, ok.2⟩

/-- Stronger than caller exposure: even if no reply escaped and no other
caller read the outcome, a resolution in the complete transaction audit
survives the switch and restart. Membership needs independent commit evidence. -/
public theorem Transfer.retry_at_stop {stop : Position} (ok : x.checkAt p old fresh stop protectedAt)
    {tx : Transaction} (member : tx ∈ x.earlier ++ x.later) {k : Key} {d : Outcome}
    (seen : Exposes tx.invocation.call tx.result k d) :
    x.reopened.decode.read k = .terminal d ∧ ∀ proposed,
      basic .postgres x.reopened.decode (.resolve k proposed) =
        (.resolved (if proposed = d then .alreadyCommitted else .conflict), x.reopened.decode) := by
  simp only [checkAt_eq, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨_, prior⟩, _⟩, _⟩, copy⟩, tail⟩, current⟩ := ok
  have exactCopy := (Image.checked copy).2.2
  have fixed : x.reopened.decode.read k = .terminal d := by
    change (k, d) ∈ x.reopened.decode.decisions
    rw [(Image.checked current).2.2, replay_eq, List.foldl_append]
    rcases List.mem_append.mp member with early | late
    · exact retain ((audited prior).2.2 _ early seen) (Transaction.calls x.later)
    · rw [exactCopy, replay_eq] at tail
      exact (audited tail).2.2 _ late seen
  exact ⟨fixed, terminal_retry fixed⟩

/-- The stop audit is inhabited even with a *state-changing* unanswered
commit beyond acknowledgement closure. Using the protected image in place
of the stopped one (or vice versa) fails. -/
public theorem unanswered_suffix :
    let q : Promotion.Request := ⟨"move", "jobs", ⟨"old", 0⟩, ⟨"new", 1⟩, ⟨"db", 10⟩⟩
    let stop : Position := ⟨"db", 12⟩
    let active : Position := ⟨"db", 20⟩
    let old : Writer := ⟨q.scope, q.expected, "a"⟩
    let fresh : Writer := ⟨q.scope, q.candidate, "b"⟩
    let k : Key := ⟨1, 0⟩
    let saved : Transaction := ⟨old, ⟨0, .reserve k, some (1, .reserved)⟩, .unknown, .reserved, .pending⟩
    let lost : Transaction := ⟨old, ⟨2, .resolve k .succeeded, none⟩, .pending, .resolved .committed, .terminal .succeeded⟩
    let gate : Image := ⟨old, q.watermark, [(k, .pending)]⟩
    let frozen : Image := ⟨old, stop, [(k, .terminal .succeeded)]⟩
    let target : Image := ⟨fresh, active, frozen.rows⟩
    let x : Transfer := ⟨[saved, lost], frozen, target, [], target⟩
    let receipt : Promotion.Receipt := ⟨q, ⟨q, q.watermark⟩, ⟨q, .writer, active⟩, ⟨q, .writer, active⟩⟩
    (Promotion.verify receipt).any (fun p => x.checkStopped p old fresh stop active gate [saved] &&
      !x.check p old fresh active &&
      !x.checkStopped p old fresh stop active {gate with rows := frozen.rows} [saved]) = true ∧
    gate.decode k = .pending ∧ x.reopened.decode k = .terminal .succeeded := by
  intro q stop active old fresh k saved lost gate frozen target x receipt
  refine ⟨?_, rfl, rfl⟩
  have valid : q.valid = true := by rfl
  have cut : q.watermark.Covers q.watermark := ⟨rfl, le_rfl⟩
  have next : active.Covers q.watermark := ⟨rfl, by decide⟩
  have now : active.Covers active := ⟨rfl, le_rfl⟩
  simp only [receipt, Promotion.verify, Promotion.Ready.check, Promotion.validFence, valid,
    Promotion.activate?, ↓reduceDIte, Option.bind_eq_bind, pure, Option.any, cut, next, now,
    and_self, Option.bind]
  have ne : stop ≠ q.watermark := fun e => (by decide : (12 : Nat) ≠ 10) (congrArg (fun p : Position => p.offset) e)
  simp only [Transfer.checkStopped_eq, Transfer.check, Transfer.checkAt_eq, pins,
    Image.check, Image.matchesAt, x, frozen, gate, target, ne, false_implies]
  rfl

end Hydra.Persistence.Failover
