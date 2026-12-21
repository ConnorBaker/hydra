module

public import HydraCompletionLaws.Execution.Persistence
public import HydraCompletionLaws.PromotionRoute
import all HydraCompletionLaws.Execution.Persistence
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraCompletionApi.Completion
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
      ¬ next.CanUse p.ready.request.expected.epoch := by
  obtain ⟨next, step, route, _, applied⟩ :=
    p.denotesPublish closed journal fenced same cut coverage
  have serving : next.admission = .serving ∧ p.ready.request.candidate.epoch = next.authority.writer.epoch := by
    unfold AuthorityHandoff.State.route at route; split at route <;> simp_all
  have excluded := AuthorityHandoff.State.cached_route_fenced fenced (.single step)
  rw [same] at excluded
  exact ⟨next, step, route, applied ▸ ⟨⟨by simp [serving.1], serving.2⟩, serving.2, next.authority.covers, List.prefix_rfl⟩, excluded⟩

/-- Replay just the logical transactions in a served snapshot. -/
public def replay (snapshot : List Call) : History :=
  snapshot.foldl (fun s c => (step s c).2) History.empty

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
  have older := (AuthorityPromotion.State.preserves_of_steps (AuthorityHandoff.State.refines drain)).1
  have advance : closed.authority.writer.epoch < fresh := Nat.lt_of_le_of_ne
    ((AuthorityPromotion.State.preserves_of_steps (AuthorityHandoff.State.refines transfer)).1.trans_eq served.1.2.symm)
    fun eq => excluded (eq.symm ▸ served.1)
  have lt := Nat.lt_of_le_of_lt (allowed.1.2.trans_le older) advance
  refine ⟨lt, fun stale => lt.ne (stale.2.trans served.1.2.symm), kept, ?_⟩
  obtain ⟨rest, rfl⟩ := kept
  rw [← List.length_map (f := Invocation.call) (as := order), List.drop_left] at accounted
  rw [← List.length_map (f := Invocation.call) (as := order), List.take_left] at recovered ⊢
  obtain ⟨earlier, _, eq⟩ := basic_history .postgres first original
  rw [basic_step] at recovered
  obtain ⟨answers, result⟩ := batches_agree recovered
  have combined := earlier.append (⟨suffix, last.schedule, answers, accounted⟩ :
      InvocationHistory.Explains step (replay (order.map Invocation.call)) more rest) distinct fun i hi j hj r hr =>
    (started i hi).trans ((later j (last.schedule.occurrences.2.2 j hj (by simp [show j.reply = some r from hr]))).trans
      (last.observed j (last.schedule.occurrences.2.2 j hj (by simp [show j.reply = some r from hr])) r hr))
  exact ⟨by simpa [replay, List.foldl_map] using eq,
    by rw [← accounted]; simpa [replay, List.foldl_map] using result, combined, retains_of_explains combined⟩

private theorem retain {s : History} {k : Key} {d : Outcome}
    (seen : (k, d) ∈ s.decisions) (rest : Calls) :
    (k, d) ∈ (rest.foldl (fun rows i => (step rows i.call).2) s).decisions := by
  induction rest generalizing s with | nil => exact seen | cons i _ ih => exact ih (preserves s i.call seen)

private theorem exposed {s : History} {i : Invocation Call Reply} {time : Nat}
    {answer : Reply} {k : Key} {d : Outcome} {order : Calls}
    (agrees : Agrees step s order) (member : i ∈ order)
    (response : i.reply = some (time, answer)) (seen : Exposes i.call answer k d) :
    (k, d) ∈ (order.foldl (fun rows j => (step rows j.call).2) s).decisions := by
  induction order generalizing s with
  | nil => contradiction
  | cons j _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact retain (established _ seen (agrees.1 (time, answer) response)) _
    · exact ih agrees.2 later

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
        (.resolved (if proposed = d then .alreadyCommitted else .conflict), rows) := by
  obtain ⟨order, schedule, agrees, rfl⟩ := explained
  have fixed : rows.read k = .terminal d := by
    rw [recovered, replay, List.foldl_map]
    exact exposed agrees (schedule.occurrences.2.2 i called (by simp [received])) received seen
  exact ⟨fixed, fun proposed => by rw [basic_step]; simp [step, History.resolve, fixed, Prod.map]⟩

/-- If the interruption left the reservation pending instead, a retry
can be the first commit. An absent generation still requires reservation. -/
public theorem retry_pending {rows : History} {k : Key} (pending : rows.read k = .pending)
    (proposed : Outcome) :
    basic .postgres rows (.resolve k proposed) =
      (.resolved .committed, Function.update rows k (.terminal proposed)) := by
  rw [basic_step]; simp [step, History.resolve, pending]

private theorem stillKnown (rows : History) (c : Call) (k : Key)
    (known : rows.read k ≠ .unknown) : (step rows c).2.read k ≠ .unknown := by
  cases c with
  | read => exact known
  | reserve other =>
    change (rows.reserve other).read k ≠ .unknown
    by_cases h : k = other <;> [subst other; exact fun e => known (by rwa [History.read_reserve_of_ne rows h] at e)]
    rw [History.read_reserve]; cases rows.read k <;> simp
  | resolve other outcome =>
    change (rows.resolve other outcome).2.read k ≠ .unknown
    by_cases h : k = other <;> [subst other; exact fun e => known (by rwa [History.read_resolve_of_ne rows h] at e)]
    rw [History.read_resolve]; cases h' : rows.read k <;> simp_all

/-- A read snapshot can precede the sampled protection bound, which can
itself precede replay. Interpret positions on one verified source history.
An applied copy preserves every exposed decision. A pending generation
can have advanced to a terminal state but cannot disappear. -/
public theorem read_at_applied {journal : Position → List Call}
    {snapshot : List Call} {bound applied : Position}
    (captured : snapshot <+: journal bound)
    (covered : applied.Covers bound)
    (prefixes : ∀ {x y}, Position.Covers x y → journal y <+: journal x)
    (k : Key) :
    (∀ outcome, (replay snapshot).read k = .terminal outcome →
      (replay (journal applied)).read k = .terminal outcome) ∧
    ((replay snapshot).read k ≠ .unknown →
      (replay (journal applied)).read k ≠ .unknown) := by
  obtain ⟨suffix, equal⟩ := captured.trans (prefixes covered)
  simp only [← equal, replay, List.foldl_append]
  generalize List.foldl _ History.empty snapshot = rows; clear equal
  induction suffix generalizing rows with
  | nil => exact ⟨fun _ h => h, fun h => h⟩
  | cons c _ ih =>
    have next := ih (step rows c).2
    exact ⟨fun outcome h => next.1 outcome (preserves _ _ (show (k, outcome) ∈ rows.decisions from h)),
      fun known => next.2 (stillKnown rows c k known)⟩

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

private def matchesReply : Reply → Reply → Bool
  | .reserved, .reserved => true
  | .resolved a, .resolved b => decide (a = b)
  | .observed a, .observed b => decide (a = b)
  | _, _ => false

private theorem matches_iff {a b : Reply} : matchesReply a b ↔ a = b := by
  cases a <;> cases b <;> simp [matchesReply]

/-- Compare both observations and every returned answer with a replay
starting at the previous protected image. -/
public def audit (pin : Writer) (rows : History) : List Transaction → Bool
  | [] => true
  | tx :: rest =>
    let i := tx.invocation
    let (reply, next) := step rows i.call
    decide (tx.writer = pin ∧ tx.prior = rows (key i.call) ∧ tx.committed = next (key i.call)) &&
      matchesReply reply tx.result &&
      (i.reply.all fun r => matchesReply tx.result r.2) && audit pin next rest

/-- Logical order including reads. -/
public def Transaction.calls (xs : List Transaction) := (xs.map Transaction.invocation).map Invocation.call

private theorem audited {pin : Writer} {xs : List Transaction} {rows : History}
    (ok : audit pin rows xs) :
    (∀ tx ∈ xs, tx.writer = pin) ∧
    Batches (basic .postgres) rows (xs.map Transaction.invocation)
      ((Transaction.calls xs).foldl (fun h c => (step h c).2) rows) := by
  rw [basic_step]
  induction xs generalizing rows with
  | nil => exact ⟨by simp, .empty _⟩
  | cons tx _ ih =>
    simp only [audit, Bool.and_eq_true, decide_eq_true_eq, matches_iff, Option.all_eq_true] at ok
    obtain ⟨⟨⟨⟨same, _, _⟩, result⟩, returned⟩, rest⟩ := ok
    exact ⟨List.forall_mem_cons.mpr ⟨same, (ih rest).1⟩,
      .next (Prod.eta _).symm (fun r hr => result.trans (returned r hr)) (ih rest).2⟩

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

/-- Compare all called and all present keys. Reject duplicate rows. -/
public def Image.check (image : Image) (pin : Writer) (position : Position)
    (calls : List Call) : Bool :=
  decide (image.writer = pin ∧ image.position = position ∧ (image.rows.map Prod.fst).Nodup ∧
    ∀ row ∈ image.rows, row.2 ≠ .unknown) &&
    (calls.map key ++ image.rows.map Prod.fst).all fun k => decide (image.decode k = replay calls k)

private theorem absent {k : Key} {calls : List Call} {rows : History}
    (missing : k ∉ calls.map key) (initial : rows k = .unknown) :
    calls.foldl (fun h c => (step h c).2) rows k = .unknown := by
  induction calls generalizing rows with
  | nil => exact initial
  | cons c _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at missing
    apply ih missing.2; rw [← basic_step .postgres]
    cases c <;> simp only [key] at missing <;> simp [basic, initial] <;> split_ifs <;>
      simp [Function.update_of_ne missing.1, initial]

/-- Agreement extends to every key, even one absent on both sides. -/
public theorem Image.checked {image : Image} {pin : Writer} {position : Position} {calls : List Call}
    (ok : image.check pin position calls) :
    image.writer = pin ∧ image.position = position ∧ image.decode = replay calls := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1.1, ok.1.2.1, funext fun k => ?_⟩
  by_cases h : k ∈ calls.map key ++ image.rows.map Prod.fst
  · exact ok.2 k h
  simp only [List.mem_append, not_or] at h
  have miss : (image.rows.find? fun r => decide (k = r.1)) = none :=
    List.find?_eq_none.mpr fun row mem eq => h.2 (List.mem_map.mpr ⟨row, mem, (decide_eq_true_eq.mp eq).symm⟩)
  exact (show image.decode k = .unknown by simp [decode, miss]).trans (absent h.1 (rows := History.empty) rfl).symm

/-- Decoded evidence at the closed cut, on the activated writer before
new work, and after reopening that writer at a retained position. Include
all committed transactions on each side, even with unanswered requests. -/
public structure Transfer where
  /-- Original writer transactions in serialization order. -/
  earlier : List Transaction
  /-- Frozen table at the fence. -/
  closed : Image
  /-- Replacement before serving new calls. -/
  activated : Image
  /-- Replacement transactions in serialization order. -/
  later : List Transaction
  /-- Table recovered after the replacement restarts. -/
  reopened : Image

/-- The pins and the restart watermark are supplied independently of the
decoded transactions and copied tables. Require an exact copy at activation. -/
public def Transfer.check (x : Transfer) (p : VerifiedPromotion) (old fresh : Writer)
    (protectedAt : Position) : Bool :=
  let request := p.ready.request
  decide (old.scope = request.scope ∧ fresh.scope = request.scope ∧
    old.route = request.expected ∧ fresh.route = request.candidate ∧
    old.incarnation ≠ "" ∧ fresh.incarnation ≠ "" ∧ old.incarnation ≠ fresh.incarnation ∧
    protectedAt.Covers p.activated.applied ∧
    (protectedAt = p.activated.applied →
      x.reopened.check fresh protectedAt (Transaction.calls x.earlier) = true)) &&
  audit old History.empty x.earlier &&
  x.closed.check old p.ready.fence.watermark (Transaction.calls x.earlier) &&
  x.activated.check fresh p.activated.applied (Transaction.calls x.earlier) &&
  audit fresh x.activated.decode x.later &&
  x.reopened.check fresh protectedAt (Transaction.calls x.earlier ++ Transaction.calls x.later)

variable {x : Transfer} {p : VerifiedPromotion} {old fresh : Writer} {protectedAt : Position}

/-- A stale or substituted writer cannot pass by retaining only the scope,
route, numeric offset or even the complete decoded table. -/
public theorem Transfer.writers (ok : x.check p old fresh protectedAt) :
    old.scope = p.ready.request.scope ∧ fresh.scope = p.ready.request.scope ∧
    old.route = p.ready.request.expected ∧ fresh.route = p.ready.request.candidate ∧
    old.incarnation ≠ fresh.incarnation ∧
    (∀ tx ∈ x.earlier, tx.writer = old) ∧ x.closed.writer = old ∧
    x.closed.position = p.ready.fence.watermark ∧
    x.activated.writer = fresh ∧ x.activated.position = p.activated.applied ∧
    (∀ tx ∈ x.later, tx.writer = fresh) ∧ x.reopened.writer = fresh ∧
    x.reopened.position = protectedAt ∧ protectedAt.Covers p.activated.applied := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a, b, c, d, _, _, e, f, _⟩, prior⟩, closed⟩, copy⟩, later⟩, current⟩ := ok
  exact ⟨a, b, c, d, e, (audited prior).1, (Image.checked closed).1, (Image.checked closed).2.1,
    (Image.checked copy).1, (Image.checked copy).2.1, (audited later).1,
    (Image.checked current).1, (Image.checked current).2.1, f⟩

/-- A read can leave the replay position unchanged. It cannot justify
a different table at that position. -/
public theorem Transfer.same_position (ok : x.check p old fresh protectedAt)
    (same : protectedAt = p.activated.applied) : x.reopened.decode = x.activated.decode := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_, _, _, _, _, _, _, _, equal⟩, _⟩, _⟩, copy⟩, _⟩, _⟩ := ok
  exact (Image.checked (equal same)).2.2.trans (Image.checked copy).2.2.symm

private theorem switch {before : AuthorityHandoff.State Call} {prior : List Call}
    (draining : before.admission = .draining)
    (allowed : before.CanAuthorize old.route.epoch prior)
    (advance : old.route.epoch < fresh.route.epoch) (more : List Call) :
    ∃ closed after, (before.authorize old.route.epoch prior allowed).Step closed ∧
      closed.admission = .fenced ∧ closed.authority.writer.epoch = old.route.epoch ∧
      Relation.ReflTransGen AuthorityHandoff.State.Step closed after ∧
      after.admission = .serving ∧ after.CanAuthorize fresh.route.epoch (prior ++ more) := by
  let saved := before.authorize old.route.epoch prior allowed
  have cut : saved.authority.CanServe saved.authority.writer.epoch prior := ⟨rfl, List.prefix_rfl, allowed.2.2.2⟩
  let closed := saved.close prior cut
  let target : Cell (List Call) := ⟨fresh.route.epoch, prior⟩
  have eligible : closed.authority.CanPromote target := ⟨lt_of_eq_of_lt allowed.1.2.symm advance, List.prefix_rfl⟩
  let installed := closed.publish target eligible
  have useNew : installed.CanUse fresh.route.epoch := ⟨by change AuthorityHandoff.Admission.serving ≠ .fenced; decide, rfl⟩
  let after := {installed with authority := installed.authority.append fresh.route.epoch more}
  have appended : after.authority.writer = (⟨fresh.route.epoch, prior ++ more⟩ : Cell (List Call)) := by
    change target.publish fresh.route.epoch (prior ++ more) = _; simp [Cell.publish, target]
  exact ⟨closed, after, .close saved draining _ cut, rfl, allowed.1.2.symm,
    (Relation.ReflTransGen.single (.publish closed rfl target eligible)).tail (.append installed _ more useNew), rfl,
    ⟨⟨useNew.1, congrArg Cell.epoch appended.symm⟩, congrArg Cell.epoch appended.symm, List.prefix_append prior more, by rw [appended]⟩⟩

deriving instance DecidableEq for Call, Reply, Invocation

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

/-- Supply exactly the scheduling premises of `Transfer.history`. Physical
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

/-- A verified full copy binds the closed and restarted tables to a
single legal history. The old calls can receive delayed answers. After
protecting the successor checkpoint, every later admitted snapshot in
this history extends it and the old route remains fenced. -/
public theorem Transfer.history {before : AuthorityHandoff.State Call} {calls more : Calls} {boundary : Nat}
    (ok : x.check p old fresh protectedAt)
    (first : Cuts calls (x.earlier.map Transaction.invocation)) (last : Cuts more (x.later.map Transaction.invocation))
    (distinct : (calls.map Invocation.start).Disjoint (more.map Invocation.start))
    (started : ∀ i ∈ calls, max i.start (first.point i.start) ≤ boundary)
    (later : ∀ i ∈ x.later.map Transaction.invocation, boundary ≤ last.point i.start)
    (draining : before.admission = .draining) (epochAtClose : old.route.epoch = before.authority.writer.epoch)
    (complete : before.authority.writer.observation = Transaction.calls x.earlier) :
    x.closed.decode = x.activated.decode ∧ x.reopened.decode = replay (Transaction.calls x.earlier ++ Transaction.calls x.later) ∧
    InvocationHistory.Explains step History.empty (calls ++ more) (Transaction.calls x.earlier ++ Transaction.calls x.later) ∧
    Retains (calls ++ more) ∧ ∃ after : AuthorityHandoff.State Call,
      Relation.ReflTransGen AuthorityHandoff.State.Step before after ∧ after.route = some fresh.route.epoch ∧
      after.authority.protectedLog = Transaction.calls x.earlier ++ Transaction.calls x.later ∧
      ∀ future, Relation.ReflTransGen AuthorityHandoff.State.Step after future → ¬ future.CanUse old.route.epoch ∧
        ∀ epoch snapshot, future.CanAuthorize epoch snapshot → Transaction.calls x.earlier ++ Transaction.calls x.later <+: snapshot := by
  obtain ⟨_, _, expected, candidate, _⟩ := writers ok
  have advance := expected ▸ candidate ▸ Completion.Promotion.Request.epoch_advances p.ready.valid
  have allowed : before.CanAuthorize old.route.epoch (Transaction.calls x.earlier) :=
    ⟨⟨by rw [draining]; decide, epochAtClose⟩, epochAtClose, complete ▸ before.authority.covers, by rw [complete]⟩
  obtain ⟨closed, next, close, fenced, epoch, steps, serving, served⟩ := switch draining allowed advance (Transaction.calls x.later)
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, prior⟩, frozen⟩, copy⟩, tail⟩, current⟩ := ok
  have same := (Image.checked copy).2.2; rw [same] at tail
  have len : (x.earlier.map Transaction.invocation).length = (Transaction.calls x.earlier).length := (List.length_map ..).symm
  obtain ⟨_, _, _, _, _, explained, retains⟩ := Failover.history first last distinct
    (fun i hi => (le_max_left _ _).trans (started i hi)) later (audited prior).2 allowed (.single close) fenced steps served
    (by rw [len, List.drop_left]; rfl) (by rw [len, List.take_left]; exact (audited tail).2)
  have protect := AuthorityHandoff.State.Step.authorize _ _ _ served
  refine ⟨(Image.checked frozen).2.2.trans same.symm, (Image.checked current).2.2, explained, retains, _,
    (((Relation.ReflTransGen.single (.authorize _ _ _ allowed)).tail close).trans steps).tail protect, ?_, rfl,
    fun future continuation => ⟨by rw [← epoch]; exact AuthorityHandoff.State.cached_route_fenced fenced ((steps.tail protect).trans continuation),
      fun _ _ auth => AuthorityHandoff.State.authorized_reply_survives served continuation auth⟩⟩
  change next.route = some fresh.route.epoch; unfold AuthorityHandoff.State.route; simp [serving, served.1.2]

/-- At the reopened checkpoint a checked authoritative read must repeat
a previously exposed outcome. The earlier exposure may itself be a read
whose resolver lost its answer. -/
public theorem Transfer.read_after_restart {calls : Calls} {k : Key} {d : Outcome}
    (ok : x.check p old fresh protectedAt)
    (legal : InvocationHistory.Explains step History.empty calls
      (Transaction.calls x.earlier ++ Transaction.calls x.later))
    {i : Invocation Call Reply} (called : i ∈ calls) {time : Nat} {answer : Reply}
    (received : i.reply = some (time, answer)) (seen : Exposes i.call answer k d)
    {tx : Transaction} {rest : List Transaction} (read : tx.invocation.call = .read k)
    (checked : audit fresh x.reopened.decode (tx :: rest)) :
    tx.writer = fresh ∧ tx.prior = .terminal d ∧ tx.result = .observed (.terminal d) ∧
      tx.committed = .terminal d ∧
      ∀ reply ∈ tx.invocation.reply, reply.2 = .observed (.terminal d) := by
  have current := (Image.checked (Bool.and_eq_true_iff.mp ok).2).2.2
  have stable := (retry_after_exposure legal current called received seen).1
  change x.reopened.decode k = .terminal d at stable
  simp only [audit, read, key, step, History.read, stable, Bool.and_eq_true,
    decide_eq_true_eq, matches_iff, Option.all_eq_true] at checked
  exact ⟨checked.1.1.1.1, checked.1.1.1.2.1, checked.1.1.2.symm, checked.1.1.1.2.2,
    fun r hr => (checked.1.2 r hr).symm.trans checked.1.1.2.symm⟩

end Hydra.Persistence.Failover