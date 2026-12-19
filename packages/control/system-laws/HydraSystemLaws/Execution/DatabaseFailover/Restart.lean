module

public import HydraSystemLaws.Execution.DatabaseFailover
import all HydraSystemLaws.Execution.DatabaseFailover
import all HydraCompletionLaws.Execution.Persistence
import all HydraCompletionApi.Completion
import all HydraAuthorityLaws.AuthorityHandoff
import all HydraAuthority.AuthorityPromotion
import all HydraAuthority.Fencing

/-! Audit a cooperative handoff with a full copy at the closed cut.
The provider supplies independent physical identities, complete decoded
observations and evidence of exclusion. An audit cannot create a fence. -/

namespace Hydra.Persistence.Failover

open Completion ConcurrentGrants Sql
open Completion.Promotion (VerifiedPromotion Position Route)

private theorem stillKnown (rows : History) (c : Call) (k : Key)
    (known : rows.read k ≠ .unknown) : (step rows c).2.read k ≠ .unknown := by
  cases c with
  | read => exact known
  | reserve other =>
    change (rows.reserve other).read k ≠ .unknown
    by_cases h : k = other
    · subst other
      rw [History.read_reserve]
      cases rows.read k <;> simp
    · rwa [History.read_reserve_of_ne rows h]
  | resolve other outcome =>
    change (rows.resolve other outcome).2.read k ≠ .unknown
    by_cases h : k = other
    · subst other
      rw [History.read_resolve]
      cases h : rows.read k <;> simp_all
    · rwa [History.read_resolve_of_ne rows h]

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
  generalize List.foldl _ History.empty snapshot = rows
  clear equal
  induction suffix generalizing rows with
  | nil => exact ⟨fun _ h => h, fun h => h⟩
  | cons c rest ih =>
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
    let k := key i.call
    let (reply, next) := step rows i.call
    decide (tx.writer = pin ∧ tx.prior = rows k ∧ tx.committed = next k) &&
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
  | cons tx xs ih =>
    simp only [audit, Bool.and_eq_true, decide_eq_true_eq, matches_iff, Option.all_eq_true] at ok
    obtain ⟨⟨⟨⟨same, _, _⟩, result⟩, returned⟩, rest⟩ := ok
    obtain ⟨pins, batch⟩ := ih rest
    refine ⟨List.forall_mem_cons.mpr ⟨same, pins⟩, ?_⟩
    simp only [Transaction.calls, List.map_cons, List.foldl_cons]
    exact .next (Prod.eta _).symm (fun r hr => result.trans (returned r hr)) batch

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
  | cons c cs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at missing
    apply ih missing.2
    rw [← basic_step .postgres]
    cases c <;> simp only [key] at missing <;>
      simp [basic, initial] <;> split_ifs <;>
      simp [Function.update_of_ne missing.1, initial]

/-- Agreement extends to every key, even one absent on both sides. -/
public theorem Image.checked {image : Image} {pin : Writer} {position : Position} {calls : List Call}
    (ok : image.check pin position calls) :
    image.writer = pin ∧ image.position = position ∧ image.decode = replay calls := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1.1, ok.1.2.1, ?_⟩
  funext k
  by_cases h : k ∈ calls.map key ++ image.rows.map Prod.fst
  · exact ok.2 k h
  simp only [List.mem_append, not_or] at h
  have miss {rows : List (Key × Observation)} (m : k ∉ rows.map Prod.fst) :
      (rows.find? fun r => decide (k = r.1)) = none := by
    induction rows with
    | nil => rfl
    | cons row rows ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at m
      simp [List.find?, m.1, ih m.2]
  exact (show image.decode k = .unknown by simp [decode, miss h.2]).trans
    (absent h.1 (rows := History.empty) rfl).symm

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
  have cut : saved.authority.CanServe saved.authority.writer.epoch prior :=
    ⟨rfl, List.prefix_rfl, allowed.2.2.2⟩
  let closed := saved.close prior cut
  let target : Fencing.State (List Call) := ⟨fresh.route.epoch, prior⟩
  have eligible : closed.authority.CanPromote target :=
    ⟨lt_of_eq_of_lt allowed.1.2.symm advance, List.prefix_rfl⟩
  let installed := closed.publish target eligible
  have useNew : installed.CanUse fresh.route.epoch :=
    ⟨by change AuthorityHandoff.Admission.serving ≠ .fenced; decide, rfl⟩
  let after := {installed with authority := installed.authority.append fresh.route.epoch more}
  refine ⟨closed, after, .close saved draining _ cut, rfl, allowed.1.2.symm,
    (Relation.ReflTransGen.single (.publish closed rfl target eligible)).tail
      (.append installed _ more useNew), rfl, ?_⟩
  have appended : after.authority.writer = (⟨fresh.route.epoch, prior ++ more⟩ :
      Fencing.State (List Call)) := by
    change target.publish fresh.route.epoch (prior ++ more) = _
    simp [Fencing.State.publish, target]
  exact ⟨⟨useNew.1, congrArg Fencing.State.epoch appended.symm⟩,
    congrArg Fencing.State.epoch appended.symm, List.prefix_append prior more,
    by rw [appended]⟩

local notation "Calls" => List (Invocation Call Reply)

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
  obtain ⟨first, h⟩ := aligned_cuts a
  obtain ⟨last, k⟩ := aligned_cuts b
  simp only [aligned, decide_eq_true_eq] at a b
  refine ⟨first, last, ?_, ?_, ?_⟩
  · intro t ht hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, hj, same⟩ := List.mem_map.mp hu
    exact (right j hj).not_ge (same ▸ ((a.2.2.1 i hi).1.trans (left i hi)))
  · intro i hi
    rw [h, max_eq_right (a.2.2.1 i hi).1]
    exact left i hi
  · rw [k, ← b.1]
    exact fun i hi => (right i hi).le.trans (b.2.2.1 i hi).1

/-- A verified full copy binds the closed and restarted tables to a
single legal history. The old calls can receive delayed answers. After
protecting the successor checkpoint, every later admitted snapshot in
this history extends it and the old route remains fenced. -/
public theorem Transfer.history {before : AuthorityHandoff.State Call}
    {calls more : Calls} {boundary : Nat}
    (ok : x.check p old fresh protectedAt)
    (first : Cuts calls (x.earlier.map Transaction.invocation))
    (last : Cuts more (x.later.map Transaction.invocation))
    (distinct : (calls.map Invocation.start).Disjoint (more.map Invocation.start))
    (started : ∀ i ∈ calls, max i.start (first.point i.start) ≤ boundary)
    (later : ∀ i ∈ x.later.map Transaction.invocation, boundary ≤ last.point i.start)
    (draining : before.admission = .draining)
    (epochAtClose : old.route.epoch = before.authority.writer.epoch)
    (complete : before.authority.writer.observation = Transaction.calls x.earlier) :
    x.closed.decode = x.activated.decode ∧
    x.reopened.decode = replay (Transaction.calls x.earlier ++ Transaction.calls x.later) ∧
    InvocationHistory.Explains step History.empty (calls ++ more)
      (Transaction.calls x.earlier ++ Transaction.calls x.later) ∧
    Retains (calls ++ more) ∧
    ∃ after : AuthorityHandoff.State Call,
      Relation.ReflTransGen AuthorityHandoff.State.Step before after ∧
      after.route = some fresh.route.epoch ∧
      after.authority.protectedLog = Transaction.calls x.earlier ++ Transaction.calls x.later ∧
      ∀ future, Relation.ReflTransGen AuthorityHandoff.State.Step after future →
        ¬ future.CanUse old.route.epoch ∧
        ∀ epoch snapshot, future.CanAuthorize epoch snapshot →
          Transaction.calls x.earlier ++ Transaction.calls x.later <+: snapshot := by
  obtain ⟨_, _, expected, candidate, _⟩ := writers ok
  have advance : old.route.epoch < fresh.route.epoch := by
    rw [expected, candidate]
    exact Completion.Promotion.Request.epoch_advances p.ready.valid
  have allowed : before.CanAuthorize old.route.epoch (Transaction.calls x.earlier) :=
    ⟨⟨by rw [draining]; decide, epochAtClose⟩, epochAtClose,
      complete ▸ before.authority.covers, by rw [complete]⟩
  obtain ⟨closed, next, close, fenced, epoch, steps, serving, served⟩ :=
    switch draining allowed advance (Transaction.calls x.later)
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, prior⟩, frozen⟩, copy⟩, tail⟩, current⟩ := ok
  have same := (Image.checked copy).2.2
  rw [same] at tail
  have batch := (audited tail).2
  have len : (x.earlier.map Transaction.invocation).length = (Transaction.calls x.earlier).length :=
    (List.length_map (f := Invocation.call)).symm
  obtain ⟨_, _, _, _, _, explained, retains⟩ := Failover.history first last distinct
    (fun i hi => (le_max_left _ _).trans (started i hi)) later (audited prior).2
    allowed (.single close) fenced steps served
    (by rw [len, List.drop_left]; rfl) (by rw [len, List.take_left]; exact batch)
  have protect := AuthorityHandoff.State.Step.authorize _ _ _ served
  refine ⟨(Image.checked frozen).2.2.trans same.symm, (Image.checked current).2.2,
    explained, retains, _, (((Relation.ReflTransGen.single (.authorize _ _ _ allowed)).tail close).trans
      steps).tail protect, ?_, rfl, ?_⟩
  · change next.route = some fresh.route.epoch
    unfold AuthorityHandoff.State.route
    simp [serving, served.1.2]
  intro future continuation
  have excluded := AuthorityHandoff.State.cached_route_fenced fenced
    ((steps.tail protect).trans continuation)
  rw [epoch] at excluded
  exact ⟨excluded,
    fun _ _ auth => AuthorityHandoff.State.authorized_reply_survives served continuation auth⟩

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
