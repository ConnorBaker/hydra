module

public import HydraCompletionLaws.Execution.Persistence
public import HydraCompletionLaws.PromotionRefinement
import all HydraCompletionLaws.Execution.Persistence
import all HydraAuthorityLaws.Execution.InvocationHistory
import all HydraCompletionApi.Completion
import all HydraAuthorityLaws.AuthorityHandoff
import all HydraAuthority.AuthorityPromotion

/-!
# Reconstructing a completion history across a database handoff

Logical snapshots include authoritative reads as well as mutations. They
need not coincide with physical WAL entries. A deployment supplies their
interpretation, the single-writer fence and evidence for the calls on
each side of the protected boundary.
-/

namespace Hydra.Persistence.Failover

open Completion Completion.Promotion ConcurrentGrants Sql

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
  obtain ⟨next, step, route, retained, applied⟩ :=
    p.denotesPublish closed journal fenced same cut coverage
  have serving : next.admission = .serving ∧
      p.ready.request.candidate.epoch = next.authority.writer.epoch := by
    unfold AuthorityHandoff.State.route at route
    split at route
    · exact ⟨by assumption, (Option.some.inj route).symm⟩
    · contradiction
  have excluded := AuthorityHandoff.State.cached_route_fenced fenced (.single step)
  rw [same] at excluded
  refine ⟨next, step, route, ?_, excluded⟩
  rw [← applied]
  exact ⟨⟨by simp [serving.1], serving.2⟩, serving.2, next.authority.covers, List.prefix_rfl⟩

/-- Replay just the logical transactions in a served snapshot. -/
public def replay (snapshot : List Call) : History :=
  snapshot.foldl (fun s c => (step s c).2) History.empty

local notation "Calls" => List (Invocation Call Reply)

/-- The replacement has applied a snapshot that extends the authorized
one. Every additional entry, including any copied but previously
unanswered commit, must come from the second cohort's invocations.
Calls are grouped by effect, so an old reply can arrive after a new one. -/
public theorem history
    {before closed after : AuthorityHandoff.State Call} {old fresh : Nat} {snapshot : List Call}
    {calls order more suffix : Calls} {prior final : History} {boundary : Nat}
    (first : Cuts calls order) (last : Cuts more suffix)
    (distinct : (calls.map Invocation.start).Disjoint (more.map Invocation.start))
    (started : ∀ i ∈ calls, i.start ≤ boundary)
    (later : ∀ j ∈ suffix, boundary ≤ last.point j.start)
    (original : Batches (basic .postgres) History.empty order prior)
    (allowed : before.CanAuthorize old (order.map Invocation.call))
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step
      (before.authorize old _ allowed) closed)
    (fenced : closed.admission = .fenced)
    (transfer : Relation.ReflTransGen AuthorityHandoff.State.Step closed after)
    (served : after.CanAuthorize fresh snapshot)
    (accounted : suffix.map Invocation.call = snapshot.drop order.length)
    (recovered : Batches (basic .postgres) (replay (snapshot.take order.length)) suffix final) :
    old < fresh ∧ ¬ after.CanUse old ∧ order.map Invocation.call <+: snapshot ∧
      prior = replay (snapshot.take order.length) ∧ final = replay snapshot ∧
      InvocationHistory.Explains step History.empty (calls ++ more) snapshot ∧
      Retains (calls ++ more) := by
  have kept := AuthorityHandoff.State.authorized_reply_survives allowed (drain.trans transfer) served
  have excluded := AuthorityHandoff.State.cached_route_fenced fenced transfer
  have older := (AuthorityPromotion.State.preserves_of_steps (AuthorityHandoff.State.refines drain)).1
  have advance : closed.authority.writer.epoch < fresh := by
    refine Nat.lt_of_le_of_ne ?_ fun eq => excluded (eq.symm ▸ served.1)
    exact (AuthorityPromotion.State.preserves_of_steps
      (AuthorityHandoff.State.refines transfer)).1.trans_eq served.1.2.symm
  have lt := Nat.lt_of_le_of_lt (allowed.1.2.trans_le older) advance
  refine ⟨lt, fun stale => lt.ne (stale.2.trans served.1.2.symm), kept, ?_⟩
  obtain ⟨rest, rfl⟩ := kept
  rw [← List.length_map (f := Invocation.call) (as := order), List.drop_left] at accounted
  rw [← List.length_map (f := Invocation.call) (as := order), List.take_left] at recovered ⊢
  obtain ⟨earlier, _, eq⟩ := basic_history .postgres first original
  rw [basic_step] at recovered
  obtain ⟨answers, result⟩ := batches_agree recovered
  have extra : InvocationHistory.Explains step (replay (order.map Invocation.call)) more rest :=
    ⟨suffix, last.schedule, answers, accounted⟩
  have combined := earlier.append extra distinct (by
    intro i hi j hj r hr
    have included := last.schedule.occurrences.2.2 j hj (by simp [show j.reply = some r from hr])
    exact (started i hi).trans ((later j included).trans (last.observed j included r hr)))
  refine ⟨by simpa [replay, List.foldl_map] using eq, ?_, combined, retains_of_explains combined⟩
  rw [← accounted]
  simpa [replay, List.foldl_map] using result

private theorem retain {s : History} {k : Key} {d : Outcome}
    (seen : (k, d) ∈ s.decisions) (rest : Calls) :
    (k, d) ∈ (rest.foldl (fun rows i => (step rows i.call).2) s).decisions := by
  induction rest generalizing s with
  | nil => exact seen
  | cons i rest ih => exact ih (preserves s i.call seen)

private theorem exposed {s : History} {i : Invocation Call Reply} {time : Nat}
    {answer : Reply} {k : Key} {d : Outcome} {order : Calls}
    (agrees : Agrees step s order) (member : i ∈ order)
    (response : i.reply = some (time, answer)) (seen : Exposes i.call answer k d) :
    (k, d) ∈ (order.foldl (fun rows j => (step rows j.call).2) s).decisions := by
  induction order generalizing s with
  | nil => contradiction
  | cons j rest ih =>
    obtain ⟨head, tail⟩ := agrees
    rcases List.mem_cons.mp member with rfl | later
    · exact retain (established _ seen (head (time, answer) response)) rest
    · exact ih tail later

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
  have member := schedule.occurrences.2.2 i called (by simp [received])
  have fixed : rows.read k = .terminal d := by
    rw [recovered, replay, List.foldl_map]
    exact exposed agrees member received seen
  refine ⟨fixed, fun proposed => ?_⟩
  rw [basic_step]
  simp [step, History.resolve, fixed, Prod.map]

/-- If the interruption left the reservation pending instead, a retry
can be the first commit. An absent generation still requires reservation. -/
public theorem retry_pending {rows : History} {k : Key} (pending : rows.read k = .pending)
    (proposed : Outcome) :
    basic .postgres rows (.resolve k proposed) =
      (.resolved .committed, Function.update rows k (.terminal proposed)) := by
  rw [basic_step]
  simp [step, History.resolve, pending]

end Hydra.Persistence.Failover
