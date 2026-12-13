module

public import Hydra.Controller.ExecutorDirectory
public import Hydra.Protocol.AuthorityCall.Projection
import all Hydra.Protocol.AuthorityCall
import all Init.System.ST

/-! Optional route changes for deployments with a mutable executor directory.
The authority supplies the caller's policy after authenticating the caller. -/

namespace Hydra.Protocol.ExecutorRegistration

open Hydra.Controller.ExecutorDirectory
open AuthorityCall (Projected projected_iff network delivered_at Value)

/-- The caller retains the observed revision across connection cuts. -/
public structure Request (Route : Type) where
  /-- The reservation history and activation to which this change belongs. -/
  identity : Identity
  /-- The evaluation or realization route to change. -/
  role : Role
  /-- The revision observed for this role, even when the route was absent. -/
  expected : Nat
  /-- Register or replace the route, drain it, or withdraw it. -/
  change : Change Route

variable {Route : Type} (allowed : Request Route → Bool)

/-- Only an allowed request reaches the trusted provider. An IO error leaves
the outcome unknown to the caller. -/
public def submit (provider : Provider Route) (q : Request Route) : IO Bool :=
  if allowed q then provider.update q.identity q.role q.expected q.change else pure false

/-- One logical comparison at the directory. -/
@[expose] public def perform (s : Snapshot Route) (q : Request Route) : Bool × Snapshot Route :=
  if allowed q then s.update q.identity q.role q.expected q.change else (false, s)

variable {allowed} {s t : Snapshot Route} {q : Request Route}

/-- Success records the exact authorized comparison in the intended directory. -/
public theorem applied_iff :
    perform allowed s q = (true, t) ↔ allowed q = true ∧ s.identity = q.identity ∧
      s.apply q.role q.expected q.change = some t := by
  by_cases auth : allowed q = true
  · by_cases scope : s.identity = q.identity
    · cases step : s.apply q.role q.expected q.change <;>
        simp [perform, Snapshot.update, auth, scope, step]
    · simp [perform, Snapshot.update, auth, scope]
  · simp [perform, auth]

/-- At a fixed snapshot, exactly these changes have a completed exchange
whose caller sees success. Drain and withdrawal also require an entry. -/
public theorem projected_success_iff (old : Value (Request Route) Bool) :
    Projected (fun req reply => (perform allowed s req).1 = reply) q old
      [.request q, .response true] ↔
    allowed q = true ∧ s.identity = q.identity ∧
      s.revision q.role = q.expected ∧
        (match q.change with | .register .. => True | _ => (s.lookup q.role).isSome = true) := by
  rw [projected_iff]
  have possible := s.apply_some_iff q.role q.expected q.change
  constructor
  · rintro ⟨reply, trace⟩
    obtain ⟨same, ok⟩ := RequestReply.accepted_trace trace
    cases same
    obtain ⟨auth, scope, step⟩ := applied_iff.mp
      (show perform allowed s q = (true, (perform allowed s q).2) by rw [← ok])
    exact ⟨auth, scope, possible.mp ⟨_, step⟩⟩
  · rintro ⟨auth, scope, ok⟩
    obtain ⟨t, step⟩ := possible.mpr ok
    exact ⟨true, RequestReply.response_trace
      (congrArg Prod.fst (applied_iff.mpr ⟨auth, scope, step⟩))⟩

/-- For a provider whose answer agrees with the comparison at this snapshot,
each observed result of the checked IO call has a synchronous explanation.
Authorization failure needs no provider observation. -/
public theorem submit_projected (old : Value (Request Route) Bool)
    {provider : Provider Route} {start finish : ST.Internal.Void IO.RealWorld} {reply : Bool}
    (returned : submit allowed provider q start = .ok reply finish)
    (providerOk : allowed q = true →
      provider.update q.identity q.role q.expected q.change start = .ok reply finish →
      (s.update q.identity q.role q.expected q.change).1 = reply) :
    Projected (fun req r => (perform allowed s req).1 = r) q old
      [.request q, .response reply] := by
  apply projected_iff.mpr
  refine ⟨reply, RequestReply.response_trace ?_⟩
  unfold submit at returned
  unfold perform
  split at returned
  · rename_i ok
    rw [ite_eq_left ok]
    exact providerOk ok returned
  · rename_i no
    rw [ite_eq_right no]
    change EST.Out.ok (ε := IO.Error) false start = EST.Out.ok reply finish at returned
    cases returned
    rfl

/-- A replacement serves the same history and activation, and retains at
least the revision of the role in this call. This condition alone does
not guarantee the route is consistent across equal revisions. -/
@[expose] public def Advance (q : Request Route) (s t : Snapshot Route) : Prop :=
  s.identity = t.identity ∧ s.revision q.role ≤ t.revision q.role

private theorem stale (s : Snapshot Route) (later : q.expected < s.revision q.role) :
    perform allowed s q = (false, s) := by
  simp [perform, Snapshot.update, s.apply_stale q.role q.expected q.change (Nat.ne_of_gt later)]

/-- After a successful change and lost reply, every delivered exact retry
reports failure, even through repeated cuts and controller replacements.
The caller cannot infer the first attempt failed from this answer. -/
public theorem retry_after_commit {last : Snapshot Route} {events} {reply : Bool}
    (committed : perform allowed s q = (true, t))
    (retry : (network (perform allowed) q (Advance q)).MTr (t, .uncertain)
      events (last, .answered reply)) :
    reply = false ∧ q.expected < last.revision q.role := by
  obtain ⟨prior, reach, result⟩ := delivered_at retry (.inr rfl)
  have later : q.expected < prior.revision q.role := by
    clear result
    induction reach with
    | refl => exact (Snapshot.revision_apply (applied_iff.mp committed).2.2).2 ▸ Nat.lt_succ_self _
    | tail _ step ih =>
      rcases step with eq | advance
      · rw [stale _ ih] at eq
        exact eq ▸ ih
      · exact Nat.lt_of_lt_of_le ih advance.2
  rw [stale _ later] at result
  cases result
  exact ⟨rfl, later⟩

/-- Two snapshots can store entries in different orders and agree on all
directory observations, including revisions of withdrawn roles. -/
public def Agrees (s t : Snapshot Route) : Prop :=
  s.identity = t.identity ∧ ∀ role,
    s.revision role = t.revision role ∧ s.lookup role = t.lookup role

/-- Adapter obligation for a completed comparison. The two snapshots flank
this operation in its serialization order. Neither is an arbitrary later
read. Agreement on a reply alone says nothing about the stored routes. -/
public def AtomicAt (provider : Provider Route) (q : Request Route)
    (start finish : ST.Internal.Void IO.RealWorld) (s t : Snapshot Route) : Prop :=
  ∀ reply, provider.update q.identity q.role q.expected q.change start = .ok reply finish →
    let result := s.update q.identity q.role q.expected q.change
    result.1 = reply ∧ Agrees result.2 t

variable {provider : Provider Route} {start finish : ST.Internal.Void IO.RealWorld}

/-- A provider can discharge the comparison obligation by checking only
the requested row and showing that it changed no other role. -/
public theorem AtomicAt.of_role
    (checked : ∀ reply, provider.update q.identity q.role q.expected q.change start = .ok reply finish →
      (reply = true ↔ s.identity = q.identity ∧ s.revision q.role = q.expected ∧
        (q.change.next (s.lookup q.role)).isSome = true) ∧
      (if reply then t.identity = s.identity ∧ t.revision q.role = q.expected + 1 ∧
        q.change.next (s.lookup q.role) = some (t.lookup q.role) ∧
        ∀ r, q.role ≠ r → t.lookup r = s.lookup r ∧ t.revision r = s.revision r
      else Agrees s t)) :
    AtomicAt provider q start finish s t := by
  intro reply returned
  obtain ⟨decision, effect⟩ := checked reply returned
  have possible : reply = true ↔ s.identity = q.identity ∧
      ∃ next, s.apply q.role q.expected q.change = some next := by
    rw [decision, Snapshot.apply_some_iff]
    cases q.change <;> cases s.lookup q.role <;> simp [Change.next]
  dsimp only
  unfold Snapshot.update
  cases reply with
  | false =>
    have same : Agrees s t := effect
    split
    · rename_i scope
      split
      · rename_i next step
        exact Bool.false_ne_true (possible.mpr ⟨scope, next, step⟩) |>.elim
      · exact ⟨rfl, same⟩
    · exact ⟨rfl, same⟩
  | true =>
    obtain ⟨scope, next, step⟩ := possible.mp rfl
    rw [ite_eq_left scope, step]
    simp only [↓reduceIte] at effect
    obtain ⟨id, rev, row, others⟩ := effect
    obtain ⟨origin, changed, preserved⟩ := Snapshot.lookup_apply step
    refine ⟨rfl, origin.trans id.symm, fun r => ?_⟩
    by_cases h : q.role = r
    · subst r
      exact ⟨(Snapshot.revision_apply step).2.trans rev.symm, Option.some.inj (changed.symm.trans row)⟩
    · exact ⟨(preserved r h).2.trans (others r h).2.symm, (preserved r h).1.trans (others r h).1.symm⟩

private theorem successful_call
    (returned : submit allowed provider q start = .ok true finish)
    (atomic : AtomicAt provider q start finish s t) :
    ∃ next, perform allowed s q = (true, next) ∧ Agrees next t := by
  unfold submit at returned
  split at returned
  · rename_i ok
    obtain ⟨answer, same⟩ := atomic true returned
    exact ⟨_, by simp [perform, ok, ← answer], same⟩
  · change EST.Out.ok (ε := IO.Error) false start = EST.Out.ok true finish at returned
    cases returned

/-- A successful submission consumes the requested revision, installs exactly
the requested change and preserves the other roles at this comparison. -/
public theorem submit_effect
    (returned : submit allowed provider q start = .ok true finish)
    (atomic : AtomicAt provider q start finish s t) :
    allowed q = true ∧ s.identity = q.identity ∧ t.identity = s.identity ∧
      s.revision q.role = q.expected ∧ t.revision q.role = q.expected + 1 ∧
      q.change.next (s.lookup q.role) = some (t.lookup q.role) ∧
      ∀ r, q.role ≠ r → t.lookup r = s.lookup r ∧ t.revision r = s.revision r := by
  obtain ⟨_, applied, id, same⟩ := successful_call returned atomic
  obtain ⟨auth, scope, step⟩ := applied_iff.mp applied
  obtain ⟨current, later⟩ := Snapshot.revision_apply step
  obtain ⟨origin, next, others⟩ := Snapshot.lookup_apply step
  refine ⟨auth, scope, id.symm.trans origin, current, (same _).1.symm.trans later,
    next.trans (congrArg some (same _).2), ?_⟩
  intro r different
  exact ⟨(same r).2.symm.trans (others r different).1, (same r).1.symm.trans (others r different).2⟩

/-- For this role alone, an observation agrees with the successful change
at its revision or has a later revision exactly when it advances the role's
post-comparison observation. This does not identify the serving history. -/
public theorem readback_iff (seen : Snapshot Route)
    (returned : submit allowed provider q start = .ok true finish)
    (atomic : AtomicAt provider q start finish s t) :
    (t.observation q.role).Advances (seen.observation q.role) ↔
    seen.identity = q.identity ∧
      ((seen.revision q.role = q.expected + 1 ∧
        q.change.next (s.lookup q.role) = some (seen.lookup q.role)) ∨
       q.expected + 1 < seen.revision q.role) := by
  obtain ⟨_, scope, id, _, rev, row, _⟩ := submit_effect returned atomic
  simp only [Observation.Advances, Snapshot.observation, id, scope, rev, row, Option.some.injEq]
  exact and_congr eq_comm (or_congr (and_congr Iff.rfl eq_comm) Iff.rfl)

/-- If a successful read comes from the same serialized history, it sees
the requested change or a strictly later revision of this role. Intervening
work on other roles cannot explain a different route at that revision. -/
public theorem submit_read {reader : Provider Route} {a b : ST.Internal.Void IO.RealWorld}
    {seen : Snapshot Route} (returned : submit allowed provider q start = .ok true finish)
    (atomic : AtomicAt provider q start finish s t)
    (read : reader.read a = .ok seen b)
    (history : ∀ view, reader.read a = .ok view b →
      ∃ final, Relation.ReflTransGen (fun x y : Snapshot Route =>
        ∃ role revision change, x.apply role revision change = some y) t final ∧ Agrees final view) :
    seen.identity = q.identity ∧
      ((seen.revision q.role = q.expected + 1 ∧
        q.change.next (s.lookup q.role) = some (seen.lookup q.role)) ∨
       q.expected + 1 < seen.revision q.role) := by
  obtain ⟨final, chain, same⟩ := history seen read
  rw [← same.1, ← (same.2 q.role).1, ← (same.2 q.role).2]
  exact (readback_iff final returned atomic).mp (Snapshot.advances chain q.role)

/-- The same caller observations for any internal history ending in a
negative answer to the exact retry. -/
public def Retried (allowed : Request Route → Bool) (q : Request Route)
    (before after : Snapshot Route) : Prop :=
  ∃ events, (network (perform allowed) q (Advance q)).MTr
      (before, .ready) events (after, .answered false) ∧
    events.filterMap id = [.call q, .cut q, .call q, .response q false]

/-- The first successful server result is lost. The second submission,
possibly to another provider, reports failure and leaves all roles intact.
This gives a network trace explaining those caller observations. -/
public theorem submit_retry {other : Provider Route} {retryStart retryFinish : ST.Internal.Void IO.RealWorld}
    {recovered last : Snapshot Route} {reply : Bool}
    (first : submit allowed provider q start = .ok true finish)
    (committed : AtomicAt provider q start finish s t)
    (covered : Advance q t recovered)
    (second : submit allowed other q retryStart = .ok reply retryFinish)
    (repeated : AtomicAt other q retryStart retryFinish recovered last) :
    reply = false ∧ Agrees recovered last ∧ Retried allowed q s recovered := by
  obtain ⟨next, applied, eq, same⟩ := successful_call first committed
  obtain ⟨auth, _, step⟩ := applied_iff.mp applied
  have moved : Advance q next recovered :=
    ⟨eq.trans covered.1, (same _).1.trans_le covered.2⟩
  have later : q.expected < recovered.revision q.role :=
    Nat.lt_of_lt_of_le (by rw [(Snapshot.revision_apply step).2]; exact Nat.lt_succ_self _) moved.2
  have refused := stale (allowed := allowed) recovered later
  obtain ⟨labels, visible, run⟩ := AuthorityCall.recovered_reply_trace
    s next recovered true false applied moved refused
  unfold submit at second
  rw [ite_eq_left auth] at second
  have result := repeated reply second
  unfold perform at refused
  rw [ite_eq_left auth] at refused
  dsimp only at result
  rw [refused] at result
  exact ⟨result.1.symm, result.2, labels, run, visible⟩

/-- The negative retry cannot distinguish a drain applied before the cut
from a cut before application and a competing withdrawal. Both histories
consume the same revision. Only the first retains the route. -/
public theorem drain_ambiguous (s : Snapshot Route) (role : Role) {entry : Entry Route}
    (present : s.lookup role = some entry)
    (drain : allowed ⟨s.identity, role, s.revision role, .drain⟩ = true)
    (withdraw : allowed ⟨s.identity, role, s.revision role, .withdraw⟩ = true) :
    let q : Request Route := ⟨s.identity, role, s.revision role, .drain⟩
    ∃ a b, perform allowed s q = (true, a) ∧
      perform allowed s {q with change := .withdraw} = (true, b) ∧
      a.revision role = b.revision role ∧
      a.lookup role = some {entry with draining := true} ∧ b.lookup role = none ∧
      Retried allowed q s a ∧ Retried allowed q s b := by
  intro q
  have can (c : Change Route) : ∃ t, s.apply role (s.revision role) c = some t := by
    apply (s.apply_some_iff ..).mpr
    exact ⟨rfl, by cases c <;> simp [present]⟩
  obtain ⟨a, ha⟩ := can .drain
  obtain ⟨b, hb⟩ := can .withdraw
  have first : perform allowed s q = (true, a) := applied_iff.mpr ⟨drain, rfl, ha⟩
  have ra := (Snapshot.revision_apply ha).2
  have rb := (Snapshot.revision_apply hb).2
  obtain ⟨_, la, _⟩ := Snapshot.lookup_apply ha
  obtain ⟨id, lb, _⟩ := Snapshot.lookup_apply hb
  simp [Change.next, present] at la lb
  refine ⟨a, b, first, applied_iff.mpr ⟨withdraw, rfl, hb⟩, ra.trans rb.symm, la.symm, lb.symm, ?_, ?_⟩
  · have refused := stale (allowed := allowed) (q := q) a (by simp [q, ra])
    have same : Advance q a a := ⟨rfl, le_rfl⟩
    obtain ⟨events, visible, run⟩ := AuthorityCall.recovered_reply_trace s a a true false first same refused
    exact ⟨events, run, visible⟩
  · have refused := stale (allowed := allowed) (q := q) b (by simp [q, rb])
    have advanced : Advance q s b := ⟨id.symm, by simp [q, rb]⟩
    exact ⟨_, .stepL (.send s) (.stepL (.cutBefore s) (.stepL (.disconnected advanced)
      (.stepL (.retry b) (.stepL (.apply refused)
      (.stepL (.deliver b false ⟨b, b, refused⟩) .refl))))), rfl⟩

end Hydra.Protocol.ExecutorRegistration
