module

public import HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraDirectoryApi.ExecutorDirectory
public import HydraSemantics.FencedCell
public import Mathlib.Logic.Relation
public import HydraSessions.AuthorityCall.Projection
import all HydraSessions.AuthorityCall
import all HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraFoundationProof.WP

namespace Hydra.Controller.ExecutorDirectory

open Hydra.Semantics

/-- Accepted changes for a fixed role never decrease its revision, embedding into `FencedHom`. -/
@[expose] public def Snapshot.revisionHom (Route : Type) (role : Role) :
    FencedCell.FencedHom (Snapshot Route) where
  epoch s := s.revision role
  step x y := ∃ changed revision change, x.apply changed revision change = some y
  mono := by
    rintro x y ⟨changed, _, _, accepted⟩
    by_cases h : changed = role
    · subst changed; obtain ⟨old, new⟩ := Snapshot.revision_apply accepted
      rw [old, new]; exact Nat.le_succ _
    · rw [((Snapshot.lookup_apply accepted).2.2 role h).2]

/-- Every finite history preserves or advances the revision of each role. -/
public theorem Snapshot.revision_le_of_steps {Route : Type} {s t : Snapshot Route}
    (history : Relation.ReflTransGen (fun x y : Snapshot Route =>
      ∃ role revision change, x.apply role revision change = some y) s t) (role : Role) :
    s.revision role ≤ t.revision role :=
  (Snapshot.revisionHom Route role).epoch_le_of_steps history

/-- Any revision strictly older than an observed state stays stale through all later updates. -/
public theorem Snapshot.apply_stale_after_steps {Route : Type} {s t : Snapshot Route}
    (history : Relation.ReflTransGen (fun x y : Snapshot Route =>
      ∃ role revision change, x.apply role revision change = some y) s t)
    {role : Role} {stale : Nat} (older : stale < s.revision role) (change : Change Route) :
    t.apply role stale change = none :=
  t.apply_stale role stale change (Nat.ne_of_gt ((Snapshot.revisionHom Route role).lt_of_handoff older history))

/-- Every serialized history of accepted changes satisfies the observation
law for each role separately. Changes to other roles can be interleaved. -/
public theorem Snapshot.advances {Route : Type} {s t : Snapshot Route}
    (history : Relation.ReflTransGen (fun x y : Snapshot Route =>
      ∃ role revision change, x.apply role revision change = some y) s t) (role : Role) :
    (s.observation role).Advances (t.observation role) := by
  induction history with
  | refl => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | tail _ step ih =>
    obtain ⟨changed, _, _, accepted⟩ := step
    obtain ⟨origin, _, other⟩ := Snapshot.lookup_apply accepted
    refine ih.trans ⟨origin.symm, ?_⟩
    by_cases h : changed = role
    · subst changed; obtain ⟨old, new⟩ := Snapshot.revision_apply accepted
      exact .inr (by simp [Snapshot.observation, old, new])
    · exact .inl ⟨(other role h).2, (other role h).1⟩

end Hydra.Controller.ExecutorDirectory

namespace Hydra.Protocol.ExecutorRegistration

open Hydra.Controller.ExecutorDirectory
open AuthorityCall (Projected projected_iff network delivered_at Value)
open Hydra.WP Std.WP

variable {Route : Type} {allowed : Request Route → Bool} {s t : Snapshot Route} {q : Request Route}

/-- For a provider whose answer agrees with the comparison at this snapshot,
each observed result of the checked IO call has a synchronous explanation.
Authorization failure needs no provider observation. -/
public theorem submit_projected (old : Value (Request Route) Bool)
    {provider : Provider Route} {start finish : World} {reply : Bool}
    (returned : submit allowed provider q start = .ok reply finish)
    (providerOk : allowed q = true →
      provider.update q.identity q.role q.expected q.change start = .ok reply finish →
      (s.update q.identity q.role q.expected q.change).1 = reply) :
    Projected (fun req r => (perform allowed s req).1 = r) q old
      [.request q, .response reply] := by
  apply projected_iff.mpr
  refine ⟨reply, RequestReply.response_trace ?_⟩
  unfold submit at returned; unfold perform
  split at returned
  · rename_i ok; rw [ite_eq_left ok]; exact providerOk ok returned
  · rename_i no; rw [ite_eq_right no]; exact Triple.of_ok returned (Triple.pure false fun _ _ h _ => h)

/-- Adapter obligation for a completed comparison. The two snapshots flank
this operation in its serialization order. Neither is an arbitrary later
read. Agreement on a reply alone says nothing about the stored routes. -/
@[expose] public def AtomicAt (provider : Provider Route) (q : Request Route)
    (start finish : World) (s t : Snapshot Route) : Prop :=
  ∀ reply, provider.update q.identity q.role q.expected q.change start = .ok reply finish →
    let result := s.update q.identity q.role q.expected q.change
    result.1 = reply ∧ Agrees result.2 t

variable {provider : Provider Route} {start finish : World}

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
  dsimp only; unfold Snapshot.update
  cases reply with
  | false =>
    split
    · next scope =>
      split
      · next next step => exact (Bool.false_ne_true (possible.mpr ⟨scope, next, step⟩)).elim
      · exact ⟨rfl, effect⟩
    · exact ⟨rfl, effect⟩
  | true =>
    obtain ⟨scope, next, step⟩ := possible.mp rfl
    rw [ite_eq_left scope, step]
    obtain ⟨id, rev, row, others⟩ := by simpa using effect
    obtain ⟨origin, changed, preserved⟩ := Snapshot.lookup_apply step
    refine ⟨rfl, origin.trans id.symm, fun r => ?_⟩
    by_cases h : q.role = r
    · subst r; exact ⟨(Snapshot.revision_apply step).2.trans rev.symm, Option.some.inj (changed.symm.trans row)⟩
    · exact ⟨(preserved r h).2.trans (others r h).2.symm, (preserved r h).1.trans (others r h).1.symm⟩

private theorem successful_call
    (returned : submit allowed provider q start = .ok true finish)
    (atomic : AtomicAt provider q start finish s t) :
    ∃ next, perform allowed s q = (true, next) ∧ Agrees next t := by
  unfold submit at returned
  split at returned
  · next ok => obtain ⟨answer, same⟩ := atomic true returned; exact ⟨_, by simp [perform, ok, ← answer], same⟩
  · exact Triple.of_ok returned (Triple.pure false fun _ _ h _ => by cases h)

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
  obtain ⟨auth, scope, step⟩ := (applied_iff allowed).mp applied
  obtain ⟨current, later⟩ := Snapshot.revision_apply step
  obtain ⟨origin, next, others⟩ := Snapshot.lookup_apply step
  exact ⟨auth, scope, id.symm.trans origin, current, (same _).1.symm.trans later,
    next.trans (congrArg some (same _).2),
    fun r different => ⟨(same r).2.symm.trans (others r different).1, (same r).1.symm.trans (others r different).2⟩⟩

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
public theorem submit_read {reader : Provider Route} {a b : World}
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

/-- The first successful server result is lost. The second submission,
possibly to another provider, reports failure and leaves all roles intact.
This gives a network trace explaining those caller observations. -/
public theorem submit_retry {other : Provider Route} {retryStart retryFinish : World}
    {recovered last : Snapshot Route} {reply : Bool}
    (first : submit allowed provider q start = .ok true finish)
    (committed : AtomicAt provider q start finish s t)
    (covered : Advance q t recovered)
    (second : submit allowed other q retryStart = .ok reply retryFinish)
    (repeated : AtomicAt other q retryStart retryFinish recovered last) :
    reply = false ∧ Agrees recovered last ∧ Retried allowed q s recovered := by
  obtain ⟨next, applied, eq, same⟩ := successful_call first committed
  obtain ⟨auth, _, step⟩ := (applied_iff allowed).mp applied
  have moved : Advance q next recovered := ⟨eq.trans covered.1, (same _).1.trans_le covered.2⟩
  have later : q.expected < recovered.revision q.role :=
    Nat.lt_of_lt_of_le (by rw [(Snapshot.revision_apply step).2]; exact Nat.lt_succ_self _) moved.2
  have refused := stale (allowed := allowed) recovered later
  obtain ⟨labels, visible, run⟩ := AuthorityCall.recovered_reply_trace
    s next recovered true false applied moved refused
  unfold submit at second; rw [ite_eq_left auth] at second
  have result := repeated reply second
  unfold perform at refused; rw [ite_eq_left auth] at refused
  dsimp only at result; rw [refused] at result
  exact ⟨result.1.symm, result.2, labels, run, visible⟩

end Hydra.Protocol.ExecutorRegistration