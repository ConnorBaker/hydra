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

end Hydra.Protocol.ExecutorRegistration