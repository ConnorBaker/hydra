module

public import Hydra.Controller.ExecutorDirectory
public import Hydra.Protocol.AuthorityCall.Projection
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

end Hydra.Protocol.ExecutorRegistration
