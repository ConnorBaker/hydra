module

public import HydraDirectoryApi.ExecutorDirectory
public import HydraSessions.AuthorityCall.Projection
import all HydraSessions.AuthorityCall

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
public theorem projected_success_iff (old : Value (Request Route) (fun _ => Bool)) :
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
    obtain ⟨auth, scope, step⟩ := (applied_iff allowed).mp
      (show perform allowed s q = (true, (perform allowed s q).2) by rw [← ok])
    exact ⟨auth, scope, possible.mp ⟨_, step⟩⟩
  · rintro ⟨auth, scope, ok⟩
    obtain ⟨t, step⟩ := possible.mpr ok
    exact ⟨true, RequestReply.response_trace
      (congrArg Prod.fst ((applied_iff allowed).mpr ⟨auth, scope, step⟩))⟩

/-- A replacement serves the same history and activation, and retains at
least the revision of the role in this call. This condition alone does
not guarantee the route is consistent across equal revisions. -/
@[expose] public def Advance (q : Request Route) (s t : Snapshot Route) : Prop :=
  s.identity = t.identity ∧ s.revision q.role ≤ t.revision q.role

public theorem stale (s : Snapshot Route) (later : q.expected < s.revision q.role) :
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
    | refl => exact (Snapshot.revision_apply ((applied_iff allowed).mp committed).2.2).2 ▸ Nat.lt_succ_self _
    | tail _ step ih =>
      rcases step with eq | advance
      · rw [stale allowed _ ih] at eq
        exact eq ▸ ih
      · exact Nat.lt_of_lt_of_le ih advance.2
  rw [stale allowed _ later] at result
  cases result
  exact ⟨rfl, later⟩

/-- Two snapshots can store entries in different orders and agree on all
directory observations, including revisions of withdrawn roles. -/
public def Agrees (s t : Snapshot Route) : Prop :=
  s.identity = t.identity ∧ ∀ role,
    s.revision role = t.revision role ∧ s.lookup role = t.lookup role

/-- The same caller observations for any internal history ending in a
negative answer to the exact retry. -/
@[expose] public def Retried (allowed : Request Route → Bool) (q : Request Route)
    (before after : Snapshot Route) : Prop :=
  ∃ events, (network (perform allowed) q (Advance q)).MTr
      (before, .ready) events (after, .answered false) ∧
    events.filterMap id = [.call q, .cut q, .call q, .response q false]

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
  have first : perform allowed s q = (true, a) := (applied_iff allowed).mpr ⟨drain, rfl, ha⟩
  have ra := (Snapshot.revision_apply ha).2
  have rb := (Snapshot.revision_apply hb).2
  obtain ⟨_, la, _⟩ := Snapshot.lookup_apply ha
  obtain ⟨id, lb, _⟩ := Snapshot.lookup_apply hb
  simp [Change.next, present] at la lb
  refine ⟨a, b, first, (applied_iff allowed).mpr ⟨withdraw, rfl, hb⟩, ra.trans rb.symm, la.symm, lb.symm, ?_, ?_⟩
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
