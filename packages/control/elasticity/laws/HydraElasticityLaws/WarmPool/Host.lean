module

public import HydraElasticity.WarmPool.Host
public import HydraElasticity.WarmPool
import all HydraElasticity.WarmPool
public import HydraDirectoryApi.ExecutorDirectory
import all HydraElasticity.WarmPool.Host
import HydraFoundationProof.WP

namespace Hydra.Controller.WarmPool.Host

open Hydra.Agent (WorkerInstance)
open Hydra.WP Std.WP

open ExecutorDirectory (Address Entry Identity)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {o : Owner} {s t : Token} {result : Decision}

section
set_option experimental.vcgen true

private theorem eioBindOk {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {u v : Token} (ok : (x >>= f) u = .ok b v) :
    ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
  apply Triple.of_ok ok
  vcgen
  subst_vars
  rename_i a w hx _ _ hf
  exact ⟨a, w, hx, hf⟩

private theorem eioPureEq {ε α : Type} {a b : α} {u v : Token}
    (ok : (pure a : EIO ε α) u = .ok b v) : a = b ∧ u = v :=
  Triple.of_ok ok (Triple.pure a fun _ hu ha ht => ⟨ha, hu.symm.trans ht⟩)

private theorem checked {b : Bool} {msg : String}
    (h : check b msg s = .ok () t) : b = true ∧ s = t := by
  apply Triple.of_ok h
  unfold check
  vcgen
  all_goals subst_vars
  all_goals try grind

end

private theorem updated {rev change}
    (h : update o rev change s = .ok () t) :
    o.directory.update o.id (.realization o.who) rev change s = .ok true t := by
  unfold update at h
  obtain ⟨b, u, wrote, h⟩ := eioBindOk h
  obtain ⟨rfl, rfl⟩ := checked h
  exact wrote

/-- A missing registration needs no edit. An already draining registration
needs only withdrawal at its original revision. -/
public def Withdrawal (o : Owner) (rev : Nat) (entry : Option (Entry Address))
    (s t : Token) : Prop :=
  let write := o.directory.update o.id (.realization o.who)
  match entry with
  | none => s = t
  | some e => if e.draining then write rev .withdraw s = .ok true t
    else ∃ u, write rev .drain s = .ok true u ∧ write (rev + 1) .withdraw u = .ok true t

private theorem withdrawn {rev entry}
    (h : withdraw o rev entry s = .ok () t) : Withdrawal o rev entry s t := by
  unfold withdraw at h
  cases entry with
  | none => exact (eioPureEq h).2
  | some e =>
    cases d : e.draining <;> simp only [Withdrawal, d, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · obtain ⟨_, u, drain, h⟩ := eioBindOk h
      exact ⟨u, updated drain, updated h⟩
    · exact updated h

/-- From the successful idle comparison through the second readiness check.
The observed generation is never taken from a later read. -/
public def Closed (o : Owner) (live : WorkerInstance) (rev : Nat)
    (entry : Option (Entry Address)) (generation : Nat) (s t : Token) : Prop :=
  ∃ a b c p d routes e,
    o.ledger.closeIdle o.who generation s = .ok true a ∧ Withdrawal o rev entry a b ∧
    o.ledger.observe o.who b = .ok ⟨false, none, generation⟩ c ∧
    o.read c = .ok p d ∧ p.actor = none ∧
    o.directory.read d = .ok routes e ∧ routes.lookup (.realization o.who) = none ∧
    o.ready live e = .ok true t

private theorem closed {live rev entry generation}
    (h : close o live rev entry generation s = .ok result t) :
    result = .pending ∨
      result = .stop ∧ Closed o live rev entry generation s t := by
  unfold close at h
  obtain ⟨b, a, idle, h⟩ := eioBindOk h
  cases b
  · obtain ⟨rfl, rfl⟩ := eioPureEq h
    exact .inl rfl
  obtain ⟨_, b, gone, h⟩ := eioBindOk h
  obtain ⟨final, c, demand, h⟩ := eioBindOk h
  obtain ⟨p, d, intake, h⟩ := eioBindOk h
  obtain ⟨routes, e, read, h⟩ := eioBindOk h
  obtain ⟨yes, _, ready, h⟩ := eioBindOk h
  obtain ⟨_, _, checkFinal, endState⟩ := eioBindOk h
  obtain ⟨all, rfl⟩ := checked checkFinal
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at all
  obtain ⟨⟨⟨eq, off⟩, absent⟩, rfl⟩ := all
  have same : final = ⟨false, none, generation⟩ := by
    rcases final with ⟨charged, admitted, generation⟩
    cases admitted <;> simp [BEq.beq, instBEqDemand.beq, instBEqOption.beq] at eq ⊢
    exact eq
  subst final
  obtain ⟨rfl, rfl⟩ := eioPureEq endState
  exact .inr ⟨rfl, a, b, c, p, d, routes, e, idle, withdrawn gone, demand,
    intake, off, read, absent, ready⟩

/-- A requested stop can reuse a suspended policy. Otherwise it compares
exactly the read revision and confirms the suspension before rereading demand. -/
public def Suspended (o : Owner) (policy : Policy) (s t : Token) : Prop :=
  if policy.actor.isSome then o.publish policy.revision none s = .ok true t else s = t

private theorem suspended {policy : Policy}
    (h : suspend o false policy s = .ok () t) : Suspended o policy s t := by
  unfold suspend at h
  cases a : policy.actor.isSome <;> simp only [Suspended, a, Bool.not_false,
    Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact (eioPureEq h).2
  obtain ⟨_, _, wrote, done⟩ := eioBindOk h
  obtain ⟨rfl, rfl⟩ := checked done
  exact wrote

private theorem validated {actor entry intake demand}
    (h : validate o actor false entry intake demand s = .ok () t) :
    s = t ∧ intake.actor = none ∧
    (∀ e, entry = some e → actor = some e.worker ∧ e.route = o.address) ∧
    (demand.openForLaunch = true →
      demand.admitted = actor ∧ entry.any (!·.draining) = true) := by
  unfold validate at h
  obtain ⟨_, u, reg, rest⟩ := eioBindOk h
  obtain ⟨_, v, gate, last⟩ := eioBindOk rest
  obtain ⟨off, rfl⟩ := checked last
  obtain ⟨registration, rfl⟩ := checked reg
  obtain ⟨admitted, rfl⟩ := checked gate
  refine ⟨rfl, by simpa using off, ?_, fun openGate => ?_⟩
  · cases entry
    · simp
    · simpa using registration
  · simpa [openGate] using admitted

/-- Only the live case authorizes a Stop. Both cases observed empty intake
and uncharged demand after any required suspension. -/
public def Stopped (o : Owner) (actor : Option WorkerInstance)
    (s t : Token) : Prop :=
  let role := ExecutorDirectory.Role.realization o.who
  ∃ routes a policy b c intake d demand e,
    o.directory.read s = .ok routes a ∧ o.read a = .ok policy b ∧
    Suspended o policy b c ∧ o.read c = .ok intake d ∧ intake.actor = none ∧
    o.ledger.observe o.who d = .ok demand e ∧ demand.charged = false ∧
    (∀ entry, routes.lookup role = some entry →
      actor = some entry.worker ∧ entry.route = o.address) ∧
    (demand.openForLaunch = true → demand.admitted = actor ∧
      (routes.lookup role).any (!·.draining) = true) ∧
    match actor with
    | none => demand.openForLaunch = false ∧ routes.lookup role = none ∧ e = t
    | some live => ∃ u, o.ready live e = .ok true u ∧
        Closed o live (routes.revision role) (routes.lookup role) demand.generation u t

private theorem stop_result {desired actor rev entry demand}
    (h : respond o desired actor rev entry demand s = .ok result t)
    (done : result = .absent ∨ result = .stop) :
    desired = false ∧ demand.charged = false ∧
    result = (if actor.isSome then .stop else .absent) ∧
    match actor with
    | none => demand.openForLaunch = false ∧ entry = none ∧ s = t
    | some live => ∃ u, o.ready live s = .ok true u ∧
        Closed o live rev entry demand.generation u t := by
  unfold respond at h
  cases actor with
  | none =>
    obtain ⟨_, _, guard, reply⟩ := eioBindOk h
    obtain ⟨idle, rfl⟩ := checked guard
    simp at idle
    cases desired
    · obtain ⟨rfl, rfl⟩ := eioPureEq reply
      exact ⟨rfl, idle.1.1, rfl, idle.1.2, idle.2, rfl⟩
    · cases (eioPureEq reply).1
      simp at done
  | some live =>
    obtain ⟨b, u, ready, step⟩ := eioBindOk h
    cases b
    · cases (eioPureEq step).1
      simp at done
    cases charged : demand.charged <;> simp only [charged, Bool.false_eq_true, ↓reduceIte] at step
    · cases desired
      · rcases closed step with pending | ⟨same, proof⟩
        · rw [pending] at done; simp at done
        cases same
        exact ⟨rfl, rfl, rfl, u, ready, proof⟩
      · obtain ⟨b, _, _, endState⟩ := eioBindOk step
        cases b <;> cases (eioPureEq endState).1 <;> simp at done
    · obtain ⟨_, _, _, visit⟩ := eioBindOk step
      obtain ⟨_, _, _, endState⟩ := eioBindOk visit
      cases (eioPureEq endState).1
      simp at done

/-- Invert the decision at its actual IO tokens. An initially charged
observation cannot produce this result, even if the visitor settled it. -/
private theorem stopped {desired actor}
    (h : decide o desired actor s = .ok result t)
    (done : result = .absent ∨ result = .stop) :
    desired = false ∧ result = (if actor.isSome then .stop else .absent) ∧
    Stopped o actor s t := by
  unfold decide at h
  obtain ⟨routes, a, read, first⟩ := eioBindOk h
  obtain ⟨policy, b, initial, second⟩ := eioBindOk first
  obtain ⟨_, c, pause, third⟩ := eioBindOk second
  obtain ⟨intake, d, current, fourth⟩ := eioBindOk third
  obtain ⟨demand, e, seen, fifth⟩ := eioBindOk fourth
  obtain ⟨_, _, valid, response⟩ := eioBindOk fifth
  obtain ⟨rfl, idle, kind, branch⟩ := stop_result response done
  obtain ⟨rfl, off, route, gate⟩ := validated valid
  exact ⟨rfl, kind, routes, a, policy, b, c, intake, d, demand, e, read, initial, suspended pause,
    current, off, seen, idle, route, gate, by cases actor <;> exact branch⟩

/-- An already absent worker needs neither a gate close nor a Stop. -/
public theorem absent {desired actor}
    (h : decide o desired actor s = .ok .absent t) :
    desired = false ∧ actor = none ∧ Stopped o none s t := by
  obtain ⟨rfl, kind, proof⟩ := stopped h (.inl rfl)
  cases actor
  · exact ⟨rfl, rfl, proof⟩
  · simp at kind

/-- Only an observed live worker can be selected for removal. Both
readiness checks and the matching idle close concern that same turn. -/
public theorem stop {desired actor}
    (h : decide o desired actor s = .ok .stop t) :
    desired = false ∧ ∃ live, actor = some live ∧ Stopped o (some live) s t := by
  obtain ⟨rfl, kind, proof⟩ := stopped h (.inr rfl)
  cases actor
  · simp at kind
  · exact ⟨rfl, _, rfl, proof⟩

end Hydra.Controller.WarmPool.Host
