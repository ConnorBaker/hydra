module

public import HydraElasticity.WarmPool
import all HydraElasticity.WarmPool
public import HydraDirectoryApi.ExecutorDirectory
import all Init.System.IO
import all Init.System.ST

/-! A fixed host under one serialized owner. The same writer epoch must
order intake, the launch gate and the directory. The actuator compares and
confirms the exact observed lifetime around this decision. -/

namespace Hydra.Controller.WarmPool.Host

open Hydra.Agent (WorkerInstance)
open ExecutorDirectory (Address Entry Identity)

/-- One turn's decision. The actuator may still fail after the decision. -/
public inductive Decision where
  /-- Reinspect before another turn without changing the managed unit. -/
  | pending
  /-- Request a new worker. Readiness needs a later turn. -/
  | start
  /-- The observed worker is available for intake. -/
  | running
  /-- The unit was already absent. -/
  | absent
  /-- Request removal of the observed live worker. -/
  | stop
  deriving DecidableEq, Repr

/-- The publication revision advances on every edit, including a repeated
suspension, and on every change of the launch gate's worker lifetime. -/
public structure Policy where
  /-- Non-reusable revision for this claimant. -/
  revision : Nat
  /-- The worker allowed new assignments, absent while suspended. -/
  actor : Option WorkerInstance
  deriving BEq, Repr

/-- Capabilities for one realization claimant on a single acquired epoch. -/
public structure Owner where
  /-- The claimant covered by this installation. -/
  who : UInt64
  /-- Activation and charge observations. -/
  ledger : Ledger
  /-- Read the policy for this claimant. -/
  read : IO Policy
  /-- Compare the observed policy revision before changing intake. -/
  publish : Nat → Option WorkerInstance → IO Bool
  /-- Directory authority for the configured fleet. -/
  id : Identity
  /-- Directory ordered by the same writer. -/
  directory : ExecutorDirectory.Provider Address
  /-- Fixed address of the installed worker. -/
  address : Address
  /-- Check this occurrence at the fixed endpoint. -/
  ready : WorkerInstance → IO Bool
  /-- Visit existing assignments without issuing new grants. -/
  visit : IO Unit

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def update (o : Owner) (rev : Nat) (change : ExecutorDirectory.Change Address) :
    IO Unit := do
  check (← o.directory.update o.id (.realization o.who) rev change)
    "managed host directory comparison failed"

private def suspend (o : Owner) (desired : Bool) (policy : Policy) : IO Unit := do
  if !desired && policy.actor.isSome then
    check (← o.publish policy.revision none) "managed host suspension failed"

private def withdraw (o : Owner) (revision : Nat) (entry : Option (Entry Address)) :
    IO Unit := do
  if let some e := entry then
    unless e.draining do update o revision .drain
    update o (if e.draining then revision else revision + 1) .withdraw

private def activate (o : Owner) (live : WorkerInstance) (revision : Nat)
    (entry : Option (Entry Address)) (demand : Demand) : IO Bool := do
  if entry.isNone || entry.any (·.draining) then update o revision (.register live o.address)
  unless demand.openForLaunch do o.ledger.reopen o.who live
  let latest ← o.read
  if latest.actor.isNone then
    unless ← o.ready live do return false
    check (← o.publish latest.revision (some live)) "managed host admission comparison failed"
  return true

private def close (o : Owner) (live : WorkerInstance) (revision : Nat)
    (entry : Option (Entry Address)) (generation : Nat) : IO Decision := do
  unless ← o.ledger.closeIdle o.who generation do return .pending
  withdraw o revision entry
  let final ← o.ledger.observe o.who
  check (final == ⟨false, none, generation⟩ && (← o.read).actor.isNone &&
    ((← o.directory.read).lookup (.realization o.who)).isNone && (← o.ready live))
    "managed host removal unconfirmed"
  return .stop

private def validate (o : Owner) (actor : Option WorkerInstance) (desired : Bool)
    (entry : Option (Entry Address)) (intake : Policy) (demand : Demand) : IO Unit := do
  check (entry.all fun e => actor == some e.worker && e.route == o.address)
    "unexpected managed host registration"
  check (!demand.openForLaunch || (demand.admitted == actor && entry.any (!·.draining)))
    "managed host gate and directory disagree"
  check (!(intake.actor.isSome && (!desired || intake.actor != demand.admitted)))
    "unexpected managed host intake policy"

private def respond (o : Owner) (desired : Bool) (actor : Option WorkerInstance)
    (revision : Nat) (entry : Option (Entry Address)) (demand : Demand) :
    IO Decision := do
  let some live := actor | do
    check (!(demand.charged || demand.openForLaunch || entry.isSome))
      "missing managed host with retained responsibility"
    return if desired then .start else .absent
  unless ← o.ready live do return .pending
  if demand.charged then
    check demand.openForLaunch "closed gate with managed holds"
    o.visit
    return .pending
  if desired then
    let running ← activate o live revision entry demand
    return if running then .running else .pending
  close o live revision entry demand.generation

/-- Decide the actuator effect under its lock. Suspension precedes the
charge observation. Visiting a charge always defers closure to another turn. -/
public def decide (o : Owner) (desired : Bool) (actor : Option WorkerInstance) :
    IO Decision := do
  let snapshot ← o.directory.read
  let role := ExecutorDirectory.Role.realization o.who
  let entry := snapshot.lookup role
  let revision := snapshot.revision role
  let policy ← o.read
  suspend o desired policy
  let intake ← o.read
  let demand ← o.ledger.observe o.who
  validate o actor desired entry intake demand
  respond o desired actor revision entry demand

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {o : Owner} {s t : Token} {result : Decision}

private theorem checked {b : Bool} {msg : String}
    (h : check b msg s = .ok () t) : b = true ∧ s = t := by
  cases b <;> cases h
  exact ⟨rfl, rfl⟩

private theorem updated {rev change}
    (h : update o rev change s = .ok () t) :
    o.directory.update o.id (.realization o.who) rev change s = .ok true t := by
  unfold update at h
  obtain ⟨b, u, wrote, h⟩ := EST.bind_ok.mp h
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
  | none => cases h; rfl
  | some e =>
    cases d : e.draining <;> simp only [Withdrawal, d, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · obtain ⟨_, u, drain, h⟩ := EST.bind_ok.mp h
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
  obtain ⟨b, a, idle, h⟩ := EST.bind_ok.mp h
  cases b
  · cases h; exact .inl rfl
  obtain ⟨_, b, gone, h⟩ := EST.bind_ok.mp h
  obtain ⟨final, c, demand, h⟩ := EST.bind_ok.mp h
  obtain ⟨p, d, intake, h⟩ := EST.bind_ok.mp h
  obtain ⟨routes, e, read, h⟩ := EST.bind_ok.mp h
  obtain ⟨yes, _, ready, h⟩ := EST.bind_ok.mp h
  obtain ⟨_, _, checkFinal, endState⟩ := EST.bind_ok.mp h
  obtain ⟨all, rfl⟩ := checked checkFinal
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at all
  obtain ⟨⟨⟨eq, off⟩, absent⟩, rfl⟩ := all
  have same : final = ⟨false, none, generation⟩ := by
    rcases final with ⟨charged, admitted, generation⟩
    cases admitted <;> simp [BEq.beq, instBEqDemand.beq, instBEqOption.beq] at eq ⊢
    exact eq
  subst final
  cases endState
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
  · cases h; rfl
  obtain ⟨_, _, wrote, done⟩ := EST.bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := checked done
  exact wrote

private theorem validated {actor entry intake demand}
    (h : validate o actor false entry intake demand s = .ok () t) :
    s = t ∧ intake.actor = none ∧
    (∀ e, entry = some e → actor = some e.worker ∧ e.route = o.address) ∧
    (demand.openForLaunch = true →
      demand.admitted = actor ∧ entry.any (!·.draining) = true) := by
  unfold validate at h
  obtain ⟨_, u, reg, rest⟩ := EST.bind_ok.mp h
  obtain ⟨_, v, gate, last⟩ := EST.bind_ok.mp rest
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
    obtain ⟨_, _, guard, reply⟩ := EST.bind_ok.mp h
    obtain ⟨idle, rfl⟩ := checked guard
    simp at idle
    cases desired
    · cases reply; exact ⟨rfl, idle.1.1, rfl, idle.1.2, idle.2, rfl⟩
    · cases reply; simp at done
  | some live =>
    obtain ⟨b, u, ready, step⟩ := EST.bind_ok.mp h
    cases b
    · cases step; simp at done
    cases charged : demand.charged <;> simp only [charged, Bool.false_eq_true, ↓reduceIte] at step
    · cases desired
      · rcases closed step with pending | ⟨same, proof⟩
        · rw [pending] at done; simp at done
        cases same
        exact ⟨rfl, rfl, rfl, u, ready, proof⟩
      · obtain ⟨b, _, _, endState⟩ := EST.bind_ok.mp step
        cases b <;> cases endState <;> simp at done
    · obtain ⟨_, _, _, visit⟩ := EST.bind_ok.mp step
      obtain ⟨_, _, _, endState⟩ := EST.bind_ok.mp visit
      cases endState; simp at done

/-- Invert the decision at its actual IO tokens. An initially charged
observation cannot produce this result, even if the visitor settled it. -/
private theorem stopped {desired actor}
    (h : decide o desired actor s = .ok result t)
    (done : result = .absent ∨ result = .stop) :
    desired = false ∧ result = (if actor.isSome then .stop else .absent) ∧
    Stopped o actor s t := by
  unfold decide at h
  obtain ⟨routes, a, read, first⟩ := EST.bind_ok.mp h
  obtain ⟨policy, b, initial, second⟩ := EST.bind_ok.mp first
  obtain ⟨_, c, pause, third⟩ := EST.bind_ok.mp second
  obtain ⟨intake, d, current, fourth⟩ := EST.bind_ok.mp third
  obtain ⟨demand, e, seen, fifth⟩ := EST.bind_ok.mp fourth
  obtain ⟨_, _, valid, response⟩ := EST.bind_ok.mp fifth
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
