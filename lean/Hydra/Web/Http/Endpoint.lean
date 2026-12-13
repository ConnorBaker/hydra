import Hydra.Protocol.JobsetGateway.Service
import Hydra.Web.Http.Observation

/-! Logical service results at the two projected gateway endpoints. -/

namespace Hydra.Web.Http.Observation

open Hydra.Protocol.JobsetGateway
open Hydra.Jobset (Service Command)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The handler result from this invocation's initial IO state. -/
def dispatched (service : Service) (s : Token) : Observes :=
  fun c answer => ∃ t, dispatch service c s = .ok answer t

/-- Exactly the selected service operation determines the two communications.
A returned value passes through the command checks. An exception leaves
the caller with an unavailable response when the exchange completes. -/
theorem endpoint_iff (service : Service) (s : Token) (c : Command) (old sent received : Value) :
    (∃ final, (endpointLts (dispatched service s)).MTr (initial c old)
      [.com .caller .gateway sent, .com .gateway .caller received] final) ↔
      sent = .command c ∧
        ((∃ raw t, operation service c s = .ok raw t ∧ received = .result c (checkReply c raw)) ∨
         (∃ cause u, operation service c s = .error cause u ∧ received = .result c .unavailable)) := by
  constructor
  · rintro ⟨final, trace⟩
    obtain ⟨_, _, _, _, rfl, answer, rfl, ⟨t, done⟩, _⟩ := exchange_inv trace
    rw [dispatch_outcome] at done
    refine ⟨rfl, ?_⟩
    cases h : operation service c s with
    | ok raw u => rw [h] at done; cases done; exact .inl ⟨_, _, rfl, rfl⟩
    | error cause u => rw [h] at done; cases done; exact .inr ⟨_, _, rfl, rfl⟩
  · have complete (answer : Result c) (done : dispatched service s c answer) :=
      (exchange_trace _ c old answer done).imp (fun _ h => h.1)
    rintro ⟨rfl, (⟨raw, t, ok, rfl⟩ | ⟨cause, u, failed, rfl⟩)⟩
    · apply complete
      unfold dispatched
      rw [dispatch_outcome, ok]
      exact ⟨_, rfl⟩
    · apply complete
      unfold dispatched
      rw [dispatch_outcome, failed]
      exact ⟨_, rfl⟩

/-- On a failed read, the key check alone permits an absence reply. The
actual handler admits unavailability and excludes absence. -/
theorem failed_read_is_not_absence {service : Service} {s u : Token} {p n : String}
    {cause : IO.Error} (failed : service.read p n s = .error cause u) (old : Value) :
    let c := Command.read p n
    let possible := fun (observes : Observes) (answer : Result c) =>
      ∃ final, (endpointLts observes).MTr (initial c old)
        [.com .caller .gateway (.command c), .com .gateway .caller (.result c answer)] final
    possible admissible (.observed none) ∧
      possible (dispatched service s) .unavailable ∧
      ¬ possible (dispatched service s) (.observed none) := by
  intro c possible
  have exception : operation service c s = .error cause u := failed
  refine ⟨(exchange_trace admissible c old (.observed none) True.intro).imp (fun _ h => h.1),
    (endpoint_iff service s c old _ _).mpr ⟨rfl, .inr ⟨_, _, exception, rfl⟩⟩, ?_⟩
  intro observed
  obtain ⟨_, (⟨_, _, ok, _⟩ | ⟨_, _, _, bad⟩)⟩ := (endpoint_iff service s c old _ _).mp observed
  · rw [exception] at ok
    cases ok
  · cases bad

/-- Another frontend using the same checked handler and service in the same
initial state has the same one-call trace language, allowing reply loss.
Only the error reporter varies. -/
theorem callerTraces_eq (service : Service) (s : Token) (report : IO.Error → IO Unit) :
    callerTraces (replies service report s) = callerTraces (dispatched service s) :=
  congrArg callerTraces
    (replies_eq service report (fun cause => IO.eprintln s!"hydra-web-gateway: {cause}") s)

/-- Run number and Boolean alone cannot distinguish local reuse from
durable replay. Both replies pass the command checks. Only the registered
one can be delivered for this handler result. A cut remains possible. -/
theorem reuse_is_not_replay {service : Service} {s t : Token} {p n k : String} {force : Bool}
    {id : Nat} (done : dispatch service (.trigger p n force (some k)) s =
      .ok (.observed (.registered id true)) t) :
    let c := Command.trigger p n force (some k)
    let localReply : Result c := .observed (.accepted id true)
    let replay : Result c := .observed (.registered id true)
    let traces := callerTraces (dispatched service s) c
    checkReply c (.accepted id true) = localReply ∧
      checkReply c (.registered id true) = replay ∧
      [.request, .response replay] ∈ traces ∧
      [.request, .cut] ∈ traces ∧
      [.request, .response localReply] ∉ traces := by
  intro c localReply replay traces
  have valid := (registration_iff.mp done).1
  refine ⟨rfl, (checkedTrigger_registered_iff _ _ _ _ _ _).mpr (by simp [valid]),
    ⟨⟨_, response_trace _⟩, ?_⟩, ⟨⟨_, cut_trace _⟩, by simp⟩, ?_⟩
  · have allowed : dispatched service s c replay := ⟨_, done⟩
    simpa using allowed
  · intro seen
    obtain ⟨_, bad⟩ := seen.2 localReply (by simp)
    dsimp only [localReply, c] at bad
    rw [done] at bad
    cases bad

end Hydra.Web.Http.Observation
