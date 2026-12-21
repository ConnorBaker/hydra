module

public import HydraJobsetLaws.Protocol.JobsetGateway.Handler
public import HydraWebLocal.Http
public import HydraWebGatewayLaws.Jobsets.GatewayObservation
import all HydraJobsetApi.Protocol.JobsetGateway.Core
import all HydraJobsetSession.Protocol.JobsetGateway
import all HydraWebLocal.Http
import all HydraWeb.Jobsets.Gateway

/-! Logical handler invocations after request decoding, before HTTP response
serialization. The service, its authority and caller delivery are independent. -/

namespace Hydra.Web.Http.Observation

open Hydra.Protocol.JobsetGateway
open Hydra.Jobset (Command Service)
open Hydra.Web.Jobsets (DurableService DurableReceipt)
open Hydra.Web.Jobsets.DurableService

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The service operation selected by the decoded command. -/
public abbrev operation := Hydra.Protocol.JobsetGateway.invoke

variable {service : Service} {c : Command} {s t : Token}

/-- The gateway returns the checked response to that exact service invocation.
A service exception yields unavailability even if reporting it fails. -/
public theorem dispatch_outcome (service : Service) (c : Command) (s : Token) :
    dispatch service c s = match operation service c s with
      | .ok raw u => .ok (checkReply (detailCapabilities service) c raw) u
      | .error cause u =>
        .ok .unavailable ((reportFailure cause).toBaseIO u).state :=
  handle_outcome service reportFailure c s

/-- Any observed reply comes directly from a successful service invocation
passing the response checker in the same initial and final states. -/
public theorem dispatch_observed_iff {answer : Reply c} :
    dispatch service c s = .ok (.observed answer) t ↔
      ∃ raw, operation service c s = .ok raw t ∧
        checkReply (detailCapabilities service) c raw = .observed answer := by
  rw [dispatch_outcome]
  cases h : operation service c s <;> simp [and_comm]

/-- The typed caller and both projected roles can make the exchange for
each returned result, including the response after a service exception. -/
public theorem dispatch_exchange {answer : Result c} (old : Value)
    (done : dispatch service c s = .ok answer t) :
    (caller c).MTr .ready [.request, .response answer] answer.phase ∧
    ∃ final : Configuration, (endpointLts admissible).MTr (initial c old)
      [.com .caller .gateway (Value.command c), .com .gateway .caller (Value.result c answer)] final ∧
      final.store .caller () = .result c answer ∧ ∀ role, final.net role = .nil := by
  refine ⟨response_trace _, ?_⟩
  rw [dispatch_outcome] at done
  cases h : operation service c s with
  | ok raw => rw [h] at done; cases done; exact checked_exchange (detailCapabilities service) c raw old
  | error =>
    rw [h] at done
    cases done
    apply exchange_trace
    cases c <;> trivial

/-- A present detail is precisely the one read with the requested names,
paired with the serving gateway’s log and restart capabilities. -/
public theorem detail_iff {p n : String}
    (detail : {d : Hydra.Jobset.Detail // d.project = p ∧ d.name = n} × DetailCapabilities) :
    dispatch service (.read p n) s = .ok (.observed (some detail)) t ↔
      service.read p n s = .ok (some detail.1.val) t ∧ detail.2 = detailCapabilities service := by
  obtain ⟨detail, capabilities⟩ := detail
  rw [dispatch_observed_iff]
  simp only [operation, invoke, checkReply, checkedRead]
  refine ⟨?_, fun ⟨read, eq⟩ => ⟨some detail.val, read, by simp [detail.property, eq]⟩⟩
  rintro ⟨_ | d, read, checked⟩
  · cases checked
  · by_cases h : d.project = p ∧ d.name = n <;> simp [h, Subtype.ext_iff] at checked
    grind

/-- A history response is the supplied service's exact list at the requested
jobset, or its explicit absence. The gateway does not sort or filter handles. -/
public theorem history_iff {p n : String} (answer : Reply (.history p n)) :
    dispatch service (.history p n) s = .ok (.observed answer) t ↔
      service.history p n s = .ok (answer.map Subtype.val) t := by
  rw [dispatch_observed_iff]
  simp only [operation, invoke, checkReply, checkedHistory]
  refine ⟨?_, fun read => ⟨answer.map Subtype.val, read,
    by cases answer with | none => simp | some a => simp [a.property]⟩⟩
  rintro ⟨_ | h, read, checked⟩
  · cases answer <;> simp_all
  · by_cases hm : h.project = p ∧ h.name = n <;> simp [hm] at checked
    cases answer <;> simp_all [Subtype.ext_iff]

/-- A returned run has the requested jobset, epoch and invocation. All
fields come from the service observation at that key. A missing run requires
a successful absence observation at that same key. -/
public theorem run_iff {p n epoch : String} {id : Nat} (answer : Reply (.run p n epoch id)) :
    dispatch service (.run p n epoch id) s = .ok (.observed answer) t ↔
      service.run p n epoch id s = .ok (answer.map fun x => x.1.val) t ∧
      answer.all (fun x => x.2 == service.logsEnabled) := by
  rw [dispatch_observed_iff]
  simp only [operation, invoke, checkReply, checkedRun, detailCapabilities]
  refine ⟨?_, fun ⟨read, allOk⟩ => ⟨answer.map (·.1.val), read, by
    obtain _ | ⟨a, _⟩ := answer <;> [simp; simp_all [a.property]]⟩⟩
  rintro ⟨_ | d, read, checked⟩
  · cases answer <;> simp_all
  · by_cases hm : d.project = p ∧ d.name = n ∧ d.epoch = epoch ∧ d.run.id = id ∧
        ¬epoch.trimAscii.isEmpty = true ∧ d.validParent = true <;>
      obtain _ | ⟨a, _⟩ := answer <;> simp_all [Subtype.ext_iff] <;> grind

variable {p n k : String} {f b : Bool} {runId : Nat}

/-- A durable observation requires an actual registered response for
the same command and an explicit nonblank token. -/
public theorem registration_iff :
    dispatch service (.trigger p n f (some k)) s = .ok (.observed (.registered runId b)) t ↔
      (¬ k.trimAscii.isEmpty = true) ∧
      service.trigger p n f (some k) s = .ok (.registered runId b) t := by
  rw [dispatch_observed_iff]
  simp only [operation, invoke, checkReply, checkedTrigger]
  exact ⟨by rintro ⟨raw, read, checked⟩; cases raw <;> simp at checked; (split at checked <;> simp_all),
    fun ⟨valid, read⟩ => ⟨.registered runId b, read, by simp [valid]⟩⟩

open Hydra.Controller.JobsetRunRegistry (Registry)

variable {first : DurableService} {old : Registry ByteArray ByteArray ByteArray ByteArray}
    {wake : DurableReceipt → BaseIO Bool}

/-- A matching lookup determines the checked replay and the receipt
passed to recovery, even if the first handler returned no registration. -/
public theorem replay_lookup {list read run} {r : Matched (p,n) k f}
    (uses : first.Uses old) (valid : ¬ k.trimAscii.isEmpty = true)
    (lookup : old.lookup (scopeBytes (p,n)) k.toUTF8 s = .ok (some run) t)
    (same : run.request.data = (forceBytes f).data)
    (decoded : Decodes (p,n) k run r.val) :
    first.register (p,n) k f s = .ok (.accepted r.val true) t ∧
    dispatch (first.gateway list read wake) (.trigger p n f (some k)) s =
      .ok (.observed (.registered run.attempt.invocation.toNat true)) (wake r.val t).state := by
  have accepted := register_retained valid (retained_of_lookup uses lookup same decoded)
  refine ⟨accepted, registration_iff.mpr ⟨valid, ?_⟩⟩
  exact (registered_iff (service := first) (wake := wake) (project := p) (name := n)
    (force := f) valid).mpr ⟨r, t, accepted, by rw [decoded.attempt], rfl⟩

/-- A successful handler can have an unheard response. If another configured
handler reads the same raw run at this scope and token, it wakes recovery
with the identical receipt and returns the same invocation as a replay.
The second call can have different configuration and its own IO boundary.
This theorem does not supply registry persistence, delivery or scheduling. -/
public theorem retry_registration {list read} (uses : first.Uses old)
    (returned : dispatch (first.gateway list read wake) (.trigger p n f (some k)) s =
      .ok (.observed (.registered runId b)) t) :
    ∃ (r : Matched (p,n) k f) (run : Hydra.Controller.JobsetRunRegistry.Run ByteArray ByteArray)
        (u : Token),
      Recorded first old (p,n) k f b run s u ∧ Decodes (p,n) k run r.val ∧
      (wake r.val u).state = t ∧ run.attempt.invocation.toNat = runId ∧
      ∀ {retry current} (list' read' wake') (s' u' : Token), Uses retry current →
        current.lookup (scopeBytes (p,n)) k.toUTF8 s' = .ok (some run) u' →
        retry.register (p,n) k f s' = .ok (.accepted r.val true) u' ∧
        dispatch (retry.gateway list' read' wake') (.trigger p n f (some k)) s' =
          .ok (.observed (.registered runId true)) (wake' r.val u').state := by
  obtain ⟨valid, ok⟩ := registration_iff.mp returned
  obtain ⟨r, u, accepted, id, done⟩ :=
    (registered_iff (service := first) (wake := wake) (project := p) (name := n) (force := f) valid).mp ok
  obtain ⟨run, record, dec⟩ := register_recorded uses accepted
  exact ⟨r, run, u, record, dec, done, dec.attempt ▸ id,
    fun {_ _} _ _ _ _ _ configured lookup => by rw [← id, dec.attempt]; exact replay_lookup (r := r) configured valid lookup record.1 dec⟩

/-- An exception from the selected service does not abort the handler.
The caller may receive an unavailable response or lose even that response.
The session cannot reinterpret a cut as a later registration reply. -/
public theorem exception_or_cut {cause u} (failed : operation service c s = .error cause u) :
    (∃ t, dispatch service c s = .ok .unavailable t) ∧
    (caller c).MTr .ready [.request, .response .unavailable] .unavailable ∧
    (caller c).MTr .ready [.request, .cut] .cut ∧
    ∀ answer after, ¬ (caller c).MTr .cut [.response answer] after := by
  exact ⟨by rw [dispatch_outcome, failed]; exact ⟨_, rfl⟩,
    response_trace .unavailable, cut_trace c, fun _ _ trace => by cases (cut_ends trace).1⟩

end Hydra.Web.Http.Observation
