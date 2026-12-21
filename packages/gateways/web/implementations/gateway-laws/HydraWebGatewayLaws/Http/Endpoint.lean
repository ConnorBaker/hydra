module

public import HydraJobsetLaws.Protocol.JobsetGateway.Handler
public import HydraWebLocal.Http
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import all HydraJobsetApi.Protocol.JobsetGateway.Core
import all HydraJobsetLaws.Protocol.JobsetGateway.Handler
import all HydraJobsetSession.Protocol.JobsetGateway
import all HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.Gateway
import all HydraWebGatewayLaws.Jobsets.ReadObservation
import all HydraWebLocal.Http
import all Lean.Data.Json.Basic

/-! Logical handler invocations, read/retry recovery on replacement gateways,
and endpoint trace equivalences for the jobset gateway. -/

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
      | .error cause u => .ok .unavailable ((reportFailure cause).toBaseIO u).state :=
  handle_outcome service reportFailure c s

/-- Any observed reply comes directly from a successful service invocation
passing the response checker in the same initial and final states. -/
public theorem dispatch_observed_iff {answer : Reply c} :
    dispatch service c s = .ok (.observed answer) t ↔
      ∃ raw, operation service c s = .ok raw t ∧
        checkReply (detailCapabilities service) c raw = .observed answer := by
  rw [dispatch_outcome]; cases operation service c s <;> simp [and_comm]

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
  | error => rw [h] at done; cases done; apply exchange_trace; cases c <;> trivial

/-- A present detail is precisely the one read with the requested names,
paired with the serving gateway’s log and restart capabilities. -/
public theorem detail_iff {p n : String}
    (detail : {d : Hydra.Jobset.Detail // d.project = p ∧ d.name = n} × DetailCapabilities) :
    dispatch service (.read p n) s = .ok (.observed (some detail)) t ↔
      service.read p n s = .ok (some detail.1.val) t ∧ detail.2 = detailCapabilities service := by
  obtain ⟨detail, capabilities⟩ := detail
  rw [dispatch_observed_iff]; simp only [operation, invoke, checkReply, checkedRead]
  refine ⟨?_, fun ⟨read, eq⟩ => ⟨some detail.val, read, by simp [detail.property, eq]⟩⟩
  rintro ⟨_ | d, read, checked⟩; · cases checked
  by_cases h : d.project = p ∧ d.name = n <;> simp [h, Subtype.ext_iff] at checked; grind

/-- A history response is the supplied service's exact list at the requested
jobset, or its explicit absence. The gateway does not sort or filter handles. -/
public theorem history_iff {p n : String} (answer : Reply (.history p n)) :
    dispatch service (.history p n) s = .ok (.observed answer) t ↔
      service.history p n s = .ok (answer.map Subtype.val) t := by
  rw [dispatch_observed_iff]; simp only [operation, invoke, checkReply, checkedHistory]
  refine ⟨?_, fun read => ⟨answer.map Subtype.val, read,
    by cases answer with | none => simp | some a => simp [a.property]⟩⟩
  rintro ⟨_ | h, read, checked⟩
  · cases answer <;> simp_all
  · by_cases hm : h.project = p ∧ h.name = n <;> simp [hm] at checked; cases answer <;> simp_all [Subtype.ext_iff]

/-- A returned run has the requested jobset, epoch and invocation. All
fields come from the service observation at that key. A missing run requires
a successful absence observation at that same key. -/
public theorem run_iff {p n epoch : String} {id : Nat} (answer : Reply (.run p n epoch id)) :
    dispatch service (.run p n epoch id) s = .ok (.observed answer) t ↔
      service.run p n epoch id s = .ok (answer.map fun x => x.1.val) t ∧
      answer.all (fun x => x.2 == service.logsEnabled) := by
  rw [dispatch_observed_iff]; simp only [operation, invoke, checkReply, checkedRun, detailCapabilities]
  refine ⟨?_, fun ⟨read, _⟩ => ⟨answer.map (·.1.val), read, by obtain _ | ⟨a, _⟩ := answer <;> [simp; simp_all [a.property]]⟩⟩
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
  rw [dispatch_observed_iff]; simp only [operation, invoke, checkReply, checkedTrigger]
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
  exact ⟨accepted, registration_iff.mpr ⟨valid,
    (registered_iff (service := first) (wake := wake) (project := p) (name := n)
      (force := f) valid).mpr ⟨r, t, accepted, by rw [decoded.attempt], rfl⟩⟩⟩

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
    ∀ answer after, ¬ (caller c).MTr .cut [.response answer] after :=
  ⟨by rw [dispatch_outcome, failed]; exact ⟨_, rfl⟩,
    response_trace .unavailable, cut_trace c, fun _ _ trace => by cases (cut_ends trace).1⟩

end Hydra.Web.Http.Observation

namespace Hydra.Web.Http.ReadRecovery

open Hydra.Controller.JobsetRunRegistry (Registry Run)
open Hydra.Web.Jobsets Hydra.Web.Jobsets.DurableService
open Hydra.Protocol.JobsetRegistration.Promotion (Cut Step)
open Hydra.Protocol.JobsetRegistryRead (invocation observe)
open Hydra.Web.Http.Observation

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Row" => ByteArray × Run ByteArray ByteArray
local notation "Input" => Hydra.Protocol.JobsetRegistration.Service.Command
  (ByteArray × ByteArray) ByteArray ByteArray
local notation "Ledger" => Registry ByteArray ByteArray ByteArray ByteArray
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray

variable {issued : Input → Evaluator.Journal.Attempt → Prop}
  {scope : ByteArray} {before : AuthorityPromotion.State Row} {row : Row} {view : View}

/-- A single queried scope of a registry snapshot is served by a
descendant of the protection point. Other scopes are unconstrained. -/
public def Serves (issued : Input → Evaluator.Journal.Attempt → Prop)
    (before : AuthorityPromotion.State Row) (scope : ByteArray) (view : View) : Prop :=
  ∃ cut : Cut issued scope, Relation.ReflTransGen (Step issued scope) before cut.active ∧
    view.rows scope = cut.rows

private theorem member (served : Serves issued before scope view)
    (saved : row ∈ before.protectedLog) : row ∈ view.rows scope := by
  obtain ⟨cut, steps, eq⟩ := served; rw [eq]
  exact (AuthorityPromotion.State.served_prefix_of_steps
    (Protocol.JobsetRegistration.Promotion.history steps) cut.served).subset saved

/-- A later successful latest read names the protected row itself or
a strictly newer invocation. Every such row has an invocation witness. -/
public theorem latest (served : Serves issued before scope view) (saved : row ∈ before.protectedLog) :
    ∃ last : Row, observe view (.latest scope) = some last ∧
      issued ⟨⟨(scope,last.1),last.2.request⟩,last.2.binding⟩ last.2.attempt ∧
      (last = row ∨ invocation row < invocation last) := by
  have found := member served saved
  cases last : (view.rows scope).getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp last] at found; contradiction
  | some x =>
    refine ⟨x, last, (by obtain ⟨cut, _, eq⟩ := served; exact cut.origin (eq ▸ List.mem_of_getLast? last)), ?_⟩
    obtain ⟨xs, eq⟩ := List.getLast?_eq_some_iff.mp last
    have increasing := view.ordered scope; rw [eq] at found increasing
    rcases List.mem_append.mp found with earlier | final
    · exact .inr ((List.pairwise_append.mp increasing).2.2 _ earlier x (by simp))
    · exact .inl (List.mem_singleton.mp final).symm

/-- Without protection a serving observation on the same authority can be
lost in a single permitted promotion. The new epoch can serve no rows. -/
public theorem unprotected (cut : Cut issued scope) (seen : row ∈ cut.rows)
    (empty : cut.active.protectedLog = []) :
    ∃ next : Cut issued scope, Step issued scope cut.active next.active ∧
      cut.epoch < next.epoch ∧ next.rows = [] ∧ ¬ cut.rows <+: next.rows := by
  let replica : Hydra.Semantics.FencedCell.Cell (List Row) := ⟨cut.active.writer.epoch + 1, []⟩
  have eligible : cut.active.CanPromote replica := ⟨Nat.lt_succ_self _, empty ▸ List.prefix_rfl⟩
  have step : Step issued scope cut.active (cut.active.promote replica eligible) := .promote eligible List.nil_prefix
  obtain ⟨first, initial, steps⟩ := cut.reached
  exact ⟨⟨_, ⟨first, initial, steps.tail step⟩, [], replica.epoch, ⟨rfl, eligible.2, List.prefix_rfl⟩⟩,
    step, by rw [cut.served.1]; exact Nat.lt_succ_self _, rfl, fun h => by cases h.subset seen⟩

variable {first : DurableService} {old : Ledger}
  {p n token : String} {force replayed : Bool} {id : Nat} {s t : Token}

private theorem lookup_saved {key : ByteArray} {run : Run ByteArray ByteArray}
    (served : Serves issued before scope view) (saved : (key, run) ∈ before.protectedLog) :
    observe view (.lookup scope key) = some run := by
  apply (Protocol.JobsetRegistryRead.lookup_iff ..).mpr; rw [Protocol.JobsetRegistryRead.observe]
  simpa using (view.complete scope).mem_iff.mpr (member served saved)

/-- A protected row determines retries even after a lost registry response.
A byte mismatch suffices for conflict. Replay additionally needs the binding
to decode as a receipt for the requested scope, token and force flag. -/
public theorem protected_trigger {retry : DurableService} {current list read wake run}
    (valid : ¬ token.trimAscii.isEmpty = true) (uses : retry.Uses current)
    (served : Serves issued before (scopeBytes (p,n)) view)
    (saved : (token.toUTF8, run) ∈ before.protectedLog)
    (lookup : current.lookup (scopeBytes (p,n)) token.toUTF8 s =
      .ok (observe view (.lookup (scopeBytes (p,n)) token.toUTF8)) t) :
    (run.request.data ≠ (forceBytes force).data →
      dispatch (retry.gateway list read wake) (.trigger p n force (some token)) s =
        .ok (.observed .triggerConflict) t) ∧
    (run.request.data = (forceBytes force).data → ∀ r : Matched (p,n) token force,
      Decodes (p,n) token run r.val →
      dispatch (retry.gateway list read wake) (.trigger p n force (some token)) s =
        .ok (.observed (.registered run.attempt.invocation.toNat true)) (wake r.val t).state) := by
  rw [lookup_saved served saved] at lookup
  refine ⟨fun changed => ?_, fun same r decoded =>
    (replay_lookup (list := list) (read := read) (wake := wake) (r := r) uses valid lookup same decoded).2⟩
  rw [dispatch_outcome]
  simp only [operation, Protocol.JobsetGateway.invoke, gateway, conflict_of_lookup uses valid lookup changed]; rfl

/-- Protection associates every successful registration path, including
a lookup hit or a raced replay, with its exact raw row. -/
public def Protects (before : AuthorityPromotion.State Row) (first : DurableService) (old : Ledger)
    (p n token : String) (force replayed : Bool) (s : Token) : Prop :=
  ∀ run u, Recorded first old (p,n) token force replayed run s u →
    (token.toUTF8, run) ∈ before.protectedLog

open Protocol.JobsetGateway in
private theorem absent_read {gateway : Jobset.Service}
    (miss : dispatch gateway (.read p n) s = .ok (.observed none) t) :
    gateway.read p n s = .ok none t := by
  rw [dispatch_observed_iff] at miss; obtain ⟨raw, invoked, checked⟩ := miss
  simp only [operation, invoke, checkReply, checkedRead] at invoked checked
  cases raw with
  | none => exact invoked
  | some d => by_cases h : d.project = p ∧ d.name = n <;> simp [h] at checked

/-- Retry delivers the same registration to the replacement wake callback.
Any returned detail from the protected history names that run with its
original source or an invoked, strictly newer run. -/
public theorem retry_and_detail {list read wake} (uses : first.Uses old)
    (returned : dispatch (first.gateway list read wake) (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before first old p n token force replayed s)
    (issued : Input → Evaluator.Journal.Attempt → Prop) :
    ∃ (r : Matched (p,n) token force) (u : Token), r.val.attempt.invocation.toNat = id ∧
      (wake r.val u).state = t ∧
      (∀ {retry : DurableService} {current v} (list' read' wake') (a b : Token),
        Uses retry current → Serves issued before (scopeBytes (p,n)) v →
        current.lookup (scopeBytes (p,n)) token.toUTF8 a =
          .ok (observe v (.lookup (scopeBytes (p,n)) token.toUTF8)) b →
        retry.register (p,n) token force a = .ok (.accepted r.val true) b ∧
        dispatch (retry.gateway list' read' wake') (.trigger p n force (some token)) a =
          .ok (.observed (.registered id true)) (wake' r.val b).state) ∧
      (∀ {front : DurableService} {current v} (list') (jobs : Array Jobset) (reader wake') (a b c : Token)
          (reply : Protocol.JobsetGateway.Reply (.read p n)),
        jobs.find? (fun j => (j.project, j.name) == (p, n)) ≠ none →
        Uses front current → Serves issued before (scopeBytes (p,n)) v →
        current.latest (scopeBytes (p,n)) a = .ok (observe v (.latest (scopeBytes (p,n)))) b →
        dispatch (front.gateway list' (front.readDetail jobs reader) wake') (.read p n) a =
          .ok (.observed reply) c →
        ∃ detail shown, reply = some detail ∧ detail.1.val.latest = some shown ∧
          ((shown.id = id ∧ shown.source = r.val.binding.source) ∨
            (id < shown.id ∧ ∃ cmd attempt, issued cmd attempt ∧
              cmd.call.address.1 = scopeBytes (p,n) ∧ attempt.invocation.toNat = shown.id))) := by
  obtain ⟨r, run, u, recorded, decoded, woke, number, retry⟩ := retry_registration uses returned
  have saved := covered run u recorded
  refine ⟨r, u, decoded.attempt ▸ number, woke, fun {_ _ _} _ _ _ _ _ used served lookup => ?_, ?_⟩
  · rw [lookup_saved served saved] at lookup; exact retry _ _ _ _ _ used lookup
  · intro front current v l jobs reader wake' a b c reply configured used served raw done
    obtain _ | detail := reply
    · exact (configured (absent (service := front) (reader := reader) (absent_read done))).elim
    obtain ⟨last, hit, sent, relation⟩ := latest served saved; rw [hit] at raw
    obtain ⟨shown, present, sameId, sameSource⟩ :=
      detail_origin (reader := reader) (jobs := jobs) used raw ((detail_iff detail).mp done).1
    refine ⟨detail, shown, rfl, present, ?_⟩
    rcases relation with rfl | newer
    · exact .inl ⟨sameId.trans number, sameSource token r.val rfl decoded⟩
    · exact .inr ⟨number ▸ sameId.symm ▸ newer, _, _, sent, rfl, sameId.symm⟩

end Hydra.Web.Http.ReadRecovery

namespace Hydra.Web.Http.Observation

open Hydra.Protocol.JobsetGateway
open Hydra.Jobset (Service Command)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The handler result from this invocation's initial IO state. -/
public def dispatched (service : Service) (s : Token) : Observes :=
  fun c answer => ∃ t, dispatch service c s = .ok answer t

/-- Exactly the selected service operation determines the two communications.
A returned value passes through the command checks. An exception leaves
the caller with an unavailable response when the exchange completes. -/
public theorem endpoint_iff (service : Service) (s : Token) (c : Command) (old sent received : Value) :
    (∃ final, (endpointLts (dispatched service s)).MTr (initial c old)
      [.com .caller .gateway sent, .com .gateway .caller received] final) ↔
      sent = .command c ∧
        ((∃ raw t, operation service c s = .ok raw t ∧
            received = .result c (checkReply (detailCapabilities service) c raw)) ∨
         (∃ cause u, operation service c s = .error cause u ∧ received = .result c .unavailable)) := by
  constructor
  · rintro ⟨final, trace⟩
    obtain ⟨_, _, _, _, rfl, _, rfl, ⟨_, done⟩, _⟩ := exchange_inv trace; rw [dispatch_outcome] at done; refine ⟨rfl, ?_⟩
    cases h : operation service c s <;> rw [h] at done <;> cases done <;> [exact .inl ⟨_, _, rfl, rfl⟩; exact .inr ⟨_, _, rfl, rfl⟩]
  · rintro ⟨rfl, (⟨_, t, ok, rfl⟩ | ⟨_, _, failed, rfl⟩)⟩
    · exact (exchange_trace _ c old _ ⟨t, by show dispatch _ _ _ = _; rw [dispatch_outcome, ok]⟩).imp (fun _ h => h.1)
    · exact (exchange_trace _ c old _ ⟨_, by show dispatch _ _ _ = _; rw [dispatch_outcome, failed]⟩).imp (fun _ h => h.1)

/-- Compare one operations or latest-steps read on two services. The
only visible distinction on failure is unavailability. -/
public theorem status_replacement_iff {c : Command} (status : c = .operations ∨ c = .steps)
    (replacement original : Service) (s t : Token) :
    callerTraces (dispatched replacement s) c ⊆ callerTraces (dispatched original t) c ↔
      (match operation replacement c s with | .ok raw _ => some raw | .error .. => none) =
      (match operation original c t with | .ok raw _ => some raw | .error .. => none) := by
  rw [callerTraces_subset_iff _ _ _ (.command c)]; simp only [endpoint_iff, dispatched, dispatch_outcome]
  cases operation replacement c s <;> cases operation original c t <;> rcases status with rfl | rfl <;> simp [checkReply]

/-- On a failed read, the key check alone permits an absence reply. The
actual handler admits unavailability and excludes absence. -/
public theorem failed_read_is_not_absence {service : Service} {s u : Token} {p n : String}
    {cause : IO.Error} (failed : service.read p n s = .error cause u) (old : Value) :
    let c := Command.read p n
    let possible := fun (observes : Observes) (answer : Result c) =>
      ∃ final, (endpointLts observes).MTr (initial c old)
        [.com .caller .gateway (Value.command c), .com .gateway .caller (Value.result c answer)] final
    possible admissible (.observed none) ∧
      possible (dispatched service s) .unavailable ∧
      ¬ possible (dispatched service s) (.observed none) := by
  intro c possible
  refine ⟨(exchange_trace admissible c old (.observed none) True.intro).imp (fun _ h => h.1),
    (endpoint_iff service s c old _ _).mpr ⟨rfl, .inr ⟨_, _, failed, rfl⟩⟩, fun observed => ?_⟩
  obtain ⟨_, (⟨_, _, ok, _⟩ | ⟨_, _, _, bad⟩)⟩ := (endpoint_iff service s c old _ _).mp observed
  · rw [show operation service c s = .error cause u from failed] at ok; cases ok
  · cases bad

/-- A service might reuse a run number after replacement. If it returns
another epoch, both projected roles can complete with unavailability and
no successful observation (even absence) fits this invocation. -/
public theorem wrong_epoch {service : Service} {s t : Token} {p n epoch : String} {id : Nat}
    {detail : Jobset.RunDetail}
    (read : service.run p n epoch id s = .ok (some detail) t)
    (wrong : detail.epoch ≠ epoch) (old : Value) :
    let c := Command.run p n epoch id
    (∃ final, (endpointLts (dispatched service s)).MTr (initial c old)
      [.com .caller .gateway (Value.command c), .com .gateway .caller (Value.result c .unavailable)] final) ∧
      ∀ answer, [.request, .response (.observed answer)] ∉ callerTraces (dispatched service s) c := by
  intro c
  have failed : dispatch service c s = .ok .unavailable t := by
    rw [dispatch_outcome]; simp [operation, c, invoke, read, checkReply, checkedRun, wrong]
  refine ⟨(exchange_trace (dispatched service s) c old .unavailable ⟨t, failed⟩).imp (fun _ h => h.1),
    fun answer seen => ?_⟩
  obtain ⟨_, delivered⟩ := seen.2 (.observed answer) (by simp); rw [failed] at delivered; cases delivered

/-- Another frontend using the same checked handler and service in the same
initial state has the same one-call trace language, allowing reply loss.
Only the error reporter varies. -/
public theorem callerTraces_eq (service : Service) (s : Token) (report : IO.Error → IO Unit) :
    callerTraces (replies service report s) = callerTraces (dispatched service s) :=
  congrArg callerTraces (replies_eq service report reportFailure s)

section Requests

open Lean

variable {service : Service} {s t : Token}

/-- The historical GET succeeds exactly for a canonical request and a
present checked run. The caller still needs to associate this request
with its trigger and authenticate the delivered response. -/
public theorem historical_ok_iff {p n epoch segment : String} {id : Nat} {payload : Json}
    (parsed : segment.toNat? = some id) :
    Historical.read service p n epoch segment s = .ok (.ok, payload) t ↔
      toString id = segment ∧ ¬epoch.trimAscii.isEmpty = true ∧
      ∃ answer logs,
        dispatch service (.run p n epoch id) s = .ok (.observed (some (answer, logs))) t ∧
        payload = if logs then (toJson answer.val).setObjVal! "logsEnabled" true else toJson answer.val := by
  simp only [Historical.read, parsed]
  split
  · rename_i invalid; simp only [Bool.or_eq_true, bne_iff_ne] at invalid
    exact ⟨fun h => (by cases (Hydra.WP.EIO.pure_ok h).1), fun h => by rcases invalid with e | ne <;> simp_all⟩
  · rename_i valid; simp only [Bool.or_eq_true, bne_iff_ne, not_or, Bool.not_eq_true] at valid
    rw [Hydra.WP.EIO.bind_ok_iff]
    refine ⟨?_, fun ⟨_, _, answer, logs, called, eq⟩ => ⟨_, _, called, by rw [eq]; simp [withLogFlag, Hydra.WP.EIO.pure_eq]⟩⟩
    rintro ⟨(_ | reply) | _, u, called, rendered⟩ <;> simp only [withLogFlag] at rendered
    · cases (Hydra.WP.EIO.pure_ok rendered).1
    · obtain ⟨hpair, rfl⟩ := Hydra.WP.EIO.pure_ok rendered
      exact ⟨not_not.mp valid.2, by simp [valid.1], reply.1, reply.2, called, (Prod.mk.inj hpair).2.symm⟩
    · cases (Hydra.WP.EIO.pure_ok rendered).1

private theorem registered_reply {answer : Jobset.TriggerResult} {id : Nat} {replayed : Bool} :
    Trigger.reply answer = Trigger.reply (.registered id replayed) ↔
      answer = .registered id replayed := by
  refine ⟨fun h => ?_, fun e => by rw [e]⟩
  cases answer with
  | accepted _ _ => cases (congrArg (fun r => r.2.getObjVal? "durable") h : Except.error _ = Except.ok _)
  | registered other r =>
    have run : (Except.ok (.num ⟨other, 0⟩) : Except String Json) = .ok (.num ⟨id, 0⟩) :=
      congrArg (fun x => x.2.getObjVal? "runId") h
    have bit : (Except.ok (.bool r) : Except String Json) = .ok (.bool replayed) :=
      congrArg (fun x => x.2.getObjVal? "replayed") h
    simp at run bit; rw [Int.ofNat.inj run, bit]
  | _ => cases h

/-- After routing and reading the trigger body, the HTTP adapter constructs
this durable 202 reply exactly for a checked registration of the decoded
command. Both actions have the same input and output IO states. -/
public theorem submit_registered_iff {p n : String} {bytes : ByteArray} {id : Nat} {replayed : Bool} :
    Trigger.submit service p n bytes s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t ↔
      ∃ force token, Trigger.decode bytes = .ok (force, token) ∧
        dispatch service (.trigger p n force token) s = .ok (.observed (.registered id replayed)) t := by
  change Trigger.submit service p n bytes s = .ok (Trigger.reply (.registered id replayed)) t ↔ _
  cases parsed : Trigger.decode bytes with
  | error => exact ⟨fun h => (by simp [Trigger.submit, parsed] at h; cases (Hydra.WP.EIO.pure_ok h).1),
      fun ⟨_, _, h, _⟩ => by cases h⟩
  | ok data =>
    obtain ⟨force, token⟩ := data
    simp only [Trigger.submit, parsed, Hydra.WP.EIO.bind_ok_iff, Except.ok.injEq, Prod.mk.injEq]
    refine ⟨?_, fun ⟨_, _, ⟨rfl, rfl⟩, done⟩ => ⟨_, _, done, Hydra.WP.EIO.pure_eq _ _⟩⟩
    rintro ⟨result | _, u, done, same⟩
    · obtain ⟨hrep, rfl⟩ := Hydra.WP.EIO.pure_ok same
      exact ⟨_, _, ⟨rfl, rfl⟩, (registered_reply.mp hrep) ▸ done⟩
    · cases (Hydra.WP.EIO.pure_ok same).1

/-- Hide the final IO state to recover the registered caller trace for
the decoded force and explicit key. Losing this reply is possible.
A local acceptance of the same number is excluded. -/
public theorem registration_session_iff {p n : String} {bytes : ByteArray} {id : Nat} {replayed : Bool}
    (report : IO.Error → IO Unit) :
    (∃ t, Trigger.submit service p n bytes s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t) ↔
      ∃ force key, Trigger.decode bytes = .ok (force, some key) ∧
        let traces := callerTraces (replies service report s) (.trigger p n force (some key))
        [.request, .response (.observed (.registered id replayed))] ∈ traces ∧
        [.request, .cut] ∈ traces ∧
        ∀ reused, [.request, .response (.observed (.accepted id reused))] ∉ traces := by
  rw [callerTraces_eq]; constructor
  · rintro ⟨u, sent⟩; obtain ⟨force, key, decoded, called⟩ := submit_registered_iff.mp sent
    cases key with
    | none =>
      rw [dispatch_outcome] at called; simp only [operation, invoke] at called
      cases result : service.trigger p n force none s with
      | error => simp [result] at called
      | ok answer _ =>
        simp only [result, checkReply, checkedTrigger] at called
        cases answer <;> simp at called
    | some key =>
      refine ⟨force, key, decoded, ⟨⟨_, response_trace _⟩, by simpa using ⟨_, called⟩⟩,
        ⟨⟨_, cut_trace _⟩, by simp⟩, fun reused localTrace => ?_⟩
      obtain ⟨_, other⟩ := localTrace.2 (.observed (.accepted id reused)) (by simp); rw [called] at other; cases other
  · rintro ⟨force, key, decoded, ⟨_, visible⟩, _, _⟩
    obtain ⟨u, called⟩ := visible (.observed (.registered id replayed)) (by simp)
    exact ⟨u, submit_registered_iff.mpr ⟨_, _, decoded, called⟩⟩

/-- A decoding error returns the decoder's 400 payload before dispatch. -/
public theorem submit_rejected {p n : String} {bytes : ByteArray} {reason : Json}
    (invalid : Trigger.decode bytes = .error reason) :
    Trigger.submit service p n bytes s = .ok (.badRequest, reason) s := by
  simp only [Trigger.submit, invalid]; exact Hydra.WP.EIO.pure_eq _ _

end Requests

/-- Run number and Boolean alone cannot distinguish local reuse from
durable replay. Both replies pass the command checks. Only the registered
one can be delivered for this handler result. A cut remains possible. -/
public theorem reuse_is_not_replay {service : Service} {s t : Token} {p n k : String} {force : Bool}
    {id : Nat} (done : dispatch service (.trigger p n force (some k)) s =
      .ok (.observed (.registered id true)) t) :
    let c := Command.trigger p n force (some k)
    let localReply : Result c := .observed (.accepted id true)
    let replay : Result c := .observed (.registered id true)
    let traces := callerTraces (dispatched service s) c
    checkReply (detailCapabilities service) c (.accepted id true) = localReply ∧
      checkReply (detailCapabilities service) c (.registered id true) = replay ∧
      [.request, .response replay] ∈ traces ∧
      [.request, .cut] ∈ traces ∧
      [.request, .response localReply] ∉ traces := by
  intro c localReply replay traces
  refine ⟨rfl, (checkedTrigger_registered_iff _ _ _ _ _ _).mpr (by simp [(registration_iff.mp done).1]),
    ⟨⟨_, response_trace _⟩, by simpa using ⟨_, done⟩⟩, ⟨⟨_, cut_trace _⟩, by simp⟩, fun seen => ?_⟩
  obtain ⟨_, bad⟩ := seen.2 localReply (by simp); dsimp only [localReply, c] at bad; rw [done] at bad; cases bad

private def selectRun? (p n : String) (index : Nat) (runs : Array Jobset.RunHandle) : Option Command := do
  let handle ← runs[index]?
  let epoch ← handle.epoch
  guard (!epoch.trimAscii.isEmpty)
  return .run p n epoch handle.id

/-- Follow one position of a delivered history or page. The position is
local to this response. Only a handle with a nonblank epoch supplies a
second command. -/
public def followRun? (index : Nat) : Value → Option Command
  | .result (.history p n) (.observed (some history)) => selectRun? p n index history.val.runs
  | .result (.historyPage p n _ _) (.observed ⟨.page page, _⟩) => selectRun? p n index page.runs
  | .result (.jobPage p n _ _ _) (.observed ⟨.page page, _⟩) => selectRun? p n index page.history.runs
  | _ => none

private theorem selectRun_iff {p n epoch : String} {id index : Nat} {runs : Array Jobset.RunHandle} :
    selectRun? p n index runs = some (.run p n epoch id) ↔
      runs[index]? = some ⟨some epoch, id⟩ ∧ ¬epoch.trimAscii.isEmpty = true := by
  cases selected : runs[index]? with
  | none => simp [selectRun?, selected]
  | some handle =>
    rcases handle with ⟨_ | e, i⟩
    · simp [selectRun?, selected]
    · by_cases blank : e.trimAscii.isEmpty = true <;>
        simp [selectRun?, selected, blank, guard] <;> rintro rfl _ <;> simpa using blank

private theorem selected_iff {p n epoch : String} {id index : Nat} (answer : Result (.history p n)) :
    followRun? index (.result (.history p n) answer) = some (.run p n epoch id) ↔
      ∃ h : { h : Jobset.History // h.project = p ∧ h.name = n },
        answer = .observed (some h) ∧
        h.val.runs[index]? = some ⟨some epoch, id⟩ ∧ ¬epoch.trimAscii.isEmpty = true := by
  cases answer with
  | unavailable => simp [followRun?]
  | observed reply => cases reply <;> simp [followRun?, selectRun_iff]

private theorem run_exchange_iff {service : Service} {t : Token}
    {p n epoch : String} {id : Nat} (answer : Reply (.run p n epoch id)) (old : Value) :
    let run := Command.run p n epoch id
    (∃ final, (endpointLts (dispatched service t)).MTr (initial run old)
      [.com .caller .gateway (Value.command run),
       .com .gateway .caller (Value.result run (.observed answer))] final) ↔
      ∃ v, service.run p n epoch id t = .ok (answer.map fun x => x.1.val) v ∧
        answer.all (fun x => x.2 == service.logsEnabled) := by
  intro run; constructor
  · rintro ⟨_, trace⟩; obtain ⟨_, _, _, _, _, _, eq, ⟨v, read⟩, _⟩ := exchange_inv trace
    cases eq; exact ⟨v, (run_iff answer).mp read⟩
  · rintro ⟨v, read⟩
    exact (exchange_trace (dispatched service t) run old (.observed answer) ⟨v, (run_iff answer).mpr read⟩).imp (fun _ h => h.1)

private theorem two_exchange_iff {first second : Service} {s t : Token} {old next : Value}
    {query : Command} {expected : Result query} {p n epoch : String} {id index : Nat}
    {answer : Reply (.run p n epoch id)}
    (pick : followRun? index (Value.result query expected) = some (.run p n epoch id)) :
    (∃ listed final,
      (endpointLts (dispatched first s)).MTr (initial query old)
        [.com .caller .gateway (Value.command query), .com .gateway .caller (Value.result query expected)] listed ∧
      followRun? index (listed.store .caller ()) = some (.run p n epoch id) ∧
      (endpointLts (dispatched second t)).MTr (initial (.run p n epoch id) next)
        [.com .caller .gateway (Value.command (.run p n epoch id)),
         .com .gateway .caller (Value.result (.run p n epoch id) (.observed answer))] final) ↔
      (∃ u, dispatch first query s = .ok expected u) ∧
      ∃ v, second.run p n epoch id t = .ok (answer.map fun x => x.1.val) v ∧
        answer.all (fun x => x.2 == second.logsEnabled) := by
  constructor
  · rintro ⟨listed, final, trace, _, lookup⟩
    obtain ⟨_, _, _, _, _, _, eq, done, _⟩ := exchange_inv trace
    cases eq; exact ⟨done, (run_exchange_iff answer next).mp ⟨final, lookup⟩⟩
  · rintro ⟨done, read⟩
    obtain ⟨listed, trace, stored, _⟩ := exchange_trace (dispatched first s) query old expected done
    obtain ⟨final, lookup⟩ := (run_exchange_iff (service := second) (t := t) answer next).mpr read
    exact ⟨listed, final, trace, by rw [stored]; exact pick, lookup⟩

/-- A caller selects the second request from its cell at the end of the
first exchange. This pair of exchanges returns a typed observation exactly
when the first service discloses that handle and the second service gives
that observation. The two services and their initial states can differ.
The second answer may be explicit absence. -/
public theorem history_run_iff (first second : Service) (s t : Token) (old next : Value)
    (p n epoch : String) (id index : Nat) (answer : Reply (.run p n epoch id)) :
    let query := Command.history p n
    let run := Command.run p n epoch id
    (∃ (received : Value), ∃ listed final,
      (endpointLts (dispatched first s)).MTr (initial query old)
        [.com .caller .gateway (Value.command query), .com .gateway .caller received] listed ∧
      followRun? index (listed.store .caller ()) = some run ∧
      (endpointLts (dispatched second t)).MTr (initial run next)
        [.com .caller .gateway (Value.command run),
         .com .gateway .caller (Value.result run (.observed answer))] final) ↔
      (∃ h u, first.history p n s = .ok (some h) u ∧ h.project = p ∧ h.name = n ∧
        h.runs[index]? = some ⟨some epoch, id⟩) ∧ ¬epoch.trimAscii.isEmpty = true ∧
      ∃ v, second.run p n epoch id t = .ok (answer.map fun x => x.1.val) v ∧
        answer.all (fun x => x.2 == second.logsEnabled) := by
  intro query run; constructor
  · rintro ⟨received, listed, final, history, selection, lookup⟩
    obtain ⟨_, _, _, _, _, response, rfl, ⟨u, seen⟩, stored, _⟩ := exchange_inv history
    rw [stored] at selection
    obtain ⟨h, rfl, member, valid⟩ := (selected_iff response).mp selection
    exact ⟨⟨h.val, u, (history_iff _).mp seen, h.property.1, h.property.2, member⟩,
      valid, (run_exchange_iff answer next).mp ⟨final, lookup⟩⟩
  · rintro ⟨⟨h, u, seen, hp, hn, member⟩, valid, read⟩
    have pick : followRun? index (.result query (.observed (some ⟨h, hp, hn⟩))) = some run :=
      (selected_iff _).mpr ⟨⟨h, hp, hn⟩, rfl, member, valid⟩
    obtain ⟨listed, final, tr, sel, lkp⟩ := (two_exchange_iff (first := first) (second := second) (s := s) (t := t)
      (old := old) (next := next) (answer := answer) pick).mpr
      ⟨⟨u, (history_iff (some ⟨h, hp, hn⟩)).mpr seen⟩, read⟩
    exact ⟨_, listed, final, tr, sel, lkp⟩

/-- A delivered page result, including expiration, is the service's result
at that exact continuation and width. -/
public theorem historyPage_iff {service : Service} {s t : Token} {p n : String}
    {cursor : Option Jobset.HistoryCursor} {limit : Nat}
    (answer : Reply (.historyPage p n cursor limit)) :
    dispatch service (.historyPage p n cursor limit) s = .ok (.observed answer) t ↔
      service.historyPage p n cursor limit s = .ok answer.val t := by
  rw [dispatch_observed_iff]; simp only [operation, invoke, checkReply]
  exact ⟨by rintro ⟨raw, read, checked⟩; split at checked <;> simp_all [Subtype.ext_iff],
    fun read => ⟨answer.val, read, by simp [answer.property]⟩⟩

/-- Selecting from a particular checked page uses the same caller rule
as selecting from the full history. A later observation at that key can
still report absence. No cross-page completeness is assumed. -/
public theorem page_run_iff (first second : Service) (s t : Token) (old next : Value)
    (p n : String) (cursor : Option Jobset.HistoryCursor) (limit : Nat)
    (page : Jobset.HistoryPage) (valid : pageMatches p n cursor limit (.page page))
    (index : Nat) (epoch : String) (id : Nat) (answer : Reply (.run p n epoch id)) :
    let query := Command.historyPage p n cursor limit
    let run := Command.run p n epoch id
    (∃ listed final,
      (endpointLts (dispatched first s)).MTr (initial query old)
        [.com .caller .gateway (Value.command query),
         .com .gateway .caller (Value.result query (.observed ⟨.page page, valid⟩))] listed ∧
      followRun? index (listed.store .caller ()) = some run ∧
      (endpointLts (dispatched second t)).MTr (initial run next)
        [.com .caller .gateway (Value.command run),
         .com .gateway .caller (Value.result run (.observed answer))] final) ↔
      (∃ u, first.historyPage p n cursor limit s = .ok (.page page) u) ∧
      (page.runs[index]? = some ⟨some epoch, id⟩ ∧ ¬epoch.trimAscii.isEmpty = true) ∧
      ∃ v, second.run p n epoch id t = .ok (answer.map fun x => x.1.val) v ∧
        answer.all (fun x => x.2 == second.logsEnabled) := by
  intro query run; let response : Reply query := ⟨.page page, valid⟩
  constructor
  · rintro ⟨listed, final, trace, picked, lookup⟩
    obtain ⟨_, _, _, _, _, _, eq, ⟨u, done⟩, stored, _⟩ := exchange_inv trace
    cases eq; rw [stored] at picked
    exact ⟨⟨u, (historyPage_iff response).mp done⟩, selectRun_iff.mp picked,
      (run_exchange_iff answer next).mp ⟨final, lookup⟩⟩
  · rintro ⟨⟨u, done⟩, picked, read⟩
    exact (two_exchange_iff (first := first) (second := second) (s := s) (t := t)
      (old := old) (next := next) (answer := answer)
      (show followRun? index (Value.result query (.observed response)) = some run from selectRun_iff.mpr picked)).mpr
      ⟨⟨u, (historyPage_iff response).mpr done⟩, read⟩

/-- A job page can be delivered by the projected endpoints precisely when
the selected callback returns it, the scope and every name segment match,
and it passes the page checks. This does not authenticate the provider's
attribution of observations to registrations. -/
public theorem job_page_iff (service : Service) (s : Token) (old : Value)
    (p n : String) (job : List String) (cursor : Option Jobset.HistoryCursor) (limit : Nat)
    (page : Jobset.JobPage) :
    let query := Command.jobPage p n job cursor limit
    (∃ (valid : jobPageMatches p n job cursor limit (.page page)), ∃ final,
      (endpointLts (dispatched service s)).MTr (initial query old)
        [.com .caller .gateway (Value.command query),
         .com .gateway .caller (Value.result query (.observed ⟨.page page, valid⟩))] final) ↔
      page.history.project = p ∧ page.history.name = n ∧ page.job = job ∧
      page.valid cursor limit ∧ ∃ t, service.jobPage p n job cursor limit s = .ok (.page page) t := by
  intro query; simp only [endpoint_iff, operation, query, invoke]
  cases service.jobPage p n job cursor limit s with
  | error => simp
  | ok raw t =>
    by_cases valid : jobPageMatches p n job cursor limit raw
    · cases raw <;> simp [checkReply, valid]
      simp only [jobPageMatches, beq_iff_eq, Bool.and_eq_true, and_assoc] at valid
      exact ⟨by rintro ⟨_, rfl⟩; exact ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2, rfl⟩,
        by rintro ⟨hp, hn, hj, shape, _, rfl⟩; exact ⟨by simp [jobPageMatches, hp, hn, hj, shape], rfl⟩⟩
    · simp [checkReply, valid]; rintro hp hn hj shape ⟨_, rfl⟩
      exact valid (by simp [jobPageMatches, hp, hn, hj, shape])

/-- At the projected endpoints a missing log is possible only for a
disabled reader or an explicit miss. A present checked log is the exact
value returned by the configured reader on this key. -/
public theorem log_exchange_iff (service : Service) (s : Token) (old : Value)
    (key : Jobset.LogKey) (answer : Reply (.log key)) :
    (∃ final, (endpointLts (dispatched service s)).MTr (initial (.log key) old)
      [.com .caller .gateway (Value.command (.log key)),
       .com .gateway .caller (Value.result (.log key) (.observed answer))] final) ↔
      (service.logReader = none ∧ answer = none) ∨
      ∃ reader t, service.logReader = some reader ∧
        reader key s = .ok (answer.map Subtype.val) t := by
  rw [endpoint_iff]; simp only [operation, invoke, Service.log]
  cases service.logReader with
  | none => simp [Hydra.WP.EIO.pure_eq, checkReply]
  | some reader =>
    cases result : reader key s with
    | error => simp [result]
    | ok raw _ =>
      cases raw with
      | none => cases answer <;> simp [result, checkReply]
      | some item =>
        by_cases good : logMatches key item <;> cases answer <;> simp [result, checkReply, good, Subtype.ext_iff]
        · exact eq_comm
        · exact fun h => good (h ▸ Subtype.property ‹_›)

private theorem capabilities_visible {service other : Service} {s t : Token} (u : Token)
    {p n : String} (detail : { d : Jobset.Detail // d.project = p ∧ d.name = n })
    (read : service.read p n s = .ok (some detail.val) t)
    (changed : detailCapabilities service ≠ detailCapabilities other) :
    ¬ callerTraces (dispatched service s) (.read p n) ⊆
      callerTraces (dispatched other u) (.read p n) := by
  let answer : Result (.read p n) := .observed (some (detail, detailCapabilities service))
  intro compatible
  have possible : [.request, .response answer] ∈ callerTraces (dispatched service s) (.read p n) :=
    ⟨⟨_, response_trace _⟩, by simpa using ⟨t, (detail_iff (detail, detailCapabilities service)).mpr ⟨read, rfl⟩⟩⟩
  obtain ⟨_, done⟩ := (compatible possible).2 answer (by simp)
  exact changed ((detail_iff (detail, detailCapabilities service)).mp done).2

/-- Changing log support is visible on a present jobset even when both
gateways answer every log request with absence. -/
public theorem log_support_visible {service other : Service} {s t : Token} (u : Token)
    {p n : String} (detail : { d : Jobset.Detail // d.project = p ∧ d.name = n })
    (read : service.read p n s = .ok (some detail.val) t)
    (changed : service.logsEnabled ≠ other.logsEnabled) :
    ¬ callerTraces (dispatched service s) (.read p n) ⊆
      callerTraces (dispatched other u) (.read p n) :=
  capabilities_visible (other := other) u detail read (changed <| congrArg DetailCapabilities.logsEnabled ·)

/-- A present jobset distinguishes a mounted restart handler from no handler,
even if every restart request returns a conflict on both services. -/
public theorem restart_support_visible {service other : Service} {s t : Token} (u : Token)
    {p n : String} (detail : { d : Jobset.Detail // d.project = p ∧ d.name = n })
    (read : service.read p n s = .ok (some detail.val) t)
    (changed : service.restart.isSome ≠ other.restart.isSome) :
    ¬ callerTraces (dispatched service s) (.read p n) ⊆
      callerTraces (dispatched other u) (.read p n) :=
  capabilities_visible (other := other) u detail read (changed <| congrArg DetailCapabilities.restartEnabled ·)

/-- Both projected roles can exchange a catalog result exactly when the
selected reader returned that result and it matches the request. This
includes explicit refusal of unsupported reads and expired continuations. -/
public theorem catalog_exchange_iff (service : Service) (s : Token) (old : Value)
    (query : Jobset.CatalogQuery) (answer : Jobset.CatalogResult) :
    let c := Command.catalog query
    (∃ (valid : catalogMatches query answer), ∃ final,
      (endpointLts (dispatched service s)).MTr (initial c old)
        [.com .caller .gateway (Value.command c),
         .com .gateway .caller (Value.result c (.observed ⟨answer, valid⟩))] final) ↔
      catalogMatches query answer ∧ ∃ t, service.catalog query s = .ok answer t := by
  simp only [endpoint_iff, operation, invoke]
  cases service.catalog query s with
  | error => simp
  | ok raw t =>
    by_cases valid : catalogMatches query raw
    · simp [checkReply, valid]; exact fun _ => eq_comm
    · simp [checkReply, valid]; rintro h rfl; exact valid h

end Hydra.Web.Http.Observation
