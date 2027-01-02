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

variable {service : Service} {c : Command} {s t : Token}

/-- The gateway returns the checked response to that exact service invocation.
A service exception yields unavailability even if reporting it fails. -/
public theorem dispatch_outcome (service : Service) (c : Command) (s : Token) :
    dispatch service c s = match (operation c).invoke service s with
      | .ok raw u => .ok (checkReply (detailCapabilities service) c raw) u
      | .error cause u => .ok .unavailable ((reportCommandFailure c cause).toBaseIO u).state :=
  handle_outcome service (reportCommandFailure c) c s

/-- Any observed reply comes directly from a successful service invocation
passing the response checker in the same initial and final states. -/
private theorem dispatch_observed_iff {answer : (operation c).Checked} :
    dispatch service c s = .ok (.observed answer) t ↔
      ∃ raw, (operation c).invoke service s = .ok raw t ∧
        (operation c).check (detailCapabilities service) raw = some answer := by
  rw [dispatch_outcome]; cases (operation c).invoke service s with
  | error => simp
  | ok raw =>
    simp [and_assoc]
    unfold checkReply
    cases (operation c).check (detailCapabilities service) raw <;> simp [Option.elim, and_comm]

/-- A history response is the supplied service's exact list at the requested
jobset, or its explicit absence. The gateway does not sort or filter handles. -/
public theorem history_iff {p n : String} (answer : (operation (.history p n)).Checked) :
    dispatch service (.history p n) s = .ok (.observed answer) t ↔
      service.history p n s = .ok (answer.map Subtype.val) t := by
  rw [dispatch_observed_iff]; simp only [operation, Operation.lookup, Option.mapM]
  refine ⟨?_, fun read => ⟨answer.map Subtype.val, read,
    by cases answer with | none => simp | some a => simp [a.property]⟩⟩
  rintro ⟨_ | h, read, checked⟩
  · cases answer <;> simp_all
  · by_cases hm : h.project = p ∧ h.name = n <;> simp [hm] at checked; cases answer <;> simp_all [Subtype.ext_iff]

/-- A returned run has the requested jobset, epoch and invocation. All
fields come from the service observation at that key. A missing run requires
a successful absence observation at that same key. -/
public theorem run_iff {p n epoch : String} {id : Nat} (answer : (operation (.run p n epoch id)).Checked) :
    dispatch service (.run p n epoch id) s = .ok (.observed answer) t ↔
      service.run p n epoch id s = .ok (answer.map fun x => x.1.val) t ∧
      answer.all (fun x => x.2 == service.logsEnabled) := by
  rw [dispatch_observed_iff]; simp only [operation, Operation.lookup, Option.mapM, detailCapabilities]
  refine ⟨?_, fun ⟨read, _⟩ => ⟨answer.map (·.1.val), read, by obtain _ | ⟨a, _⟩ := answer <;> [simp; simp_all [a.property]]⟩⟩
  rintro ⟨_ | d, read, checked⟩
  · cases answer <;> simp_all
  · by_cases hm : d.project = p ∧ d.name = n ∧ d.epoch = epoch ∧ d.run.id = id ∧
        ¬epoch.trimAscii.isEmpty = true ∧ d.validParent = true <;>
      obtain _ | ⟨a, _⟩ := answer <;> simp_all [Subtype.ext_iff]

variable {p n k : String} {f b : Bool} {runId : Nat} {epoch : Option String}

/-- A durable observation requires an actual registered response for
the same command, an explicit nonblank token, and any epoch to be nonblank. -/
public theorem registration_iff :
    dispatch service (.trigger p n f (some k)) s = .ok (.observed (.registered runId b epoch)) t ↔
      (¬ k.trimAscii.isEmpty = true) ∧
      (epoch.all (fun e => !e.trimAscii.isEmpty) = true) ∧
      service.trigger p n f (some k) s = .ok (.registered runId b epoch) t := by
  rw [dispatch_observed_iff]; simp only [operation, Operation.direct]
  refine ⟨?_, fun ⟨valid, validEpoch, read⟩ => ⟨.registered runId b epoch, read, by simp [valid, validEpoch]⟩⟩
  rintro ⟨raw, read, checked⟩
  cases raw <;> simp at checked
  rcases checked with ⟨⟨_, _⟩, rfl, rfl, rfl⟩
  simp_all

/-- An observed parity query comes directly from `service.parityQuery q` passing
`q.matchesResponse` (which enforces project, jobset, run, and `narInfo` hash scope). -/
public theorem parityQuery_iff {q : Hydra.Jobset.ParityQuery} (answer : (operation (.parityQuery q)).Checked) :
    dispatch service (.parityQuery q) s = .ok (.observed answer) t ↔
      service.parityQuery q s = .ok answer.val t := by
  rw [dispatch_observed_iff]; simp only [operation, Operation.verified]
  refine ⟨?_, fun read => ⟨answer.val, read, by simp [answer.property]⟩⟩
  rintro ⟨raw, read, checked⟩
  split at checked
  · cases checked; exact read
  · cases checked

/-- An observed parity control comes directly from `service.parityControl ctrl`. -/
public theorem parityControl_iff {ctrl : Hydra.Jobset.ParityControl}
    (answer : (operation (.parityControl ctrl)).Checked) :
    dispatch service (.parityControl ctrl) s = .ok (.observed answer) t ↔
      service.parityControl ctrl s = .ok answer t := by
  rw [dispatch_observed_iff]; simp only [operation, Operation.direct]
  exact ⟨fun ⟨raw, read, h⟩ => by cases h; exact read, fun read => ⟨answer, read, rfl⟩⟩

open Hydra.Controller.JobsetRunRegistry (Registry)

variable {first : DurableService} {old : Registry ByteArray ByteArray ByteArray ByteArray}
    {wake : DurableReceipt → BaseIO Bool}

/-- A matching lookup determines the checked replay and the receipt
passed to recovery, even if the first handler returned no registration. -/
private theorem replay_lookup {list read run} {r : Matched (p,n) k f}
    (uses : first.Uses old) (valid : ¬ k.trimAscii.isEmpty = true)
    (validEpoch : r.val.binding.producer.historyEpoch.all (fun e => !e.trimAscii.isEmpty) = true)
    (lookup : old.lookup (scopeBytes (p,n)) k.toUTF8 s = .ok (some run) t)
    (same : run.request.data = (forceBytes f).data)
    (decoded : Decodes (p,n) k run r.val) :
    first.register (p,n) k f s = .ok (.accepted r.val true) t ∧
    dispatch (first.gateway list read wake) (.trigger p n f (some k)) s =
      .ok (.observed (.registered run.attempt.invocation.toNat true r.val.binding.producer.historyEpoch)) (wake r.val t).state := by
  have accepted := register_retained valid (retained_of_lookup uses lookup same decoded)
  exact ⟨accepted, registration_iff.mpr ⟨valid, validEpoch,
    (registered_iff (service := first) (wake := wake) (project := p) (name := n)
      (force := f) valid).mpr ⟨r, t, accepted, by rw [decoded.attempt], rfl, rfl⟩⟩⟩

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
  exact (Protocol.JobsetRegistration.Promotion.projection issued scope).served_prefix_of_steps
    steps cut.served |>.subset saved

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
      r.val.binding.producer.historyEpoch.all (fun e => !e.trimAscii.isEmpty) = true →
      Decodes (p,n) token run r.val →
      dispatch (retry.gateway list read wake) (.trigger p n force (some token)) s =
        .ok (.observed (.registered run.attempt.invocation.toNat true r.val.binding.producer.historyEpoch)) (wake r.val t).state) := by
  rw [lookup_saved served saved] at lookup
  refine ⟨fun changed => ?_, fun same r validEpoch decoded =>
    (replay_lookup (list := list) (read := read) (wake := wake) (r := r) uses valid validEpoch lookup same decoded).2⟩
  rw [dispatch_outcome]
  simp only [gateway, conflict_of_lookup uses valid lookup changed]; rfl

/-- Protection associates every successful registration path, including
a lookup hit or a raced replay, with its exact raw row. -/
public def Protects (before : AuthorityPromotion.State Row) (first : DurableService) (old : Ledger)
    (p n token : String) (force replayed : Bool) (s : Token) : Prop :=
  ∀ run u, Recorded first old (p,n) token force replayed run s u →
    (token.toUTF8, run) ∈ before.protectedLog

end Hydra.Web.Http.ReadRecovery

namespace Hydra.Web.Http.Observation

open Hydra.Protocol.JobsetGateway Hydra.Protocol.AuthorityCall
open Hydra.Jobset (Service Command)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The handler result from this invocation's initial IO state. -/
public def dispatched (service : Service) (s : Token) : Observes :=
  fun c answer => ∃ t, dispatch service c s = .ok answer t

/-- Exactly the selected service operation determines the two communications.
A returned value passes through the command checks. An exception leaves
the caller with an unavailable response when the exchange completes. -/
public theorem endpoint_iff (service : Service) (s : Token) (c : Command) (old sent received : Value Command Result) :
    (∃ final, serviceLts.MTr (initial (dispatched service s) c old)
      [.com .client .service sent, .com .service .client received] final) ↔
      sent = .request c ∧
        ((∃ raw t, (operation c).invoke service s = .ok raw t ∧
            received = .response c (checkReply (detailCapabilities service) c raw)) ∨
         (∃ cause u, (operation c).invoke service s = .error cause u ∧ received = .response c .unavailable)) := by
  constructor
  · rintro ⟨final, trace⟩
    obtain ⟨_, _, _, _, rfl, _, rfl, ⟨_, done⟩, _⟩ := exchange_inv trace; rw [dispatch_outcome] at done; refine ⟨rfl, ?_⟩
    cases h : (operation c).invoke service s <;> rw [h] at done <;> cases done <;> [exact .inl ⟨_, _, rfl, rfl⟩; exact .inr ⟨_, _, rfl, rfl⟩]
  · rintro ⟨rfl, (⟨raw, t, ok, rfl⟩ | ⟨_, _, failed, rfl⟩)⟩
    · obtain ⟨_, run, _⟩ := service_trace (answers := dispatched service s) (request := c)
        (reply := checkReply (detailCapabilities service) c raw) ⟨t, by rw [dispatch_outcome, ok]⟩ old
      exact ⟨_, run⟩
    · obtain ⟨_, run, _⟩ := service_trace (answers := dispatched service s) (request := c)
        (reply := .unavailable) ⟨_, by rw [dispatch_outcome, failed]⟩ old
      exact ⟨_, run⟩

/-- Another frontend using the same checked handler and service in the same
initial state has the same one-call trace language, allowing reply loss.
Only the error reporter varies. -/
public theorem callerTraces_eq (service : Service) (s : Token) (report : IO.Error → IO Unit) :
    callerTraces (replies service report s) = callerTraces (dispatched service s) :=
  congrArg callerTraces <| funext fun c => funext fun answer => propext <| by
    unfold replies dispatched; simp only [dispatch_outcome, handle_outcome]
    cases (operation c).invoke service s <;> simp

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

/-- The wire shape keeps an absent epoch distinct from an addressable run. -/
public theorem registered_payload (id : Nat) (replayed : Bool) (epoch : Option String) :
    Trigger.reply (.registered id replayed epoch) =
      (.accepted, Json.mkObj ([("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)] ++
        epoch.toList.map fun e => ("epoch", toJson e))) := by cases epoch <;> rfl

private theorem registered_reply {answer : Jobset.TriggerResult} {id : Nat} {replayed : Bool}
    {epoch : Option String} :
    Trigger.reply answer = Trigger.reply (.registered id replayed epoch) ↔
      answer = .registered id replayed epoch := by
  refine ⟨fun h => ?_, fun e => by rw [e]⟩
  cases answer with
  | accepted _ _ => cases epoch <;> cases (congrArg (fun x => x.2.getObjVal? "durable") h : Except.error _ = Except.ok _)
  | registered other r otherEpoch =>
    have f {k} := congrArg (fun x => x.2.getObjVal? k) h
    have run : (Except.ok (.num ⟨other, 0⟩) : Except String Json) = .ok (.num ⟨id, 0⟩) := by
      cases otherEpoch <;> cases epoch <;> exact f (k := "runId")
    have bit : (Except.ok (.bool r) : Except String Json) = .ok (.bool replayed) := by
      cases otherEpoch <;> cases epoch <;> exact f (k := "replayed")
    have ep : otherEpoch = epoch := by
      cases otherEpoch <;> cases epoch
      · rfl
      · cases (f (k := "epoch") : Except.error _ = .ok _)
      · cases (f (k := "epoch") : Except.ok _ = .error _)
      · cases (f (k := "epoch") : Except.ok (Json.str _) = .ok (Json.str _)); rfl
    simp at run bit; rw [Int.ofNat.inj run, bit, ep]
  | _ => cases epoch <;> cases h

/-- The durable 202 carries exactly the checked invocation, replay bit and
optional epoch, including a legacy registration with no public handle. -/
public theorem submit_registered_iff {p n : String} {bytes : ByteArray} {id : Nat} {replayed : Bool}
    {epoch : Option String} :
    Trigger.submit service p n bytes s = .ok (Trigger.reply (.registered id replayed epoch)) t ↔
      ∃ force token, Trigger.decode bytes = .ok (force, token) ∧
        dispatch service (.trigger p n force token) s = .ok (.observed (.registered id replayed epoch)) t := by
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

end Requests

end Hydra.Web.Http.Observation
