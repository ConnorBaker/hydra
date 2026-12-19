module

public import HydraJobsetSession.Protocol.JobsetGateway.Service
public import HydraWebGatewayLaws.Http.Observation
import HydraFoundationProof.WP
import all HydraJobsetApi.Protocol.JobsetGateway.Core
import all HydraJobsetLaws.Protocol.JobsetGateway.Handler
import all HydraJobsetSession.Protocol.JobsetGateway
import all HydraJobsetSession.Protocol.JobsetGateway.Service
import all HydraWebGatewayLaws.Http.Observation
import all HydraWebLocal.Http
import all Lean.Data.Json.Basic

/-! Logical service results at the two projected gateway endpoints. -/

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

/-- Compare one operations or latest-steps read on two services. The
only visible distinction on failure is unavailability. -/
public theorem status_replacement_iff {c : Command} (status : c = .operations ∨ c = .steps)
    (replacement original : Service) (s t : Token) :
    callerTraces (dispatched replacement s) c ⊆ callerTraces (dispatched original t) c ↔
      (match operation replacement c s with
        | .ok raw _ => some raw
        | .error .. => none) =
      (match operation original c t with
        | .ok raw _ => some raw
        | .error .. => none) := by
  rw [callerTraces_subset_iff _ _ _ (.command c)]
  simp only [endpoint_iff, dispatched, dispatch_outcome]
  cases operation replacement c s <;> cases operation original c t <;>
    rcases status with rfl | rfl <;> simp [checkReply]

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
  have exception : operation service c s = .error cause u := failed
  refine ⟨(exchange_trace admissible c old (.observed none) True.intro).imp (fun _ h => h.1),
    (endpoint_iff service s c old _ _).mpr ⟨rfl, .inr ⟨_, _, exception, rfl⟩⟩, ?_⟩
  intro observed
  obtain ⟨_, (⟨_, _, ok, _⟩ | ⟨_, _, _, bad⟩)⟩ := (endpoint_iff service s c old _ _).mp observed
  · rw [exception] at ok
    cases ok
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
    rw [dispatch_outcome]
    simp [operation, c, invoke, read, checkReply, checkedRun, wrong]
  refine ⟨(exchange_trace (dispatched service s) c old .unavailable ⟨t, failed⟩).imp
    (fun _ h => h.1), ?_⟩
  intro answer seen
  obtain ⟨_, delivered⟩ := seen.2 (.observed answer) (by simp)
  rw [failed] at delivered
  cases delivered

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
  by_cases valid : toString id = segment ∧ ¬epoch.trimAscii.isEmpty = true
  · obtain ⟨rfl, epochOk⟩ := valid
    simp only [Bool.not_eq_true] at epochOk
    simp only [epochOk, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false]
    have io_bind_ok {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token} :
        (x >>= f) u = .ok b v ↔ ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
      open Hydra.WP Std.WP in
      constructor
      · intro h; set_option experimental.vcgen true in apply Triple.of_ok h; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
      · rintro ⟨a, w, hx, hf⟩; exact Hydra.WP.EIO.bind_of_ok _ hx ▸ hf
    rw [io_bind_ok]
    constructor
    · rintro ⟨response, u, called, rendered⟩
      cases response with
      | unavailable =>
        exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in
          apply Triple.of_ok rendered; vcgen; simp_all
      | observed response =>
        cases response with
        | none =>
          exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in
            apply Triple.of_ok rendered; vcgen; simp_all
        | some detail =>
          obtain ⟨answer, logs⟩ := detail
          have hok : (Std.Http.Status.ok, if logs then (toJson answer.val).setObjVal! "logsEnabled" true else toJson answer.val) =
              (Std.Http.Status.ok, payload) ∧ u = t := by
            simp only [withLogFlag] at rendered
            open Hydra.WP Std.WP in set_option experimental.vcgen true in
              apply Triple.of_ok rendered; vcgen <;> simp_all
          obtain ⟨hpair, rfl⟩ := hok
          exact ⟨trivial, by simp, _, _, called, (Prod.mk.inj hpair).2.symm⟩
    · rintro ⟨_, _, answer, logs, called, rfl⟩
      refine ⟨_, _, called, ?_⟩
      simp only [withLogFlag]
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.ok_of; vcgen
  · have invalid : epoch.trimAscii.isEmpty || toString id != segment := by
      simp only [Bool.or_eq_true, bne_iff_ne]
      tauto
    simp only [invalid, ite_true]
    constructor
    · intro bad
      exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok bad; vcgen; simp_all
    · exact fun h => (valid ⟨h.1, h.2.1⟩).elim

private theorem registered_reply {answer : Jobset.TriggerResult} {id : Nat} {replayed : Bool} :
    Trigger.reply answer = Trigger.reply (.registered id replayed) ↔
      answer = .registered id replayed := by
  refine ⟨fun h => ?_, fun e => by rw [e]⟩
  cases answer with
  | accepted other reused =>
    have flag := congrArg (fun r => r.2.getObjVal? "durable") h
    change Except.error _ = Except.ok _ at flag
    cases flag
  | registered other r =>
    have run := congrArg (fun x => x.2.getObjVal? "runId") h
    have bit := congrArg (fun x => x.2.getObjVal? "replayed") h
    change (Except.ok (.num ⟨other, 0⟩) : Except String Json) = .ok (.num ⟨id, 0⟩) at run
    change (Except.ok (.bool r) : Except String Json) = .ok (.bool replayed) at bit
    simp at run bit
    rw [Int.ofNat.inj run, bit]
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
  | error problem =>
    simp [Trigger.submit, parsed, Trigger.reply]
    intro h
    exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok h; vcgen; simp_all
  | ok data =>
    obtain ⟨force, token⟩ := data
    simp only [Trigger.submit, parsed]
    have io_bind_ok {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token} :
        (x >>= f) u = .ok b v ↔ ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
      open Hydra.WP Std.WP in
      constructor
      · intro h; set_option experimental.vcgen true in apply Triple.of_ok h; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
      · rintro ⟨a, w, hx, hf⟩; exact Hydra.WP.EIO.bind_of_ok _ hx ▸ hf
    rw [io_bind_ok]
    simp only [Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨answer, u, done, same⟩
      cases answer with
      | unavailable =>
        exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in
          apply Triple.of_ok same; vcgen; simp_all [Trigger.reply]
      | observed result =>
        have hok : Trigger.reply result = Trigger.reply (.registered id replayed) ∧ u = t := by
          open Hydra.WP Std.WP in set_option experimental.vcgen true in
            apply Triple.of_ok same; vcgen <;> simp_all
        obtain ⟨hrep, rfl⟩ := hok
        obtain rfl := registered_reply.mp hrep
        exact ⟨_, _, ⟨rfl, rfl⟩, done⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, done⟩
      refine ⟨_, _, done, ?_⟩
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.ok_of; vcgen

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
  rw [callerTraces_eq]
  constructor
  · rintro ⟨u, sent⟩
    obtain ⟨force, key, decoded, called⟩ := submit_registered_iff.mp sent
    cases key with
    | none =>
      rw [dispatch_outcome] at called
      simp only [operation, invoke] at called
      cases result : service.trigger p n force none s with
      | error => rw [result] at called; cases called
      | ok answer v =>
        rw [result] at called
        cases answer <;> simp [checkReply, checkedTrigger] at called
    | some key =>
      have seen : dispatched service s (.trigger p n force (some key)) (.observed (.registered id replayed)) :=
        ⟨_, called⟩
      refine ⟨force, key, decoded, ⟨⟨_, response_trace _⟩, by simpa using seen⟩,
        ⟨⟨_, cut_trace _⟩, by simp⟩, ?_⟩
      intro reused localTrace
      obtain ⟨_, other⟩ := localTrace.2 (.observed (.accepted id reused)) (by simp)
      rw [called] at other
      cases other
  · rintro ⟨force, key, decoded, ⟨_, visible⟩, _, _⟩
    obtain ⟨u, called⟩ := visible (.observed (.registered id replayed)) (by simp)
    exact ⟨u, submit_registered_iff.mpr ⟨_, _, decoded, called⟩⟩

/-- A decoding error returns the decoder's 400 payload before dispatch. -/
public theorem submit_rejected {p n : String} {bytes : ByteArray} {reason : Json}
    (invalid : Trigger.decode bytes = .error reason) :
    Trigger.submit service p n bytes s = .ok (.badRequest, reason) s := by
  simp only [Trigger.submit, invalid]
  open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)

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

private def selectRun? (p n : String) (index : Nat) (runs : Array Jobset.RunHandle) :
    Option Command := do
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
    obtain ⟨e, i⟩ := handle
    cases e with
    | none => simp [selectRun?, selected]
    | some e =>
      by_cases blank : e.trimAscii.isEmpty = true <;>
        simp [selectRun?, selected, blank, guard] <;> rintro rfl _ <;> simpa using blank

private theorem selected_iff {p n epoch : String} {id index : Nat}
    (answer : Result (.history p n)) :
    followRun? index (.result (.history p n) answer) = some (.run p n epoch id) ↔
      ∃ h : { h : Jobset.History // h.project = p ∧ h.name = n },
        answer = .observed (some h) ∧
        h.val.runs[index]? = some ⟨some epoch, id⟩ ∧ ¬epoch.trimAscii.isEmpty = true := by
  cases answer with
  | unavailable => simp [followRun?]
  | observed reply =>
    cases reply with
    | none => simp [followRun?]
    | some h => simp [followRun?, selectRun_iff]

private theorem run_exchange_iff {service : Service} {t : Token}
    {p n epoch : String} {id : Nat} (answer : Reply (.run p n epoch id)) (old : Value) :
    let run := Command.run p n epoch id
    (∃ final, (endpointLts (dispatched service t)).MTr (initial run old)
      [.com .caller .gateway (Value.command run),
       .com .gateway .caller (Value.result run (.observed answer))] final) ↔
      ∃ v, service.run p n epoch id t = .ok (answer.map fun x => x.1.val) v ∧
        answer.all (fun x => x.2 == service.logsEnabled) := by
  intro run
  constructor
  · rintro ⟨_, trace⟩
    obtain ⟨_, _, _, _, _, _, eq, ⟨v, read⟩, _⟩ := exchange_inv trace
    cases eq
    exact ⟨v, (run_iff answer).mp read⟩
  · rintro ⟨v, read⟩
    exact (exchange_trace (dispatched service t) run old (.observed answer)
      ⟨v, (run_iff answer).mpr read⟩).imp (fun _ h => h.1)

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
  intro query run
  constructor
  · rintro ⟨received, listed, final, history, selection, lookup⟩
    obtain ⟨_, _, _, _, _, response, rfl, ⟨u, seen⟩, stored, _⟩ := exchange_inv history
    rw [stored] at selection
    obtain ⟨h, rfl, member, valid⟩ := (selected_iff response).mp selection
    exact ⟨⟨h.val, u, (history_iff _).mp seen, h.property.1, h.property.2, member⟩,
      valid, (run_exchange_iff answer next).mp ⟨final, lookup⟩⟩
  · rintro ⟨⟨h, u, seen, hp, hn, member⟩, valid, v, read⟩
    let reply : Reply query := some ⟨h, hp, hn⟩
    obtain ⟨listed, history, stored, _⟩ := exchange_trace (dispatched first s) query old
      (.observed reply) ⟨u, (history_iff reply).mpr seen⟩
    obtain ⟨final, lookup⟩ :=
      (run_exchange_iff (service := second) (t := t) answer next).mpr ⟨v, read⟩
    refine ⟨_, listed, final, history, ?_, lookup⟩
    rw [stored]
    exact (selected_iff _).mpr ⟨⟨h, hp, hn⟩, rfl, member, valid⟩

/-- A delivered page result, including expiration, is the service's result
at that exact continuation and width. -/
public theorem historyPage_iff {service : Service} {s t : Token} {p n : String}
    {cursor : Option Jobset.HistoryCursor} {limit : Nat}
    (answer : Reply (.historyPage p n cursor limit)) :
    dispatch service (.historyPage p n cursor limit) s = .ok (.observed answer) t ↔
      service.historyPage p n cursor limit s = .ok answer.val t := by
  rw [dispatch_outcome]
  simp only [operation, invoke]
  cases service.historyPage p n cursor limit s with
  | error => simp
  | ok raw u =>
    simp only [checkReply]
    split
    · simp [Subtype.ext_iff]
    · have diff : raw ≠ answer.val := by rintro rfl; exact ‹¬_› answer.property
      simp [diff]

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
  intro query run
  let response : Reply query := ⟨.page page, valid⟩
  constructor
  · rintro ⟨listed, final, trace, picked, lookup⟩
    obtain ⟨_, _, _, _, _, _, eq, ⟨u, done⟩, stored, _⟩ := exchange_inv trace
    cases eq
    rw [stored] at picked
    exact ⟨⟨u, (historyPage_iff response).mp done⟩, selectRun_iff.mp picked,
      (run_exchange_iff answer next).mp ⟨final, lookup⟩⟩
  · rintro ⟨⟨u, done⟩, picked, read⟩
    obtain ⟨listed, trace, stored, _⟩ := exchange_trace (dispatched first s) query old
      (.observed response) ⟨u, (historyPage_iff response).mpr done⟩
    obtain ⟨final, lookup⟩ :=
      (run_exchange_iff (service := second) (t := t) answer next).mpr read
    exact ⟨listed, final, trace, by rw [stored]; exact selectRun_iff.mpr picked, lookup⟩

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
  intro query
  have checked : jobPageMatches p n job cursor limit (.page page) ↔
      page.history.project = p ∧ page.history.name = n ∧ page.job = job ∧
      page.valid cursor limit := by simp [jobPageMatches, and_assoc]
  constructor
  · rintro ⟨valid, final, trace⟩
    obtain ⟨hp, hn, hj, shape⟩ := checked.mp valid
    refine ⟨hp, hn, hj, shape, ?_⟩
    obtain ⟨_, _, _, _, _, _, eq, ⟨t, done⟩, _⟩ := exchange_inv trace
    cases eq
    rw [dispatch_outcome] at done
    simp only [operation, query, invoke] at done
    cases seen : service.jobPage p n job cursor limit s with
    | error => rw [seen] at done; cases done
    | ok raw u =>
      rw [seen] at done
      simp only [checkReply] at done
      split at done <;> cases done
      exact ⟨_, rfl⟩
  · rintro ⟨hp, hn, hj, shape, t, read⟩
    have valid := checked.mpr ⟨hp, hn, hj, shape⟩
    refine ⟨valid, (exchange_trace (dispatched service s) query old
      (.observed ⟨.page page, valid⟩) ?_).imp (fun _ h => h.1)⟩
    refine ⟨t, ?_⟩
    rw [dispatch_outcome]
    simp [operation, query, invoke, read, checkReply, valid]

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
  rw [endpoint_iff]
  simp only [operation, invoke, Service.log]
  cases service.logReader with
  | none =>
    have disabled : (pure none : IO (Option Jobset.LogObservation)) s = .ok none s := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
    simp [disabled, checkReply]
  | some reader =>
    cases result : reader key s with
    | error => simp [result]
    | ok raw t =>
      cases raw with
      | none => cases answer <;> simp [result, checkReply]
      | some item =>
        by_cases good : logMatches key item
        · cases answer <;> simp [result, checkReply, good, Subtype.ext_iff]
          exact eq_comm
        · cases answer with
          | none => simp [result, checkReply, good]
          | some log =>
            have other : item ≠ log.val := by rintro rfl; exact good log.property
            simp [result, checkReply, good, other]

/-- Changing either advertised capability distinguishes a present jobset read. -/
private theorem capabilities_visible {service other : Service} {s t : Token} (u : Token)
    {p n : String} (detail : { d : Jobset.Detail // d.project = p ∧ d.name = n })
    (read : service.read p n s = .ok (some detail.val) t)
    (changed : detailCapabilities service ≠ detailCapabilities other) :
    ¬ callerTraces (dispatched service s) (.read p n) ⊆
      callerTraces (dispatched other u) (.read p n) := by
  let answer : Result (.read p n) := .observed (some (detail, detailCapabilities service))
  have seen : dispatched service s (.read p n) answer :=
    ⟨t, (detail_iff (detail, detailCapabilities service)).mpr ⟨read, rfl⟩⟩
  intro compatible
  have possible : [.request, .response answer] ∈ callerTraces (dispatched service s) (.read p n) :=
    ⟨⟨_, response_trace _⟩, by simpa using seen⟩
  obtain ⟨_, done⟩ := (compatible possible).2 answer (by simp)
  exact changed ((detail_iff (detail, detailCapabilities service)).mp done).2

/-- Changing log support is visible on a present jobset even when both
gateways answer every log request with absence. -/
public theorem log_support_visible {service other : Service} {s t : Token} (u : Token)
    {p n : String} (detail : { d : Jobset.Detail // d.project = p ∧ d.name = n })
    (read : service.read p n s = .ok (some detail.val) t)
    (changed : service.logsEnabled ≠ other.logsEnabled) :
    ¬ callerTraces (dispatched service s) (.read p n) ⊆
      callerTraces (dispatched other u) (.read p n) := by
  exact capabilities_visible (other := other) u detail read fun same =>
    changed (congrArg DetailCapabilities.logsEnabled same)

/-- A present jobset distinguishes a mounted restart handler from no handler,
even if every restart request returns a conflict on both services. -/
public theorem restart_support_visible {service other : Service} {s t : Token} (u : Token)
    {p n : String} (detail : { d : Jobset.Detail // d.project = p ∧ d.name = n })
    (read : service.read p n s = .ok (some detail.val) t)
    (changed : service.restart.isSome ≠ other.restart.isSome) :
    ¬ callerTraces (dispatched service s) (.read p n) ⊆
      callerTraces (dispatched other u) (.read p n) := by
  exact capabilities_visible (other := other) u detail read fun same =>
    changed (congrArg DetailCapabilities.restartEnabled same)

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
    · simp [checkReply, valid]
      exact fun _ => eq_comm
    · simp [checkReply, valid]
      rintro h rfl
      exact valid h

end Hydra.Web.Http.Observation
