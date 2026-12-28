module

public import HydraWebGatewayLaws.Http.Endpoint
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Jobsets.ScheduledRead
public import HydraWeb.Jobsets.IetsDurableEvaluator
import HydraWebGatewayLaws.Http.AsyncBridge
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWebGatewayLaws.Http.Historical
import all HydraWebGatewayLaws.Jobsets.ReadObservation
import all HydraWebGatewayLaws.Jobsets.ScheduledRead
import all HydraWebLocal.Http
import all HydraWeb.Jobsets.Durable
import all HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import all HydraWeb.Jobsets.IetsDurableEvaluator
import all HydraWeb.Jobsets.DurableEvaluator

/-! Trigger/historical attribution across replacement gateways and the ordinary
browser POST continuation. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller.JobsetRunRegistry (Run Registry)
open Hydra.Protocol.JobsetRegistryRead (observe invocation Snapshot)
open Hydra.Protocol.JobsetRegistration
open Hydra.Evaluator.Journal (Attempt)
open DurableService Hydra.Web.Http.ReadRecovery
open Hydra.Web.Http.Observation (registration_iff run_iff submit_registered_iff)
open Hydra.Web.Http (dispatch)
open Hydra.WP

local notation "Raw" => Run ByteArray ByteArray
local notation "View" => Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Port" => Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "Issued" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray → Attempt → Prop

section History

variable {issued : Issued} {before : Log} {view : View} {scope : ByteArray} {key : ByteArray} {run : Raw}

/-- A protected invocation can be sought by its numeric predecessor,
even when that predecessor was never registered in the queried scope. -/
private theorem protected_page (served : Serves issued before scope view)
    (saved : (key, run) ∈ before.protectedLog) :
    observe view (.page scope (run.attempt.invocation.toNat - 1).toUInt64 1) = #[(key, run)] := by
  have found := Hydra.Web.Http.ReadRecovery.member served saved
  have ordered := view.ordered scope; obtain ⟨prior, _, split⟩ := List.mem_iff_append.mp found; rw [split] at ordered
  have cursor : (run.attempt.invocation.toNat - 1).toUInt64.toNat = invocation (key, run) - 1 :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ..) run.attempt.invocation.toNat_lt_size)
  have skipped : (prior.filter fun row => decide (invocation (key, run) - 1 < invocation row)) = [] :=
    List.filter_eq_nil_iff.mpr fun row mem h => by
      have := (List.pairwise_append.mp ordered).2.2 row mem (key, run) (by simp)
      have := of_decide_eq_true h; have := view.positive scope _ found; omega
  have keep : invocation (key, run) - 1 < invocation (key, run) := by have := view.positive scope _ found; omega
  simp [observe, Hydra.Semantics.KeysetScan.page, Hydra.Semantics.KeysetScan.pending, split, List.filter_append, cursor, skipped, keep]

variable {service : DurableService} {registry : Port} {s t : World} {p n token : String} {r : DurableReceipt}

private theorem singleton (uses : service.Uses registry) (decoded : Decodes (p, n) token run r) {after : UInt64}
    (raw : registry.page (scopeBytes (p, n)) after 1 s = .ok #[(token.toUTF8, run)] t) :
    service.inventoryPage (p, n) after 1 s = .ok #[r] t := by
  cases uses; unfold inventoryPage readReceipt; erw [EIO.bind_of_ok _ raw]
  have utf : String.fromUTF8? token.toUTF8 = some token := by simp [String.fromUTF8?, token.isValidUTF8]
  have one : readReceipt (p, n) (token.toUTF8, run) t = .ok r t := by unfold readReceipt; simp only [utf]; exact decoded.2 t
  simp [Array.mapM, Array.mapM.map]; exact EIO.map_of_ok (fun a => #[a]) one

/-- For the invocation returned by the trigger, a present historical
answer uses the exact receipt passed to reconciliation. The run handler
checks the epoch against that receipt. The trigger returns only the
invocation and replay flag. The registry page and the trigger may be
served by different adapters. -/
public theorem trigger_history {first front : Jobset.Service} {old current : Port}
    {initial replacement : DurableService} {wake jobs reader}
    {force replayed : Bool} {id : Nat} {a b c : World} {epoch : String} {answer logs}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (triggered : dispatch first (.trigger p n force (some token)) s = .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view) (opened : replacement.Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = replacement.readHistory jobs reader)
    (returned : dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, logs))) c) :
    ∃ (r : Matched (p, n) token force) (run : Raw) (u : World) (shown : Displayed r.val),
      initial.register (p, n) token force s = .ok (.accepted r.val replayed) u ∧
      initial.Recorded old (p, n) token force replayed run s u ∧
      Decodes (p, n) token run r.val ∧ (wake r.val u).state = t ∧ r.val.attempt.invocation.toNat = id ∧
      current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a = .ok #[(token.toUTF8, run)] b ∧
      replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok #[r.val] b ∧
      r.val.binding.producer.historyEpoch = some epoch ∧
      replacement.readHistory jobs reader p n epoch id a = .ok (some answer.val) c ∧
      reader r.val b = .ok shown c ∧
      answer.val = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩ := by
  obtain ⟨valid, _, call⟩ := registration_iff.mp triggered; rw [start] at call
  obtain ⟨r, u, registered, number, _, woke⟩ := (registered_iff valid).mp call
  obtain ⟨run, recorded, decoded⟩ := register_recorded uses registered
  have hit := protected_page serving (covered _ _ recorded)
  rw [← decoded.attempt, number] at hit; rw [hit] at page
  have exactPage := singleton opened decoded page
  have read := ((run_iff _).mp returned).1; rw [route] at read
  obtain ⟨_, _, _, _, _, _, shown, lookup, found, _, issuedEpoch, display, detail⟩ := history_iff.mp read
  rw [exactPage] at lookup; cases lookup; cases found
  exact ⟨r, run, u, shown, registered, recorded, decoded, woke, number, page, exactPage, issuedEpoch, read, display, detail⟩

open Hydra.Web.Http Hydra.Web.Http.Observation Hydra.Protocol.JobsetGateway

private theorem exact_lookup {expected : Option Bool} {body : ByteArray}
    {front : Jobset.Service} {epoch : String}
    (via : @Jobset.Service.lookupTrigger front = fun p n k f => service.lookupTrigger p n k f)
    (parse : Trigger.decodeLookup body = .ok (token, expected))
    (valid : ¬ token.trimAscii.isEmpty = true) (uses : service.Uses registry)
    (hit : registry.lookup (scopeBytes (p, n)) token.toUTF8 s = .ok (some run) t)
    (decoded : Decodes (p, n) token run r)
    (plain : r.restart = none) (era : r.binding.producer.historyEpoch = some epoch)
    (nonblank : ¬ epoch.trimAscii.isEmpty = true) :
    Trigger.lookup front p n body s = .ok
      (if expected.any (fun f => run.request.data != (forceBytes f).data) then Trigger.reply .triggerConflict else
       (.ok, Lean.toJson (Jobset.TriggerResult.registered run.attempt.invocation.toNat true (some epoch)))) t := by
  have answer : front.lookupTrigger p n token expected s =
      .ok (some (if expected.any (fun f => run.request.data != (forceBytes f).data) then .triggerConflict else
        .registered run.attempt.invocation.toNat true (some epoch))) t := by
    cases uses; rw [via]; simp only [lookupTrigger, valid, Bool.false_eq_true, ↓reduceIte]
    erw [EIO.bind_of_ok _ hit]; dsimp only; rw [EIO.bind_of_ok _ (decoded.2 t)]
    simp only [plain, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, forceBytes, era, decoded.attempt]
    split <;> rename_i test <;> simp [test, EIO.pure_eq]
  have seen : dispatch front (.lookupTrigger p n token expected) s = .ok (.observed
      (some (if expected.any (fun f => run.request.data != (forceBytes f).data) then .triggerConflict else
        .registered run.attempt.invocation.toNat true (some epoch)))) t := by
    apply dispatch_observed_iff.mpr; refine ⟨_, answer, ?_⟩
    split <;> simp [operation, Operation.direct, valid, nonblank]
  simp only [Trigger.lookup, parse]; erw [EIO.bind_of_ok _ seen]
  split_ifs <;> exact EIO.pure_eq _ _

private theorem saved_commit {generation : Nat}
    (commit : Promotion.Commit issued scope before generation (key, run)) :
    (key, run) ∈ commit.protectedState.protectedLog := by
  change _ ∈ (before.append generation [(key, run)]).writer.observation
  rw [Promotion.appended commit]; simp

/-- Recover the protected commitment even if the original Ensure reply was
lost. Each read may use its own later cut; intervening triggers and promotions
need not leave `latest` unchanged. No call to `trigger`, Ensure or wake. -/
public theorem protected_handle {front : Jobset.Service} {epoch : String} {generation : Nat}
    {expected : Option Bool} {body : ByteArray} {pages : View} {u v : World}
    (commit : Promotion.Commit issued (scopeBytes (p, n)) before generation (token.toUTF8, run))
    (valid : ¬ token.trimAscii.isEmpty = true) (decoded : Decodes (p, n) token run r)
    (plain : r.restart = none) (era : r.binding.producer.historyEpoch = some epoch)
    (nonblank : ¬ epoch.trimAscii.isEmpty = true)
    (via : @Jobset.Service.lookupTrigger front = fun p n k f => service.lookupTrigger p n k f)
    (parse : Trigger.decodeLookup body = .ok (token, expected)) (uses : service.Uses registry)
    (serving : Serves issued commit.protectedState (scopeBytes (p, n)) view)
    (lookup : registry.lookup (scopeBytes (p, n)) token.toUTF8 s =
      .ok (observe view (.lookup (scopeBytes (p, n)) token.toUTF8)) t)
    (retained : Serves issued commit.protectedState (scopeBytes (p, n)) pages)
    (page : registry.page (scopeBytes (p, n)) (run.attempt.invocation.toNat - 1).toUInt64 1 u =
      .ok (observe pages (.page (scopeBytes (p, n)) (run.attempt.invocation.toNat - 1).toUInt64 1)) v) :
    issued ⟨⟨(scopeBytes (p, n), token.toUTF8), run.request⟩, run.binding⟩ run.attempt ∧
    token.toUTF8 ∉ before.writer.observation.map Prod.fst ∧
    Trigger.lookup front p n body s = .ok
      (if expected.any (fun f => run.request.data != (forceBytes f).data) then Trigger.reply .triggerConflict else
       (.ok, Lean.toJson (Jobset.TriggerResult.registered run.attempt.invocation.toNat true (some epoch)))) t ∧
    service.inventoryPage (p, n) (run.attempt.invocation.toNat - 1).toUInt64 1 u = .ok #[r] v := by
  have saved := saved_commit commit
  rw [lookup_saved serving saved] at lookup; rw [protected_page retained saved] at page
  exact ⟨commit.origin.1, commit.origin.2, exact_lookup via parse valid uses lookup decoded plain era nonblank,
    singleton uses decoded page⟩

/-- A fresh durable 202 with a public epoch identifies the exact submitted
candidate, including the force bytes; no inference about HTTP delivery. -/
public theorem fresh_handle {front : Jobset.Service} {body : ByteArray} {force : Bool}
    {id : Nat} {epoch : String} {wake}
    (via : @Jobset.Service.trigger front = service.trigger wake) (uses : service.Uses registry)
    (parse : Trigger.decode body = .ok (force, some token))
    (accepted : Trigger.submit front p n body s = .ok (Trigger.reply (.registered id false (some epoch))) t) :
    ∃ (r : Matched (p, n) token force) (run : Raw) (u : World),
      Recorded service registry (p, n) token force false run s u ∧ Decodes (p, n) token run r.val ∧
      r.val.attempt.invocation.toNat = id ∧ r.val.binding.producer.historyEpoch = some epoch ∧
      (wake r.val u).state = t := by
  simp only [Trigger.submit, parse] at accepted
  obtain ⟨result | _, _, seen, done⟩ := EIO.bind_ok accepted
  · obtain ⟨same, rfl⟩ := EIO.pure_ok done
    rw [registered_reply.mp same] at seen
    obtain ⟨valid, _, call⟩ := registration_iff.mp seen; rw [via] at call
    obtain ⟨r, u, registered, number, era, woke⟩ := (registered_iff valid).mp call
    obtain ⟨run, recorded, decoded⟩ := register_recorded uses registered
    exact ⟨r, run, u, recorded, decoded, number, era, woke⟩
  · cases (EIO.pure_ok done).1

/-- Lookup cannot silently retry registration. Invalid bodies never reach
the service, and even a well-formed request cannot expose a fresh receipt
or one with a blank epoch as a recovered handle. -/
public theorem lookup_refusals (front : Jobset.Service) (p n : String) (body : ByteArray) (s : World) :
    (∀ err, Trigger.decodeLookup body = .error err → Trigger.lookup front p n body s = .ok (.badRequest, err) s) ∧
    (∀ k f id replayed epoch t, Trigger.decodeLookup body = .ok (k, f) →
      front.lookupTrigger p n k f s = .ok (some (.registered id replayed epoch)) t →
      (replayed = false ∨ ∃ e, epoch = some e ∧ e.trimAscii.isEmpty) →
      ∃ payload, Trigger.lookup front p n body s = .ok (.internalServerError, payload) t) := by
  constructor
  · intro err parse; simp only [Trigger.lookup, parse, EIO.pure_eq]
  · intro k f id replayed epoch t parse read bad
    have unavailable : dispatch front (.lookupTrigger p n k f) s = .ok .unavailable t := by
      rw [dispatch_outcome]
      rcases bad with rfl | ⟨e, rfl, blank⟩ <;> simp [operation, Operation.direct, checkReply, *]
    simp only [Trigger.lookup, parse]; erw [EIO.bind_of_ok _ unavailable]
    exact ⟨_, EIO.pure_eq _ _⟩

/-- A canonical historical GET has two distinguishable *internal* routes to
HTTP 500. Neither identifies a publication effect. Preserve the underlying
observation and classification along with the returned response. -/
public theorem historical_failure {front : Jobset.Service} {epoch segment : String} {id : Nat} {payload : Lean.Json}
    (parsed : segment.toNat? = some id) (canonical : toString id = segment) (valid : ¬epoch.trimAscii.isEmpty = true)
    (failed : Historical.read front p n epoch segment s = .ok (.internalServerError, payload) t) :
    let cmd := Jobset.Command.run p n epoch id
    (∃ cause u, front.run p n epoch id s = .error cause u ∧ ((reportCommandFailure cmd cause).toBaseIO u).state = t) ∨
    ∃ detail, front.run p n epoch id s = .ok (some detail) t ∧ ¬Jobset.RunDetail.corresponds p n epoch id detail := by
  simp only [Historical.read, parsed, canonical, bne_self_eq_false, valid, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte] at failed
  obtain ⟨reply, u, invoked, rendered⟩ := EIO.bind_ok failed
  rcases reply with (_ | _) | _
  · cases (EIO.pure_ok rendered).1
  · cases (EIO.pure_ok rendered).1
  obtain ⟨_, rfl⟩ := EIO.pure_ok rendered
  rw [dispatch_outcome] at invoked
  simp only [operation, Operation.lookup] at invoked
  cases observed : front.run p n epoch id s with
  | error e v => rw [observed] at invoked; cases invoked; exact .inl ⟨_, _, rfl, rfl⟩
  | ok raw v =>
    rw [observed] at invoked
    cases raw with
    | none => cases invoked
    | some detail =>
      simp only [checkReply, operation, Operation.lookup, Option.mapM] at invoked
      split at invoked <;> cases invoked
      exact .inr ⟨_, rfl, by assumption⟩

/-- The command labels, unlike arbitrary provider exception text, do not
depend on the token. Historical diagnostics retain the exact coordinates. -/
public theorem diagnostic_keys (p n token token' epoch : String) (id : Nat) (force : Bool) :
    (operation (.trigger p n force (some token))).describe false =
      (operation (.trigger p n force (some token'))).describe false ∧
    (operation (.lookupTrigger p n token)).describe false = (operation (.lookupTrigger p n token')).describe false ∧
    (operation (.run p n epoch id)).describe false = s!"run {Operation.scope p n false} epoch={epoch} id={id}" := by
  exact ⟨rfl, rfl, rfl⟩

local notation "EvaluatorLedger" => Hydra.Completion.GrantRecovery.State UInt64 UInt64 String
local notation "OpenQueue" => DurableReceipt → IO (NamedQueue.Gateway × Option NamedPublication.Observer)

/-- One externally addressed GET on the mounted managed service. Keep the
page, queue, branch and response in the same IO execution. `expected` is
the independent realization evidence; publication is a separate sample. -/
public def OutageRead (live : Bool) (front : Jobset.Service) (registry : Port)
    (forRun : OpenQueue) (ledger : World → EvaluatorLedger) (snapshot : AccountingSnapshot)
    (raw : Raw) (expected : Array Jobset.Build) (s : World) : Prop :=
  let r := snapshot.receipt
  let id := r.attempt.invocation.toNat
  let cursor := (id - 1).toUInt64
  ∃ epoch, r.binding.producer.historyEpoch = some epoch ∧ ¬epoch.trimAscii.isEmpty = true ∧
    r.binding.producer.shards = none ∧ Decodes r.scope r.triggerId raw r ∧
    ∃ (durable : DurableService), ∃ jobs routes limit accounts recovery a queue observer b shown t,
      durable.Uses registry ∧
      front.run = durable.readHistory jobs (fun receipt => do
        let (q, o) ← forRun receipt
        readScheduledRunAttempt routes limit q o accounts recovery none receipt) ∧
      registry.page (scopeBytes r.scope) cursor 1 s = .ok #[(r.triggerId.toUTF8, raw)] a ∧
      durable.inventoryPage r.scope cursor 1 s = .ok #[r] a ∧
      forRun r a = .ok (queue, observer) b ∧
      ScheduledRead.JournalBranch live snapshot ledger routes limit queue observer b ∧
      readScheduledRunAttempt routes limit queue observer accounts recovery none r b = .ok shown t ∧
      let detail : Jobset.RunDetail := ⟨r.scope.1, r.scope.2, epoch, r.binding.selections, shown.val, restartParent r⟩
      front.run r.scope.1 r.scope.2 epoch id s = .ok (some detail) t ∧
      Historical.read front r.scope.1 r.scope.2 epoch (toString id) s = .ok (.ok,
        if front.logsEnabled then (Lean.toJson detail).setObjVal! "logsEnabled" true else Lean.toJson detail) t ∧
      List.Forall₂ (fun row (build : Jobset.Build) =>
        row.1.origin.attempt = r.attempt ∧
        build.selection = ⟨row.1.origin.name, row.1.origin.selection⟩ ∧ build.selection ∈ r.binding.selections ∧
        ∃ evidence x y, WorkEvidence.decode row.1 x = .ok evidence y ∧ evidence.derivationPath = build.derivationPath)
        snapshot.retained.toList detail.run.builds.toList ∧
      List.Forall₂ (fun worker shown => worker.publication = none ∧
        shown = NamedPublication.display worker shown.publication) expected.toList detail.run.builds.toList ∧
      (live = true → detail.run.message ≠ some "Evaluator journal offline; terminal status read from evaluator ledger")


/-- A successful outage comparison entails an actual checked response for
the expected acceptance and the precise offline classification. -/
public theorem OutageRead.status {live front forRun ledger snapshot expected}
    (read : OutageRead live front registry forRun ledger snapshot run expected s) :
    let r := snapshot.receipt
    ∃ epoch detail t, r.binding.producer.historyEpoch = some epoch ∧
      front.run r.scope.1 r.scope.2 epoch r.attempt.invocation.toNat s = .ok (some detail) t ∧
      Jobset.RunDetail.corresponds r.scope.1 r.scope.2 epoch r.attempt.invocation.toNat detail ∧
      detail.run.source = r.binding.source ∧ detail.selections = r.binding.selections ∧
      detail.parent = restartParent r ∧ detail.run.evaluation.status = .succeeded ∧
      (live = false → detail.run.status = .pending ∧ detail.run.message =
        some "Evaluator journal offline; terminal status read from evaluator ledger") := by
  obtain ⟨epoch, era, valid, single, _, _, _, _, _, _, _, _, _, _, _, shown, t, _, _, _, _, _, branch,
      scheduled, called, rendered, _⟩ := read
  have status := branch.status single scheduled
  refine ⟨epoch, _, t, era, called, ?_, shown.property.2, rfl, rfl, status⟩
  obtain ⟨_, _, answer, _, observed, _⟩ :=
    (historical_ok_iff (id := snapshot.receipt.attempt.invocation.toNat) (by simp)).mp rendered
  have same := ((run_iff _).mp observed).1
  have h := Option.some.inj (EST.Out.ok.inj (same.symm.trans called)).1
  rw [← h]
  exact answer.property

/-- **Open deployment check.** `requests` is the external ingress log by
occurrence number. Each phase covers the product of both routed gateways
and all three protected registrations, in the actual arrival order. The
oracle supplies the raw registrations, immutable evidence, terminal ledger
and journal snapshots, not data reconstructed from the HTTP replies. -/
public def OutageReads (address : Fin 2 → String) (front : String → Scope → Jobset.Service)
    (registry : String → Scope → Port) (forRun : String → Scope → OpenQueue)
    (original : Fin 3 → AccountingSnapshot) (raw : Fin 3 → Raw) (expected : Fin 3 → Array Jobset.Build)
    (ledger : Fin 3 → World → EvaluatorLedger)
    (requests : Nat → Option (String × Scope × Jobset.RunHandle × World))
    (occurrence : Bool → Fin 6 → Nat) (order : Bool → Fin 6 → Fin 2 × Fin 3) : Prop :=
  Function.Injective address ∧
  (∀ i, (raw i).request = forceBytes (original i).receipt.force ∧ (original i).receipt.restart = none) ∧
  Function.Injective (fun i => ((original i).receipt.scope, (original i).receipt.triggerId)) ∧
  Function.Injective (fun i => ((original i).receipt.scope, handle (original i).receipt)) ∧
  (∀ i j, occurrence false i < occurrence true j) ∧
  ∀ live, StrictMono (occurrence live) ∧ Function.Bijective (order live) ∧
    ∀ i, let (g, k) := order live i
      let r := (original k).receipt
      ∃ s, requests (occurrence live i) = some (address g, r.scope, handle r, s) ∧
        OutageRead live (front (address g) r.scope) (registry (address g) r.scope) (forRun (address g) r.scope)
          (ledger k) (original k) (raw k) (expected k) s

/-- Duplicating a single successful pair cannot certify the outage trial:
each phase witnesses one occurrence at each gateway for each registration. -/
public theorem OutageReads.coverage {address front registry forRun original raw expected ledger requests occurrence order}
    (trial : OutageReads address front registry forRun original raw expected ledger requests occurrence order)
    (live : Bool) (g : Fin 2) (k : Fin 3) :
    ∃! i, order live i = (g, k) ∧ ∃ s,
      requests (occurrence live i) = some (address g, (original k).receipt.scope, handle (original k).receipt, s) ∧
      let job := (original k).receipt.scope
      OutageRead live (front (address g) job) (registry (address g) job) (forRun (address g) job)
        (ledger k) (original k) (raw k) (expected k) s := by
  obtain ⟨_, coverage, seen⟩ := trial.2.2.2.2.2 live
  obtain ⟨i, slot⟩ := coverage.surjective (g, k)
  refine ⟨i, ⟨slot, ?_⟩, fun j h => coverage.injective (h.1.trans slot.symm)⟩
  simpa only [slot] using seen i

/-- In a legal history no new acceptance for this token is possible, even
with different force bytes, candidate or writer epoch. This also covers a
commit whose response never reached the gateway. -/
public theorem no_second_acceptance {generation : Nat} {after : Log}
    (commit : Promotion.Commit issued scope before generation (key, run))
    (steps : Relation.ReflTransGen (Promotion.Step issued scope) commit.protectedState after) :
    ∀ epoch other, ¬ Promotion.Commit issued scope after epoch (key, other) := by
  have saved := saved_commit commit
  have kept := (Hydra.AuthorityPromotion.State.preserves_of_steps (Promotion.history steps)).2.trans after.covers
  exact fun _ _ duplicate => duplicate.origin.2 (List.mem_map.mpr ⟨(key, run), kept.subset saved, rfl⟩)

local notation "Submission" => Service.Command ByteArray ByteArray ByteArray

/-- **Open adapter obligation.** `E` indexes the actual Ensure invocations
for one scope, across *all* gateways. The independent writer audit supplies
`commits` in serialization order, including late commits, lost replies, and
commits behind IO errors. `cut i` is the common fenced history immediately
before effect i, not the state sampled by the caller after a response. -/
public def ProtectedAcceptances {E : Type} (issued : Issued) (scope : Scope)
    (registry : E → Port) (command : E → Submission) (start : E → World)
    (commits : List (E × Raw)) (cut : Nat → Log) : Prop :=
  (∀ e run t, (registry e).ensure (scopeBytes scope) (command e).call.address
      (command e).call.submission (command e).candidate (start e) = .ok (.accepted run) t →
    (e, run) ∈ commits) ∧
  ((∃ first : Log, first.writer.observation = [] ∧
      Relation.ReflTransGen (Promotion.Step issued (scopeBytes scope)) first (cut 0)) ∧
    ∀ i j, i ≤ j → j ≤ commits.length →
      Relation.ReflTransGen (Promotion.Step issued (scopeBytes scope)) (cut i) (cut j)) ∧
  ∀ i e run, commits[i]? = some (e, run) →
    run.request = (command e).call.submission ∧ run.binding = (command e).candidate ∧
    ∃ epoch, ∃ commit : Promotion.Commit issued (scopeBytes scope) (cut i) epoch ((command e).call.address, run),
      Relation.ReflTransGen (Promotion.Step issued (scopeBytes scope)) commit.protectedState (cut (i + 1))

/-- Two different positions of the audit cannot allocate the same address,
regardless of either caller's result, the submitted bytes or the writer. -/
public theorem commit_addresses {E : Type} {job : Scope} {registry : E → Port}
    {command : E → Submission} {start : E → World} {commits : List (E × Raw)} {cut : Nat → Log}
    (protectedCalls : ProtectedAcceptances issued job registry command start commits cut)
    {i j : Nat} {a b : E} {x y : Raw} (earlier : i < j)
    (first : commits[i]? = some (a, x)) (second : commits[j]? = some (b, y)) :
    (command a).call.address ≠ (command b).call.address := by
  obtain ⟨_, _, _, one, protectedRow⟩ := protectedCalls.2.2 i a x first
  obtain ⟨_, _, epoch, two, _⟩ := protectedCalls.2.2 j b y second
  have steps := protectedRow.trans (protectedCalls.2.1.2 (i + 1) j earlier
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp second).choose))
  intro same; rw [← same] at two
  exact no_second_acceptance one steps epoch y two

/-- A hidden commit excludes a fresh result even on a different gateway
that ran concurrently. This does not require the first call to return,
let alone return success, nor that the second gateway can serve a read. -/
public theorem no_fresh_retry {E : Type} {job : Scope} {registry : E → Port}
    {command : E → Submission} {start : E → World} {commits : List (E × Raw)} {cut : Nat → Log}
    (history : ProtectedAcceptances issued job registry command start commits cut)
    {a b : E} {x : Raw} (committed : (a, x) ∈ commits) (different : a ≠ b)
    (same : (command a).call.address = (command b).call.address) :
    ∀ y t, (registry b).ensure (scopeBytes job) (command b).call.address
      (command b).call.submission (command b).candidate (start b) ≠ .ok (.accepted y) t := by
  intro y t reply
  obtain ⟨i, first⟩ := List.getElem?_of_mem committed
  obtain ⟨j, second⟩ := List.getElem?_of_mem (history.1 b y t reply)
  rcases lt_trichotomy i j with lt | eq | gt
  · exact commit_addresses history lt first second same
  · subst j; cases first.symm.trans second; exact different rfl
  · exact commit_addresses history gt second first same.symm

end History

end Hydra.Web.Jobsets.NativeAttribution

namespace Hydra.Web.Http.Observation

open Lean Std Async Std.Http Hydra.Protocol.JobsetGateway
open Hydra.Web.Http.AsyncBridge Hydra.Web.Jobsets
open Hydra.Controller Hydra.Evaluator DurableEvaluator
open IetsDurableEvaluator DurableService NativeAttribution Hydra.Web.Http.ReadRecovery

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Journal.Attempt → Prop

variable {front : Jobset.Service} {req : Request Body.Stream}
    {path : URI.Path} {query : Option URI.Query} {p n token : String} {s t : Token} {body : ByteArray} {payload : Json}

private theorem no_local_acceptance {initial : DurableService} {wake} {id reused}
    (start : @Jobset.Service.trigger front = initial.trigger wake)
    (called : dispatch front (.trigger p n false (some token)) s = .ok (.observed (.accepted id reused)) t) : False := by
  rw [dispatch_observed_iff] at called; obtain ⟨raw, call, checked⟩ := called
  simp only [start] at call
  cases raw <;> simp only [operation, Operation.direct] at checked <;> try cases checked
  · open Hydra.WP Std.WP in
    apply Triple.of_ok call; unfold DurableService.trigger
    set_option experimental.vcgen true in vcgen <;> subst_vars <;> simp_all
  · split at checked <;> cases checked

private theorem accepted_submission {initial : DurableService} {wake} {ctx : CancellationContext}
    (start : @Jobset.Service.trigger front = initial.trigger wake) (decoded : Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (EAsync.lift (Trigger.submit front p n body)) : ContextAsync _) ctx s).val.get = .ok (.accepted, payload)) :
    ∃ id replayed epoch, payload = (Trigger.reply (.registered id replayed epoch)).2 ∧
      Trigger.submit front p n body s = .ok (Trigger.reply (.registered id replayed epoch))
        (((liftM (EAsync.lift (Trigger.submit front p n body)) : ContextAsync _) ctx s).state) := by
  rw [show (liftM (EAsync.lift (Trigger.submit front p n body)) : ContextAsync _) ctx s =
      _ from lift_easync_eq (Trigger.submit front p n body) s] at taken ⊢
  dsimp only [ST.Out.val, ST.Out.state] at taken ⊢; rw [maybeTask_pure_get] at taken
  cases submitted : Trigger.submit front p n body s with
  | error e w => rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr submitted] at taken; cases taken
  | ok res w =>
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr submitted] at taken ⊢; cases taken
    open Hydra.WP Std.WP in
    apply Triple.of_ok submitted; simp only [Trigger.submit, decoded]
    set_option experimental.vcgen true in vcgen <;> subst_vars
    · cases ‹Jobset.TriggerResult› with
      | accepted => exact (no_local_acceptance start ‹_›).elim
      | registered id replayed epoch => cases ‹Trigger.reply _ = _›; exact ⟨_, _, _, rfl, rfl⟩
      | _ => simp [Trigger.reply] at *
    · cases (Prod.mk.inj ‹(_, _) = (Status.accepted, payload)›).1

end Hydra.Web.Http.Observation
