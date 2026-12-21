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
import all HydraWeb.Jobsets.Gateway
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.IetsDurableEvaluator
import all HydraWeb.Jobsets.DurableEvaluator

/-! Trigger/historical attribution across replacement gateways, direct
evaluator Start after a registered HTTP trigger, and the ordinary browser POST
continuation. -/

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
public theorem protected_page (served : Serves issued before scope view)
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
  obtain ⟨valid, call⟩ := registration_iff.mp triggered; rw [start] at call
  obtain ⟨r, u, registered, number, woke⟩ := (registered_iff valid).mp call
  obtain ⟨run, recorded, decoded⟩ := register_recorded uses registered
  have hit := protected_page serving (covered _ _ recorded)
  rw [← decoded.attempt, number] at hit; rw [hit] at page
  have exactPage := singleton opened decoded page
  have read := ((run_iff _).mp returned).1; rw [route] at read
  obtain ⟨_, _, _, _, _, _, shown, lookup, found, _, issuedEpoch, display, detail⟩ := history_iff.mp read
  rw [exactPage] at lookup; cases lookup; cases found
  exact ⟨r, run, u, shown, registered, recorded, decoded, woke, number, page, exactPage, issuedEpoch, read, display, detail⟩

end History

section Start

open Hydra.Controller Hydra.Evaluator DurableEvaluator IetsDurableEvaluator
open Lean (Json toJson)
local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem started {run : DurableReceipt}
    {ev : DurableEvaluator (Iets.Report × String) Iets.Job Iets.Diagnostic Iets.Job ByteArray}
    {s t u : Token} {reg polling callback marker limit}
    (first : (session run ev).observe s = .ok (.ok .registered) t)
    (done : (session run ev).coordinate reg limit polling callback s = .ok (.ok marker) u) :
    ∃ r v, polling.cancelled t = .ok false r ∧ ev.start r = .ok () v := by
  simp only [session, DurableEvaluator.coordinate] at first done
  obtain ⟨_, _, hobs, next⟩ := ExceptT.bind_ok done
  obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj (first.symm.trans (ExceptT.lift_ok_iff.mp hobs)); dsimp only at next
  obtain ⟨cancel, r, hcancel, rest⟩ := ExceptT.bind_ok next
  have check := ExceptT.lift_ok_iff.mp hcancel
  cases cancel
  · obtain ⟨_, v, hcall, _⟩ := ExceptT.bind_ok rest; exact ⟨r, v, check, ExceptT.lift_ok_iff.mp hcall⟩
  · exfalso; simp only [↓reduceIte] at rest
    obtain ⟨_, _, hthrow, _⟩ := ExceptT.bind_ok rest; cases (EIO.pure_ok hthrow).1

variable {run : DurableReceipt} {attached : Session ByteArray} {s t : Token}

private theorem retained_key {profile executable}
    (read : retainedProfile run s = .ok (profile, executable) t) :
    profile.key = run.binding.producer.profile ∧ profile.source = run.binding.source := by
  unfold retainedProfile at read
  cases raw : String.fromUTF8? run.binding.producer.journalSource <;> rw [raw] at read
  · exact (EIO.throw_ok_absurd read).elim
  obtain ⟨_, _, _, read⟩ := EIO.bind_ok read; obtain ⟨⟨_, _⟩, _, _, read⟩ := EIO.bind_ok read
  obtain ⟨hprof, _⟩ := EIO.pure_ok read; cases hprof; exact ⟨rfl, rfl⟩

private theorem connected_start {route : RemoteEvaluator} {budget encode} {u v w : Token} {reg polling callback marker limit}
    (available : (resolver route.authority route.endpoint none encode budget).available run = true)
    (connected : (resolver route.authority route.endpoint none encode budget).connect run s = .ok attached t)
    (first : attached.observe u = .ok (.ok .registered) v)
    (done : attached.coordinate reg limit polling callback u = .ok (.ok marker) w) :
    attached.receipt = run ∧ attached.source = run.binding.producer.reportSource ∧
    run.binding.producer.authority = some route.authority ∧
    (∃ (profile : Profiles.Profile) (executable : String) (alternate : Option String),
      profile.key = run.binding.producer.profile ∧
      profile.source = run.binding.source ∧ profile.evaluationArgs.push profile.source = run.binding.arguments ∧
      profile.launchBinding executable = .ok (alternate, run.binding.producer.journalSource)) ∧
    ∃ operation endpoint x y z result,
      run.binding.producer.operation = some operation ∧
      EvaluationAdmission.endpointFor route.authority route.endpoint budget x = .ok endpoint t ∧
      polling.cancelled v = .ok false y ∧
      endpoint.start ⟨run.attempt, run.binding.producer.profile⟩ run.binding.producer.journalSource
        operation y = .ok (.ok result) z := by
  open Hydra.WP Std.WP in
  simp only [resolver, journalResolver, accepts, Bool.and_eq_true, beq_iff_eq] at available
  apply Triple.of_ok connected; simp only [resolver, journalResolver, Option.mapM]
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · rfl
  · rfl
  · exact available.1.2
  · simp_all only [Bool.and_eq_true, beq_iff_eq, true_and]; have hprof := retained_key ‹retainedProfile run s = _›
    exact ⟨_, _, _, hprof.1, hprof.2, by simp_all, by simp_all; exact ‹Profiles.Profile.launchBinding _ _ = _›⟩
  · have hprof := retained_key ‹retainedProfile run s = _›; obtain ⟨y, z, checked, launched⟩ := started first done
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at launched
    obtain ⟨result, _, invoked, ok⟩ := EIO.bind_ok launched
    cases result with
    | error => exact (EIO.throw_ok_absurd ok).elim
    | ok admission =>
      obtain ⟨_, hw⟩ := EIO.pure_ok ok; rw [hw] at invoked
      exact ⟨_, _, _, y, z, admission, ‹run.binding.producer.operation = _›,
        ‹EvaluationAdmission.endpointFor _ _ _ _ = _›, checked, by rw [← hprof.1]; exact invoked⟩

/-- Pair the durable trigger with an evaluator session attached to a receipt
in the protected invocation page. For a direct unreserved evaluator whose
initial journal read reports no binding, successful coordination required
Start on the original profile and operation. The read and coordination begin
in the same state. Delivery and scheduling are external obligations. -/
public theorem registered_start {front : Jobset.Service} {initial replacement : DurableService}
    {wake} {old current : Port} {p n token : String} {body : ByteArray}
    {force replayed : Bool} {id : Nat} {issued : Issued} {before : Log} {view : View}
    {a b c d u v w : Token} {rows : Array DurableReceipt}
    {routes : Array RemoteEvaluator} {budget reg polling callback marker limit}
    (start : @Jobset.Service.trigger front = initial.trigger wake) (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit front p n body s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view) (opened : replacement.Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (read : replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok rows b) (picked : run ∈ rows)
    (connected : (Resolver.combine (routes.map fun route =>
      resolver route.authority route.endpoint none
        (fun job _ => WorkEvidence.encode job.drvPath job.outputs) budget)).open run c = .ok attached d)
    (first : attached.observe u = .ok (.ok .registered) v)
    (done : attached.coordinate reg limit polling callback u = .ok (.ok marker) w) :
    ∃ raw x, initial.Recorded old (p, n) token force replayed raw s x ∧
      run.scope = (p, n) ∧ run.triggerId = token ∧ run.force = force ∧
      Decodes (p, n) token raw run ∧ (wake run x).state = t ∧ raw.attempt.invocation.toNat = id ∧ rows = #[run] ∧
      run.binding.producer.shards = none ∧ attached.receipt = run ∧ attached.source = run.binding.producer.reportSource ∧
      ∃ route, routes.filter (fun r => r.authority == route.authority) = #[route] ∧
        run.binding.producer.authority = some route.authority ∧
        (∃ (profile : Profiles.Profile) (executable : String) (alternate : Option String),
          profile.key = run.binding.producer.profile ∧ profile.source = run.binding.source ∧
          profile.evaluationArgs.push profile.source = run.binding.arguments ∧
          profile.launchBinding executable = .ok (alternate, run.binding.producer.journalSource)) ∧
        ∃ operation endpoint m y z result,
          run.binding.producer.operation = some operation ∧
          EvaluationAdmission.endpointFor route.authority route.endpoint budget m = .ok endpoint d ∧
          polling.cancelled v = .ok false y ∧
          endpoint.start ⟨raw.attempt, run.binding.producer.profile⟩ run.binding.producer.journalSource
            operation y = .ok (.ok result) z := by
  obtain ⟨_, _, parsed, accepted⟩ := submit_registered_iff.mp submitted; rw [decoded] at parsed; cases parsed
  obtain ⟨valid, call⟩ := registration_iff.mp accepted; rw [start] at call
  obtain ⟨receipt, x, registered, number, woke⟩ := (registered_iff valid).mp call
  obtain ⟨raw, recorded, matched⟩ := register_recorded uses registered
  have hit := protected_page serving (covered _ _ recorded)
  rw [← matched.attempt, number] at hit; rw [hit] at page
  cases read.symm.trans (singleton opened matched page); simp only [Array.mem_singleton] at picked; subst run
  obtain ⟨route, one, available, connection⟩ := ScheduledRead.unique connected
  obtain ⟨same, source, authority, profile, op, endpoint, m, y, z, result, operation,
    resolved, checked, invoked⟩ := connected_start available connection first done
  rw [matched.attempt] at invoked number; obtain ⟨project, identity, requested⟩ := receipt.property
  simp only [resolver, journalResolver, accepts, Bool.and_eq_true, beq_iff_eq] at available
  refine ⟨raw, x, recorded, project, identity, requested, matched, woke, number, rfl,
    Option.isNone_iff_eq_none.mp available.1.1, same, source, route, ?_, authority,
    profile, op, endpoint, m, y, z, result, operation, resolved, checked, invoked⟩
  convert one using 2; funext r; apply Bool.eq_iff_iff.mpr
  simp [resolver, journalResolver, accepts, authority, operation, available.1.1]; exact eq_comm

end Start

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
  simp only [operation, invoke, start] at call
  cases raw <;> simp only [checkReply, checkedTrigger] at checked <;> try cases checked
  · open Hydra.WP Std.WP in
    apply Triple.of_ok call; unfold DurableService.trigger
    set_option experimental.vcgen true in vcgen <;> subst_vars <;> simp_all
  · split at checked <;> cases checked

private theorem accepted_submission {initial : DurableService} {wake} {ctx : CancellationContext}
    (start : @Jobset.Service.trigger front = initial.trigger wake) (decoded : Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (EAsync.lift (Trigger.submit front p n body)) : ContextAsync _) ctx s).val.get = .ok (.accepted, payload)) :
    ∃ id replayed, payload = (Trigger.reply (.registered id replayed)).2 ∧
      Trigger.submit front p n body s = .ok (Trigger.reply (.registered id replayed))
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
      | registered id replayed => cases ‹Trigger.reply _ = _›; exact ⟨_, _, rfl, rfl⟩
      | _ => simp [Trigger.reply] at *
    · cases (Prod.mk.inj ‹(_, _) = (Status.accepted, payload)›).1

/-- The ordinary browser form supplies an explicit token and force=false.
Expose the exact action between reading the stream and rendering the reply.
For any paired invocation that reports 202 on the durable gateway, recover
the invocation number and replay flag. A protected page for that number and
successful direct coordination from an unbound journal then determine the
Start call. Scheduling and delivery of the read bytes remain external. -/
public theorem browser_start {initial : DurableService} {wake} {old : Port}
    (start : @Jobset.Service.trigger front = initial.trigger wake) (uses : initial.Uses old)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .post)
    (parts : path.segments.mapM URI.EncodedSegment.decode = some #["api", "v1", "jobsets", p, n, "trigger"])
    {value : Header.Value} (header : req.line.headers.get? (Header.Name.ofString! "content-type") = some value)
    (media : ((value.value.splitOn ";").headD "").trimAscii.toString.toLower = "application/json") :
    let submit : ByteArray → ContextAsync (Status × Json) := fun bytes => liftM (EAsync.lift (Trigger.submit front p n bytes))
    handleRequest front req = tryCatch (do
      let bytes ← req.body.readAll (α := ByteArray)
      let (status, reply) ← submit bytes
      jsonResponse status reply) (fun error => do discard (reportFailure error).toBaseIO; unavailable) ∧
    ∀ {body token ctx s payload},
      Trigger.decode body = .ok (false, some token) → (submit body ctx s).val.get = .ok (.accepted, payload) →
      ∃ id replayed, payload = (Trigger.reply (.registered id replayed)).2 ∧
        ∀ {replacement : DurableService} {current : Port} {run : DurableReceipt} {attached : Session ByteArray}
          {issued : Issued} {before : Log} {view : View} {a b c d u v w : Token} {rows : Array DurableReceipt}
          {routes : Array RemoteEvaluator} {budget reg polling callback marker limit},
          Protects before initial old p n token false replayed s →
          Serves issued before (scopeBytes (p, n)) view → replacement.Uses current →
          current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
            .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b →
          replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok rows b → run ∈ rows →
          (Resolver.combine (routes.map fun route => resolver route.authority route.endpoint none
              (fun job _ => WorkEvidence.encode job.drvPath job.outputs) budget)).open run c = .ok attached d →
          attached.observe u = .ok (.ok .registered) v →
          attached.coordinate reg limit polling callback u = .ok (.ok marker) w →
          ∃ raw x, initial.Recorded old (p, n) token false replayed raw s x ∧
            run.scope = (p, n) ∧ run.triggerId = token ∧ run.force = false ∧
            Decodes (p, n) token raw run ∧ (wake run x).state = (submit body ctx s).state ∧
            raw.attempt.invocation.toNat = id ∧ rows = #[run] ∧
            ∃ route operation endpoint m y z result,
              routes.filter (fun r => r.authority == route.authority) = #[route] ∧
              run.binding.producer.authority = some route.authority ∧ run.binding.producer.operation = some operation ∧
              EvaluationAdmission.endpointFor route.authority route.endpoint budget m = .ok endpoint d ∧
              polling.cancelled v = .ok false y ∧
              endpoint.start ⟨raw.attempt, run.binding.producer.profile⟩ run.binding.producer.journalSource
                operation y = .ok (.ok result) z := by
  intro submit
  refine ⟨routed_trigger front target method parts (by simp only [hasJsonBody, header, media, beq_self_eq_true]),
    fun decoded taken => ?_⟩
  obtain ⟨id, replayed, reply, submitted⟩ := accepted_submission start decoded taken
  refine ⟨id, replayed, reply, fun covered serving opened page read picked connected first done => ?_⟩
  obtain ⟨raw, x, recorded, scope, key, force, matched, woke, number, single, _, _, _,
      route, unique, authority, _, operation, endpoint, m, y, z, result, call⟩ :=
    registered_start start uses decoded submitted covered serving opened page read picked connected first done
  exact ⟨raw, x, recorded, scope, key, force, matched, woke, number, single, route, operation, endpoint, m, y, z,
    result, unique, authority, call⟩

end Hydra.Web.Http.Observation
