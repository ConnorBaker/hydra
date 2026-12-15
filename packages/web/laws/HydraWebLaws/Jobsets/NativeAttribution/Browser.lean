import HydraWebLaws.Http.Historical
import HydraWebLaws.Jobsets.NativeAttribution.Start

/-! The ordinary POST continuation installed by the gateway and its direct
evaluator Start. The caller pairs a body read with an invocation of that
continuation. No scheduler or network delivery assumption follows from HTTP
response bytes. -/

namespace Hydra.Web.Http.Observation

open Lean Std Async Std.Http
open Hydra.Protocol.JobsetGateway
open Hydra.Web.Jobsets
open private route trigger hasJsonBody jsonResponse unavailable from HydraWebLocal.Http

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {front : Jobset.Service} {req : Request Body.Stream}
    {path : URI.Path} {query : Option URI.Query} {p n token : String}
    {s t : Token} {body : ByteArray} {payload : Json}

private theorem routed_trigger
    (target : req.line.uri = .originForm path query) (method : req.line.method = .post)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "trigger"])
    (media : hasJsonBody req = true) :
    handleRequest front req = tryCatch (do
      let bytes ← req.body.readAll (α := ByteArray)
      let (status, reply) ← (liftM (Trigger.submit front p n bytes) : ContextAsync _)
      jsonResponse status reply) (fun error => do
        discard (reportFailure error).toBaseIO
        unavailable) := by
  have routed : route front req = trigger front p n false req := by
    delta route
    rw [target]
    dsimp only
    rw [parts, method]
    rfl
  change tryCatch (route front req) _ = _
  rw [routed]
  unfold trigger
  rw [media]
  rfl

private theorem no_local_acceptance {initial : DurableService} {wake} {id reused}
    (start : @Jobset.Service.trigger front = initial.trigger wake)
    (called : dispatch front (.trigger p n false (some token)) s =
      .ok (.observed (.accepted id reused)) t) : False := by
  rw [dispatch_outcome] at called
  simp only [operation, invoke, start] at called
  cases call : initial.trigger wake p n false (some token) s with
  | error => rw [call] at called; cases called
  | ok raw u =>
    rw [call] at called
    cases raw <;> simp only [checkReply, checkedTrigger] at called <;> try cases called
    · unfold DurableService.trigger at call
      cases hit : Option.filter (fun value : String => !value.trimAscii.isEmpty) (some token) <;>
        rw [hit] at call <;> try cases call
      rename_i key
      obtain ⟨result, _, _, next⟩ := Hydra.EST.bind_ok.mp call
      cases result <;> try cases next
      rename_i receipt _ _
      dsimp only at next
      cases matchReceipt : DurableService.check (p, n) key false receipt <;>
        rw [matchReceipt] at next <;> cases next
    · split at called <;> cases called

private theorem accepted_submission {initial : DurableService} {wake} {ctx : CancellationContext}
    (start : @Jobset.Service.trigger front = initial.trigger wake)
    (decoded : Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (Trigger.submit front p n body) : ContextAsync _) ctx s).val.get =
      .ok (.accepted, payload)) :
    ∃ id replayed, payload = (Trigger.reply (.registered id replayed)).2 ∧
      Trigger.submit front p n body s = .ok (Trigger.reply (.registered id replayed))
        (((liftM (Trigger.submit front p n body) : ContextAsync _) ctx s).state) := by
  obtain ⟨result, state⟩ := direct_lift (Trigger.submit front p n body) ctx s
  rw [result] at taken
  rw [state]
  change ((Trigger.submit front p n body).toBaseIO s).val = _ at taken
  cases submitted : Trigger.submit front p n body s <;>
    simp only [EIO.toBaseIO, submitted] at taken
  · cases taken
    change ∃ id replayed, _ ∧ _ = EST.Out.ok _ ((Trigger.submit front p n body).toBaseIO s).state
    simp only [EIO.toBaseIO, submitted]
    simp only [Trigger.submit, decoded] at submitted
    obtain ⟨result, u, call, rendered⟩ := Hydra.EST.bind_ok.mp submitted
    cases result with
    | unavailable => cases rendered
    | observed answer =>
      cases answer <;> cases rendered
      · exact (no_local_acceptance start call).elim
      · exact ⟨_, _, rfl, rfl⟩
  · cases taken


open Hydra.Controller Hydra.Evaluator DurableEvaluator
open IetsDurableEvaluator DurableService NativeAttribution
open Hydra.Web.Http.ReadRecovery

local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Journal.Attempt → Prop

/-- The ordinary browser form supplies an explicit token and force=false.
Expose the exact action between reading the stream and rendering the reply.
For any paired invocation that reports 202 on the durable gateway, recover
the invocation number and replay flag. A protected page for that number and
successful direct coordination from an unbound journal then determine the
Start call. Scheduling and delivery of the read bytes remain external. -/
theorem browser_start {initial : DurableService} {wake} {old : Port}
    (start : @Jobset.Service.trigger front = initial.trigger wake)
    (uses : initial.Uses old)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .post)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "trigger"])
    {value : Header.Value}
    (header : req.line.headers.get? (Header.Name.ofString! "content-type") = some value)
    (media : ((value.value.splitOn ";").headD "").trimAscii.toString.toLower = "application/json") :
    let submit : ByteArray → ContextAsync (Status × Json) := fun bytes =>
      liftM (Trigger.submit front p n bytes)
    handleRequest front req = tryCatch (do
      let bytes ← req.body.readAll (α := ByteArray)
      let (status, reply) ← submit bytes
      jsonResponse status reply) (fun error => do
        discard (reportFailure error).toBaseIO
        unavailable) ∧
    ∀ {body token ctx s payload},
      Trigger.decode body = .ok (false, some token) →
      (submit body ctx s).val.get = .ok (.accepted, payload) →
      ∃ id replayed, payload = (Trigger.reply (.registered id replayed)).2 ∧
        ∀ {replacement : DurableService} {current : Port}
          {run : DurableReceipt} {attached : Session ByteArray}
          {issued : Issued} {before : Log} {view : View}
          {a b c d u v w : Token} {rows : Array DurableReceipt}
          {routes : Array RemoteEvaluator} {budget reg polling callback marker limit},
          Protects before initial old p n token false replayed s →
          Serves issued before (scopeBytes (p, n)) view →
          replacement.Uses current →
          current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
            .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b →
          replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok rows b →
          run ∈ rows →
          (Resolver.combine (routes.map fun route =>
            resolver route.authority route.endpoint none
              (fun job _ => WorkEvidence.encode job.drvPath job.outputs) budget)).open run c = .ok attached d →
          attached.observe u = .ok (.ok .registered) v →
          attached.coordinate reg limit polling callback u = .ok (.ok marker) w →
          ∃ raw x, initial.Recorded old (p, n) token false replayed raw s x ∧
            run.scope = (p, n) ∧ run.triggerId = token ∧ run.force = false ∧
            Decodes (p, n) token raw run ∧ (wake run x).state = (submit body ctx s).state ∧
            raw.attempt.invocation.toNat = id ∧ rows = #[run] ∧
            ∃ route operation endpoint m y z result,
              routes.filter (fun r => r.authority == route.authority) = #[route] ∧
              run.binding.producer.authority = some route.authority ∧
              run.binding.producer.operation = some operation ∧
              EvaluationAdmission.endpointFor route.authority route.endpoint budget m = .ok endpoint d ∧
              polling.cancelled v = .ok false y ∧
              endpoint.start ⟨raw.attempt, run.binding.producer.profile⟩ run.binding.producer.journalSource
                operation y = .ok (.ok result) z := by
  intro submit
  refine ⟨routed_trigger target method parts ?_, ?_⟩
  · simp only [hasJsonBody, header, media, beq_self_eq_true]
  intro body token ctx s payload decoded taken
  obtain ⟨id, replayed, reply, submitted⟩ := accepted_submission start decoded taken
  refine ⟨id, replayed, reply, ?_⟩
  intro replacement current run attached issued before view a b c d u v w rows routes
    budget reg polling callback marker limit covered serving opened page read picked connected first done
  obtain ⟨raw, x, recorded, scope, key, force, matched, woke, number, single, _, _, _,
      route, unique, authority, _, operation, endpoint, m, y, z, result, call⟩ :=
    registered_start start uses decoded submitted covered serving opened page read picked connected first done
  exact ⟨raw, x, recorded, scope, key, force, matched, woke, number, single, route, operation, endpoint, m, y, z,
    result, unique, authority, call⟩

end Hydra.Web.Http.Observation
