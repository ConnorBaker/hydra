module

public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Start
import all HydraWebLocal.Http
import all HydraWeb.Jobsets.Gateway
import all HydraWebGatewayLaws.Http.Historical
import HydraFoundationProof.WP
import all Std.Async.Basic

/-! The ordinary POST continuation installed by the gateway and its direct
evaluator Start. The caller pairs a body read with an invocation of that
continuation. No scheduler or network delivery assumption follows from HTTP
response bytes. -/

namespace Hydra.Web.Http.Observation

open Lean Std Async Std.Http
open Hydra.Protocol.JobsetGateway
open Hydra.Web.Jobsets

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {front : Jobset.Service} {req : Request Body.Stream}
    {path : URI.Path} {query : Option URI.Query} {p n token : String}
    {s t : Token} {body : ByteArray} {payload : Json}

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
      cases hit : Option.filter (fun value : String => !value.trimAscii.isEmpty) (some token) with
      | none =>
        rw [hit] at call
        dsimp only at call
        rw [Hydra.WP.EIO.pure_eq] at call
        cases call
      | some key =>
        rw [hit] at call
        dsimp only at call
        obtain ⟨result, u, _, next⟩ := Hydra.WP.EIO.bind_ok_iff.mp call
        cases result with
        | accepted receipt flag =>
          dsimp only at next
          cases matchReceipt : DurableService.check (p, n) key false receipt <;> rw [matchReceipt] at next
          · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok next; vcgen
          · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok next; vcgen; simp_all
        | _ =>
          exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok next; vcgen; simp_all
    · split at called <;> cases called

private theorem accepted_submission {initial : DurableService} {wake} {ctx : CancellationContext}
    (start : @Jobset.Service.trigger front = initial.trigger wake)
    (decoded : Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (EAsync.lift (Trigger.submit front p n body)) : ContextAsync _) ctx s).val.get =
      .ok (.accepted, payload)) :
    ∃ id replayed, payload = (Trigger.reply (.registered id replayed)).2 ∧
      Trigger.submit front p n body s = .ok (Trigger.reply (.registered id replayed))
        (((liftM (EAsync.lift (Trigger.submit front p n body)) : ContextAsync _) ctx s).state) := by
  have liftEq {α : Type} (x : IO α) (w0 : Token) :
      EAsync.lift x w0 = ⟨.pure (x.toBaseIO w0).val, (x.toBaseIO w0).state⟩ := by
    unfold EAsync.lift BaseAsync.lift
    change (x.toBaseIO >>= (pure ∘ pure : _ → BaseIO _)) w0 = _
    rw [Hydra.WP.BaseIO.bind_eq]
    exact Hydra.WP.BaseIO.pure_eq _ _
  have lifted : (liftM (EAsync.lift (Trigger.submit front p n body)) : ContextAsync _) ctx s =
      ⟨.pure ((Trigger.submit front p n body).toBaseIO s).val,
        ((Trigger.submit front p n body).toBaseIO s).state⟩ :=
    liftEq (Trigger.submit front p n body) s
  rw [lifted] at taken ⊢
  dsimp only [ST.Out.val, ST.Out.state] at taken ⊢
  cases submitted : Trigger.submit front p n body s with
  | ok res w =>
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr submitted] at taken ⊢
    cases taken
    simp only [Trigger.submit, decoded] at submitted
    obtain ⟨result, u, call, rendered⟩ := Hydra.WP.EIO.bind_ok_iff.mp submitted
    cases result with
    | unavailable => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok rendered; vcgen; simp_all
    | observed answer =>
      cases answer with
      | accepted id reused => exact (no_local_acceptance start call).elim
      | registered id replayed =>
        have hok : Trigger.reply (.registered id replayed) = (.accepted, payload) ∧ u = w := by
          open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok rendered; vcgen <;> simp_all
        obtain ⟨hrep, rfl⟩ := hok
        cases hrep
        exact ⟨_, _, rfl, rfl⟩
      | _ =>
        exfalso
        open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok rendered; vcgen
        rename_i h _; dsimp only [Trigger.reply] at h; cases h
  | error e w =>
    rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr submitted] at taken
    cases taken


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
public theorem browser_start {initial : DurableService} {wake} {old : Port}
    (start : @Jobset.Service.trigger front = initial.trigger wake)
    (uses : initial.Uses old)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .post)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "trigger"])
    {value : Header.Value}
    (header : req.line.headers.get? (Header.Name.ofString! "content-type") = some value)
    (media : ((value.value.splitOn ";").headD "").trimAscii.toString.toLower = "application/json") :
    let submit : ByteArray → ContextAsync (Status × Json) := fun bytes =>
      liftM (EAsync.lift (Trigger.submit front p n bytes))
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
  refine ⟨routed_trigger front target method parts ?_, ?_⟩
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
