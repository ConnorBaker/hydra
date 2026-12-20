module

public import HydraWebGatewayLaws.Http.Endpoint
public import HydraWebGatewayLaws.Jobsets.GatewayObservation
public import HydraWebGatewayLaws.Jobsets.ScheduledRead
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.History
public import HydraWebGatewayLaws.Http.ReadRecovery
public import HydraWeb.Jobsets.IetsDurableEvaluator
public import HydraWeb.Jobsets.Remote
import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.IetsDurableEvaluator
public import HydraWebGatewayLaws.Jobsets.Remote
import all HydraWeb.Jobsets.IetsDurableEvaluator
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWebGatewayLaws.Jobsets.ScheduledRead
import all HydraWebGatewayLaws.Jobsets.NativeAttribution.History

/-! A direct evaluator Start observed after a registered HTTP trigger.
The recovery call can use a replacement service. Pair one receipt on the
protected page with a successful coordinator call beginning at an unbound
journal. Reserved and sharded starts follow different code paths. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller Hydra.Evaluator DurableEvaluator
open IetsDurableEvaluator DurableService
local notation "Token" => ST.Internal.Void IO.RealWorld
open Hydra.Web.Http.ReadRecovery
open Hydra.Web.Http.Observation (submit_registered_iff registration_iff)
open Lean (Json toJson)

private theorem started {run : DurableReceipt}
    {ev : DurableEvaluator (Iets.Report × String) Iets.Job Iets.Diagnostic Iets.Job ByteArray}
    {s t u : Token} {reg polling callback marker limit}
    (first : (session run ev).observe s = .ok (.ok .registered) t)
    (done : (session run ev).coordinate reg limit polling callback s = .ok (.ok marker) u) :
    ∃ r v, polling.cancelled t = .ok false r ∧ ev.start r = .ok () v := by
  simp only [session] at first done
  unfold DurableEvaluator.coordinate at done
  obtain ⟨obs, w, hobs, next⟩ := Hydra.WP.ExceptT.bind_ok done
  have hobs' := Hydra.WP.ExceptT.lift_ok_iff.mp hobs
  rw [first] at hobs'
  obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj hobs'
  dsimp only at next
  obtain ⟨cancel, r, hcancel, rest⟩ := Hydra.WP.ExceptT.bind_ok next
  have check := Hydra.WP.ExceptT.lift_ok_iff.mp hcancel
  cases cancel
  · obtain ⟨_, v, hcall, _⟩ := Hydra.WP.ExceptT.bind_ok rest
    exact ⟨r, v, check, Hydra.WP.ExceptT.lift_ok_iff.mp hcall⟩
  · exfalso
    simp only [↓reduceIte] at rest
    obtain ⟨_, _, hthrow, _⟩ := Hydra.WP.ExceptT.bind_ok rest
    change (pure (Except.error _) : IO _) r = _ at hthrow
    cases (Hydra.WP.EIO.pure_ok hthrow).1

variable {run : DurableReceipt} {attached : Session ByteArray} {s t : Token}

private theorem retained_key {profile executable}
    (read : retainedProfile run s = .ok (profile, executable) t) :
    profile.key = run.binding.producer.profile ∧ profile.source = run.binding.source := by
  unfold retainedProfile at read
  cases raw : String.fromUTF8? run.binding.producer.journalSource <;> rw [raw] at read
  · exact (Hydra.WP.EIO.throw_ok_absurd read).elim
  obtain ⟨_, _, _, read⟩ := Hydra.WP.EIO.bind_ok read
  obtain ⟨⟨_, _⟩, _, _, read⟩ := Hydra.WP.EIO.bind_ok read
  obtain ⟨hprof, _⟩ := Hydra.WP.EIO.pure_ok read
  cases hprof
  exact ⟨rfl, rfl⟩

private theorem connected_start {route : RemoteEvaluator} {budget encode}
    {u v w : Token} {reg polling callback marker limit}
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
  simp only [resolver, journalResolver, accepts, Bool.and_eq_true, beq_iff_eq] at available
  simp only [resolver, journalResolver] at connected
  split at connected
  case isFalse => exact (Hydra.WP.EIO.throw_bind_ok_absurd connected).elim
  cases op : run.binding.producer.operation <;> rw [op] at connected
  · exact (Hydra.WP.EIO.throw_ok_absurd connected).elim
  obtain ⟨⟨profile, executable⟩, _, prof, rest⟩ := Hydra.WP.EIO.bind_ok connected
  obtain ⟨⟨alternate, source⟩, _, binding, last⟩ := Hydra.WP.EIO.bind_ok rest
  split at last
  case isFalse => exact (Hydra.WP.EIO.throw_bind_ok_absurd last).elim
  rename_i valid
  simp only [Bool.and_eq_true, beq_iff_eq] at valid
  have launch : profile.launchBinding executable = .ok (alternate, run.binding.producer.journalSource) := by
    rw [← valid.1]
    exact (Hydra.WP.IO.ofExcept_ok binding).1
  obtain ⟨endpoint, w1, resolved, tail⟩ := Hydra.WP.EIO.bind_ok last
  dsimp only [Option.mapM] at tail
  simp only [pure_bind] at tail
  obtain ⟨hatt, rfl⟩ := Hydra.WP.EIO.pure_ok tail
  subst attached
  obtain ⟨y, z, checked, launched⟩ := started first done
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at launched
  obtain ⟨result, w2, invoked, ok⟩ := Hydra.WP.EIO.bind_ok launched
  cases result with
  | error => exact (Hydra.WP.EIO.throw_ok_absurd ok).elim
  | ok admission =>
    obtain ⟨hadm, hw2⟩ := Hydra.WP.EIO.pure_ok ok
    cases hadm
    rw [hw2] at invoked
    refine ⟨rfl, rfl, available.1.2,
      ⟨profile, executable, alternate, (retained_key prof).1, (retained_key prof).2, valid.2, launch⟩,
      _, endpoint, _, y, z, admission, rfl, resolved, checked, ?_⟩
    rw [← (retained_key prof).1]
    exact invoked

local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Journal.Attempt → Prop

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
    (start : @Jobset.Service.trigger front = initial.trigger wake)
    (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit front p n body s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : replacement.Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (read : replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok rows b)
    (picked : run ∈ rows)
    (connected : (Resolver.combine (routes.map fun route =>
      resolver route.authority route.endpoint none
        (fun job _ => WorkEvidence.encode job.drvPath job.outputs) budget)).open run c = .ok attached d)
    (first : attached.observe u = .ok (.ok .registered) v)
    (done : attached.coordinate reg limit polling callback u = .ok (.ok marker) w) :
    ∃ raw x, initial.Recorded old (p, n) token force replayed raw s x ∧
      run.scope = (p, n) ∧ run.triggerId = token ∧ run.force = force ∧
      Decodes (p, n) token raw run ∧ (wake run x).state = t ∧
      raw.attempt.invocation.toNat = id ∧ rows = #[run] ∧
      run.binding.producer.shards = none ∧
      attached.receipt = run ∧ attached.source = run.binding.producer.reportSource ∧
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
  obtain ⟨_, _, parsed, accepted⟩ := submit_registered_iff.mp submitted
  rw [decoded] at parsed
  cases parsed
  obtain ⟨valid, call⟩ := registration_iff.mp accepted
  rw [start] at call
  obtain ⟨receipt, x, registered, number, woke⟩ := (registered_iff valid).mp call
  obtain ⟨raw, recorded, matched⟩ := register_recorded uses registered
  have hit := protected_page serving (covered _ _ recorded)
  rw [← matched.attempt, number] at hit
  rw [hit] at page
  have exactPage := singleton opened matched page
  cases read.symm.trans exactPage
  simp only [Array.mem_singleton] at picked
  subst run
  obtain ⟨route, one, available, connection⟩ := ScheduledRead.unique connected
  obtain ⟨same, source, authority, profile, op, endpoint, m, y, z, result, operation,
    resolved, checked, invoked⟩ := connected_start available connection first done
  rw [matched.attempt] at invoked number
  obtain ⟨project, identity, requested⟩ := receipt.property
  simp only [resolver, journalResolver, accepts, Bool.and_eq_true, beq_iff_eq] at available
  refine ⟨raw, x, recorded, project, identity, requested, matched, woke, number, rfl,
    Option.isNone_iff_eq_none.mp available.1.1, same, source, route, ?_, authority,
    profile, op, endpoint, m, y, z, result, operation, resolved, checked, invoked⟩
  convert one using 2
  funext r
  apply Bool.eq_iff_iff.mpr
  simp [resolver, journalResolver, accepts, authority, operation, available.1.1]
  exact eq_comm

end Hydra.Web.Jobsets.NativeAttribution
