import Batteries.Tactic.OpenPrivate
import HydraWebLaws.Http.Endpoint
import HydraWebLaws.Jobsets.GatewayObservation
import HydraWebLaws.Jobsets.ScheduledRead
import HydraWebLaws.Jobsets.NativeAttribution.History
import HydraWebLaws.Http.ReadRecovery
import HydraWeb.Jobsets.IetsDurableEvaluator
import HydraWeb.Jobsets.Remote
import HydraFoundation.EST

/-! A direct evaluator Start observed after a registered HTTP trigger.
The recovery call can use a replacement service. Pair one receipt on the
protected page with a successful coordinator call beginning at an unbound
journal. Reserved and sharded starts follow different code paths. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller Hydra.Evaluator DurableEvaluator
open IetsDurableEvaluator DurableService
open private journalResolver in IetsDurableEvaluator.resolver
open private accepts retainedProfile in journalResolver
open private DurableEvaluator.coordinate DurableEvaluator.observe in DurableEvaluator.session
local notation "Token" => ST.Internal.Void IO.RealWorld
open private ScheduledRead.unique from HydraWebLaws.Jobsets.ScheduledRead
open private singleton from HydraWebLaws.Jobsets.NativeAttribution.History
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
  erw [Hydra.EST.bind_of_ok _ first] at done
  obtain ⟨cancel, r, check, next⟩ := Hydra.EST.bind_ok.mp done
  cases cancel
  · obtain ⟨_, v, call, _⟩ := Hydra.EST.bind_ok.mp next
    exact ⟨r, v, check, call⟩
  · cases next

variable {run : DurableReceipt} {attached : Session ByteArray} {s t : Token}

private theorem retained_key {profile executable}
    (read : retainedProfile run s = .ok (profile, executable) t) :
    profile.key = run.binding.producer.profile ∧ profile.source = run.binding.source := by
  unfold retainedProfile at read
  cases raw : String.fromUTF8? run.binding.producer.journalSource <;> rw [raw] at read
  · cases read
  obtain ⟨_, _, _, read⟩ := Hydra.EST.bind_ok.mp read
  obtain ⟨_, _, _, read⟩ := Hydra.EST.bind_ok.mp read
  cases read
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
  split at connected <;> try cases connected
  cases op : run.binding.producer.operation <;> rw [op] at connected <;> try cases connected
  obtain ⟨⟨profile, executable⟩, _, prof, rest⟩ := Hydra.EST.bind_ok.mp connected
  obtain ⟨⟨alternate, source⟩, _, binding, last⟩ := Hydra.EST.bind_ok.mp rest
  split at last <;> try cases last
  rename_i valid
  simp only [Bool.and_eq_true, beq_iff_eq] at valid
  have launch : profile.launchBinding executable = .ok (alternate, run.binding.producer.journalSource) := by
    change IO.ofExcept (profile.launchBinding executable) _ = .ok (alternate, source) _ at binding
    rw [← valid.1]
    cases h : profile.launchBinding executable <;> rw [h] at binding <;> cases binding
    rfl
  obtain ⟨endpoint, _, resolved, tail⟩ := Hydra.EST.bind_ok.mp last
  cases tail
  obtain ⟨y, z, checked, launched⟩ := started first done
  obtain ⟨result, _, invoked, ok⟩ := Hydra.EST.bind_ok.mp launched
  cases result with
  | error => cases ok
  | ok admission =>
    cases ok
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
theorem registered_start {front : Jobset.Service} {initial replacement : DurableService}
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
