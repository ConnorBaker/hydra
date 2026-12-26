module

public import HydraWebGatewayLaws.Jobsets.ScheduledRead
import all HydraWebGatewayLaws.Jobsets.ScheduledRead
public import HydraEvaluationLaws.Remote.Poll
import HydraWebGatewayLaws.Jobsets.IOBridge
import all HydraAdmission.RemoteEvaluationWork
import all HydraEvaluationApi.JournalAuthority
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraRegistry.EvaluationWork
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWeb.Jobsets.IetsDurableEvaluator
import all HydraWeb.Jobsets.NamedQueue.Core
import all HydraWeb.Jobsets.EvaluationAdmission
import all HydraWeb.Jobsets.Remote.Config
import all HydraWeb.Jobsets.Remote.Scheduled

/-! Compatibility and routing laws for successor-attempt terminal evaluation
observation across `IetsDurableEvaluator`, `DurableEvaluator`, and
`RemoteEvaluator.inspectAttempt`. -/

namespace Hydra.Web.Jobsets.SuccessorEvaluation

open Hydra.Controller Hydra.Evaluator Hydra.Protocol Hydra.WP
open RealizationHandoff (SelectedIntent)

local notation "Token" => World
local notation "Rows" => Array (SelectedIntent × Hydra.Completion.Key)
local notation "Event" => Iets.Report × String

/-- A successor grant routes to a valid provisioned authority distinct from the
original registration's retained authority. -/
public theorem acceptsSuccessor_distinct_valid {a orig : String}
    (valid : JournalAuthority.valid a) (distinct : orig ≠ a) :
    IetsDurableEvaluator.acceptsSuccessor a (some a) (some orig) = true := by
  unfold IetsDurableEvaluator.acceptsSuccessor
  simp [valid, bne_iff_ne, distinct]

/-- A successor observer matches a valid, non-sharded receipt whose granted
authority is valid and distinct from any retained original authority. -/
public theorem observerAt_available_successor
    (authority endpoint winner attempt expectedSource encode)
    (run : DurableReceipt) (reconstructionBytes : Nat := Grpc.maxReportBytes) :
    (IetsDurableEvaluator.observerAt authority endpoint winner attempt expectedSource true encode
      reconstructionBytes).available run ↔
      run.binding.producer.shards = none ∧ winner = authority ∧ JournalAuthority.valid authority ∧
      (∀ original, run.binding.producer.authority = some original → original ≠ authority) ∧
      run.binding.producer.operation.isSome := by
  cases h : run.binding.producer.authority <;>
    simp [IetsDurableEvaluator.observerAt, IetsDurableEvaluator.journalResolverAt,
      IetsDurableEvaluator.acceptsSuccessor, h, bne_iff_ne, and_assoc]

/-- Opening a successor observer attaches a `sessionAt` for the explicit
successor attempt and expected source without altering the retained receipt. -/
private theorem observerAt_connected_successor
    {authority endpoint winner succAttempt expectedSource encode reconstructionBytes}
    {run : DurableReceipt} {s t : Token} {attached : DurableEvaluator.Session ByteArray}
    (ok : (IetsDurableEvaluator.observerAt authority endpoint winner (some succAttempt)
      expectedSource true encode reconstructionBytes).connect run s = .ok attached t) :
    ∃ provider route v,
      ∃ ev : DurableEvaluator Event Iets.Job Iets.Diagnostic Iets.Job ByteArray,
        EvaluationAdmission.endpointFor authority endpoint reconstructionBytes v = .ok route t ∧
        attached = DurableEvaluator.sessionAt run succAttempt ev ∧
        ev.source = expectedSource.getD run.binding.producer.reportSource ∧
        ev.reader = IetsDurableEvaluator.journal provider route.reader := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok ok
  simp only [IetsDurableEvaluator.observerAt, IetsDurableEvaluator.journalResolverAt, ite_true]
  set_option experimental.vcgen true in vcgen; simp_all [EIO.pure_ok_iff]
  exact ⟨_, _, ⟨_, ‹EvaluationAdmission.endpointFor _ _ _ _ = _›⟩,
    _, ‹DurableEvaluator.sessionAt _ _ _ = attached›.symm, rfl, rfl⟩

/-- A sealed successor session pulls from the unique matching successor route
at the resolved successor attempt and expected report source. -/
public def ServedSuccessor (session : DurableEvaluator.Session ByteArray) (routes : Array RemoteEvaluator)
    (authority : String) (succAttempt : Journal.Attempt) (expectedSource : Option ByteArray)
    (run : DurableReceipt) (marker : Journal.Terminal EvaluationOutcome) (s t : Token)
    (reconstructionBytes : Nat := Grpc.maxReportBytes) : Prop :=
  ∃ route, routes.filter (fun r => r.authority == authority) = #[route] ∧
    JournalAuthority.valid route.authority ∧
    (∀ original, run.binding.producer.authority = some original → original ≠ route.authority) ∧
    ∃ id : JournalAuthority.Id, id.val = authority ∧
    ∃ encode u, (IetsDurableEvaluator.observerAt route.authority route.endpoint authority
      (some succAttempt) expectedSource true encode reconstructionBytes).connect run s = .ok session u ∧
      session.observe u = .ok (.ok (.sealed marker)) t ∧
      ∃ provider, ScheduledRead.Pull
        (IetsDurableEvaluator.journal provider
          (Grpc.readerAtAuthority route.endpoint id reconstructionBytes).reader)
        succAttempt (expectedSource.getD run.binding.producer.reportSource) marker u t

private theorem servedAt_successor {routes : Array RemoteEvaluator} {winner : String}
    {succAttempt : Journal.Attempt} {expectedSource : Option ByteArray}
    {encode : Iets.Job → String → ByteArray} {run : DurableReceipt}
    {reconstructionBytes : Nat} {session : DurableEvaluator.Session ByteArray}
    {marker : Journal.Terminal EvaluationOutcome} {s u t : Token}
    (opened : (DurableEvaluator.Resolver.combine (routes.map fun route =>
      IetsDurableEvaluator.observerAt route.authority route.endpoint winner (some succAttempt)
        expectedSource true encode reconstructionBytes)).openAt run expectedSource s =
        .ok session u)
    (observed : session.observe u = .ok (.ok (.sealed marker)) t) :
    session.receipt = run ∧ session.source = expectedSource.getD run.binding.producer.reportSource ∧
      ServedSuccessor session routes winner succAttempt expectedSource run marker s t
        reconstructionBytes := by
  obtain ⟨route, one, available, call⟩ := ScheduledRead.unique_openAt opened
  obtain ⟨shards, rfl, valid, distinct, op⟩ :=
    (observerAt_available_successor route.authority route.endpoint winner (some succAttempt)
      expectedSource encode run reconstructionBytes).mp available
  obtain ⟨provider, _, _, _, served, rfl, src, reader⟩ := observerAt_connected_successor call
  have markerPrefix := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  unfold EvaluationAdmission.endpointFor at served
  simp only [markerPrefix, ite_true, JournalAuthority.parse, valid, dite_true,
    EIO.bind_ok_iff, IO.ofExcept_ok_iff, EIO.pure_ok_iff] at served
  obtain ⟨_, _, ⟨⟨_⟩, rfl⟩, rfl, rfl⟩ := served
  have pull := ScheduledRead.sessionAt_pull observed
  rw [src, reader] at pull
  refine ⟨rfl, src, route, ?_, valid, distinct, ⟨_, valid⟩, rfl, encode, _, call, observed, provider, pull⟩
  convert one using 2; funext r; apply Bool.eq_iff_iff.mpr
  simp only [observerAt_available_successor, shards, op, beq_iff_eq]
  exact ⟨fun h => by rw [h]; exact ⟨trivial, rfl, valid, distinct, trivial⟩,
    fun h => h.2.1.symm⟩

/-- For an assignment-1 grant with a resolved successor attempt,
`RemoteEvaluator.inspectAttempt` routes to the unique matching successor
authority and pulls from its endpoint at the successor attempt and source. -/
public theorem inspectAttempt_routes_successor
    {routes : Array RemoteEvaluator}
    {assignment : DurableReceipt → IO (Option (NamedQueue.EvaluationGrant × Rows))}
    {attemptCb : DurableReceipt → IO (Option Journal.Attempt)}
    {producerSource : DurableReceipt → IO (Option ByteArray)}
    {run : DurableReceipt} {reconstructionBytes : Nat}
    {grant : NamedQueue.EvaluationGrant} {found : Rows}
    {session : DurableEvaluator.Session ByteArray} {marker : Journal.Terminal EvaluationOutcome}
    {succAttempt : Journal.Attempt} {s t : Token}
    (succGrant : grant.assignment = 1)
    (ok : RemoteEvaluator.inspectAttempt routes assignment attemptCb run reconstructionBytes producerSource s =
      .ok (some (grant, found, .ok (session, .ok (.sealed marker)))) t)
    (pinned : ∀ u v a, assignment run s = .ok (some (grant, found)) u →
      attemptCb run u = .ok a v → a = some succAttempt) :
    ∃ u v w targetSource,
      assignment run s = .ok (some (grant, found)) u ∧
      attemptCb run u = .ok (some succAttempt) v ∧
      producerSource run v = .ok targetSource w ∧
      session.receipt = run ∧
      session.source = targetSource.getD run.binding.producer.reportSource ∧
      ServedSuccessor session routes grant.authority succAttempt targetSource run marker w t
        reconstructionBytes := by
  unfold RemoteEvaluator.inspectAttempt RemoteEvaluator.inspectAttemptWith at ok
  simp only [Bool.not_true, Bool.false_or] at ok
  obtain ⟨ans, u, hAssign, ok⟩ := EIO.bind_ok ok
  cases ans with
  | none => cases (EIO.pure_ok ok).1
  | some gr =>
    rcases gr with ⟨grGrant, grRows⟩
    dsimp only at ok
    obtain ⟨a, v, hAttempt, ok⟩ := EIO.bind_ok ok
    obtain ⟨targetSource, w, hSource, ok⟩ := EIO.bind_ok ok
    obtain ⟨res, z, hBase, ok⟩ := EIO.bind_ok ok
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok ok
    cases hEq
    have ha : a = some succAttempt := pinned u v a hAssign hAttempt
    subst ha
    have hAction := EIO.lift_toBaseIO_ok hBase
    rw [succGrant] at hAction
    simp only [show (some succAttempt).isNone = false from rfl, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, show decide (1 > 0) = true from rfl] at hAction
    obtain ⟨sess, x, hOpen, hObs⟩ := EIO.bind_ok hAction
    obtain ⟨obs, y, hRead, hRet⟩ := EIO.bind_ok hObs
    obtain ⟨hPair, rfl⟩ := EIO.pure_ok hRet
    cases hPair
    obtain ⟨rfl, hSrc, hServed⟩ := servedAt_successor hOpen hRead
    exact ⟨u, v, w, targetSource, hAssign, hAttempt, hSource, rfl, hSrc, hServed⟩

end Hydra.Web.Jobsets.SuccessorEvaluation
