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

/-- A successor grant never accepts the original retained authority itself. -/
public theorem acceptsSuccessor_rejects_same {a : String} :
    IetsDurableEvaluator.acceptsSuccessor a (some a) (some a) = false := by
  simp [IetsDurableEvaluator.acceptsSuccessor]

/-- Any authority differing from the granted winner is rejected. -/
public theorem acceptsSuccessor_rejects_mismatch {a winner : String} {retained : Option String}
    (mismatch : winner ≠ a) :
    IetsDurableEvaluator.acceptsSuccessor a (some winner) retained = false := by
  have ne : (winner == a) = false := beq_eq_false_iff_ne.mpr mismatch
  simp [IetsDurableEvaluator.acceptsSuccessor, ne]

/-- With no attempt/source override and `successor = false`, `observerAt` matches
the original `observer` availability and connection behavior. -/
public theorem observerAt_none_false_available
    (authority : String) (endpoint : Grpc.Endpoint) (winner : String)
    (encodeWork : Iets.Job → String → ByteArray)
    (reconstructionBytes : Nat) (run : DurableReceipt) :
    (IetsDurableEvaluator.observerAt authority endpoint winner none none false encodeWork
        reconstructionBytes).available run =
      (IetsDurableEvaluator.observer authority endpoint winner encodeWork reconstructionBytes).available run := by
  simp [IetsDurableEvaluator.observerAt, IetsDurableEvaluator.observer,
    IetsDurableEvaluator.journalResolverAt, IetsDurableEvaluator.journalResolver]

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
public theorem observerAt_connected_successor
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

private theorem sessionAt_pull {run : DurableReceipt} {succAttempt : Journal.Attempt}
    {marker : Journal.Terminal EvaluationOutcome}
    {ev : DurableEvaluator Event Iets.Job Iets.Diagnostic Iets.Job ByteArray}
    {s t : Token}
    (observed : (DurableEvaluator.sessionAt run succAttempt ev).observe s = .ok (.ok (.sealed marker)) t) :
    ScheduledRead.Pull ev.reader succAttempt ev.source marker s t := by
  unfold DurableEvaluator.sessionAt DurableEvaluator.observeAt at observed
  obtain ⟨_, _, lifted, last⟩ := ExceptT.bind_ok observed
  obtain ⟨answer, _, pulled, done⟩ := EIO.bind_ok (ExceptT.lift_ok_iff.mp lifted)
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  cases answer with
  | error err => cases err <;> cases (EIO.pure_ok last).1
  | ok p =>
    cases retained : p.terminal <;> simp only [Except.map, retained] at last
    · cases (EIO.pure_ok last).1
    · obtain ⟨hseal, rfl⟩ := EIO.pure_ok last; cases hseal
      let cursor : EvaluationPages.Cursor ByteArray EvaluationOutcome := .initial succAttempt ev.source
      obtain ⟨_, page, call, accepted, rfl⟩ := Remote.Poll.fresh (before := cursor) pulled
      unfold ScheduledRead.Pull
      refine ⟨page, call, retained, accepted, ?_, EvaluationPages.exchange_trace cursor 1 (.page page)⟩
      by_cases drained : (cursor.advance page).Drained
      · exact ⟨_, .finish _ _ _ accepted drained, rfl⟩
      · exact ⟨_, .more _ _ _ accepted drained, rfl⟩

private theorem unique_openAt {α : Type} {resolve : α → DurableEvaluator.Resolver ByteArray}
    {xs : Array α} {run : DurableReceipt} {expectedSource : Option ByteArray}
    {session : DurableEvaluator.Session ByteArray} {s t : Token}
    (opened : (DurableEvaluator.Resolver.combine (xs.map resolve)).openAt run expectedSource s =
      .ok session t) :
    ∃ x, xs.filter (fun x => (resolve x).available run) = #[x] ∧
      (resolve x).available run ∧ (resolve x).connect run s = .ok session t := by
  unfold DurableEvaluator.Resolver.openAt DurableEvaluator.Resolver.combine at opened
  dsimp only at opened
  split at opened
  case isFalse => exact (EIO.throw_bind_ok_absurd opened).elim
  rename_i count
  have size := beq_iff_eq.mp count
  rw [Array.filter_map, Array.size_map] at size
  obtain ⟨x, one⟩ := Array.size_eq_one_iff.mp size
  rw [Array.filter_map, one] at opened
  obtain ⟨_, _, call, done⟩ := EIO.bind_ok opened
  split at done
  · obtain ⟨⟨_⟩, rfl⟩ := EIO.pure_ok done
    simp only [Function.comp_def] at one
    rw [show #[x].map resolve = #[resolve x] by simp] at call
    exact ⟨x, one, (Array.mem_filter.mp (show x ∈ xs.filter (fun x => (resolve x).available run) by
      rw [one]; simp)).2, call⟩
  · exact (EIO.throw_bind_ok_absurd done).elim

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
  obtain ⟨route, one, available, call⟩ := unique_openAt opened
  obtain ⟨shards, rfl, valid, distinct, op⟩ :=
    (observerAt_available_successor route.authority route.endpoint winner (some succAttempt)
      expectedSource encode run reconstructionBytes).mp available
  obtain ⟨provider, _, _, _, served, rfl, src, reader⟩ := observerAt_connected_successor call
  have markerPrefix := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  unfold EvaluationAdmission.endpointFor at served
  simp only [markerPrefix, ite_true, JournalAuthority.parse, valid, dite_true,
    EIO.bind_ok_iff, IO.ofExcept_ok_iff, EIO.pure_ok_iff] at served
  obtain ⟨_, _, ⟨⟨_⟩, rfl⟩, rfl, rfl⟩ := served
  have pull := sessionAt_pull observed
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
  unfold RemoteEvaluator.inspectAttempt at ok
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
