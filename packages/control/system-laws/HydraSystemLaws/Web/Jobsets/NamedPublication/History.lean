module

public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.NamedPublication
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraSystemLaws.Delivery.NamedDelivery.Publication
public import HydraSystemLaws.Delivery.NamedDelivery.Grpc
public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraQueueSQLiteLaws.NamedEvaluationConsumer.Service
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.History
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
public import HydraWebGatewayLaws.Jobsets.ScheduledRead
public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.StartObservation
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.Remote
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.NamedQueue
import all HydraWeb.Jobsets.NamedPublication
import all HydraWeb.Jobsets.NamedResult
import all HydraWeb.Jobsets.Verdict
import all HydraWeb.Jobsets.Durable
import all HydraJobsetApi.Service.Types
import all Std.Http.Data.Body.Full
import all HydraWebGatewayLaws.Http.ReadRecovery
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWebGatewayLaws.Jobsets.NativeAttribution.History
import all HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
import all HydraWebGatewayLaws.Jobsets.ScheduledRead
import all HydraAdmission.EvaluationEnrollment.Selection
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
import all HydraEvaluationApi.Journal
import all HydraSystemLaws.Delivery.NamedDelivery.Publication
import all HydraSystemLaws.Delivery.NamedDelivery.Grpc
import all HydraSystemLaws.Store.PublicationRefinement.Joint

namespace Hydra.Web.Jobsets.NamedPublication

open Hydra.Controller Hydra.Completion Hydra.WP Std.WP
open RealizationHandoff (SelectedIntent)

local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Hydra.Evaluator.Journal.Attempt → Prop

section History

open Hydra.Jobset
open scoped Hydra.Controller.RealizationInventory
open RealizationInventory (mapped)
open Hydra.Web.Jobsets.NamedQueue (openResults)

variable {s t : World} {index : Nat}

private theorem caught_some {α : Type} {action : EarlyReturnT (Option α) IO (Option α)} {x : α} :
    ((tryCatchThe IO.Error action fun _ => EarlyReturnT.return none) >>= fun e =>
      EarlyReturn.runK e pure pure : IO (Option α)) s = .ok (some x) t ↔
    ∃ v, action s = .ok v t ∧ EarlyReturn.runK v id id = some x := by
  constructor
  · intro ok
    obtain ⟨r, u, h, out⟩ := EIO.bind_ok ok
    have htry : action s = .ok r u ∨ ∃ e v, action s = .error e v ∧
        (EarlyReturnT.return none : EarlyReturnT (Option α) IO (Option α)) v = .ok r u := by
      apply Triple.of_ok h; set_option experimental.vcgen true in vcgen <;> subst_vars
      · left; assumption
      · right; exact ⟨_, _, by assumption, by assumption⟩
    rcases htry with ran | ⟨e, v, _, caught⟩
    · cases r <;> (obtain ⟨hEq, rfl⟩ := EIO.pure_ok out; exact ⟨_, ran, hEq⟩)
    · obtain ⟨rfl, rfl⟩ := EIO.pure_ok caught; cases (EIO.pure_ok out).1
  · rintro ⟨v, ran, found⟩
    let act : IO (Except (Option α) (Option α)) := action
    have htry : (tryCatch act fun _ => pure (.error none) : IO _) s = .ok v t := by
      apply Triple.ok_of; set_option experimental.vcgen true in vcgen <;> simp_all
    erw [EIO.bind_of_ok _ htry]
    cases v <;> cases found <;> exact EIO.pure_eq (some x) t

private abbrev Routes := Std.HashMap UInt64 Transport.Grpc.Endpoint

private def endpoint (worker : NamedRealizationConsumer.Route) : Transport.Grpc.Endpoint :=
  ⟨worker.host, worker.port.toUInt16, worker.timeoutMs.getD 5000⟩

private theorem configured {workers : List NamedRealizationConsumer.Route}
    {step : NamedRealizationConsumer.Route → Routes → IO (ForInStep Routes)}
    {initial routes : Routes} {claimant : UInt64} {route : Transport.Grpc.Endpoint}
    (ran : forIn workers initial step s = .ok routes t)
    (inserted : ∀ w m i y j, step w m i = .ok y j →
      y = .yield (m.insert w.claimant (endpoint w)))
    (found : routes[claimant]? = some route) :
    initial[claimant]? = some route ∨
      ∃ w ∈ workers, w.claimant = claimant ∧ endpoint w = route := by
  induction workers generalizing initial s with
  | nil => rw [List.forIn_nil] at ran; obtain ⟨rfl, rfl⟩ := EIO.pure_ok ran; exact .inl found
  | cons w rest ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨y, u, next, tail⟩ := EIO.bind_ok ran
    cases inserted _ _ _ _ _ next
    rcases ih tail with first | ⟨x, mem, same⟩
    · rw [Std.HashMap.getElem?_insert] at first
      split at first
      · rename_i same; exact .inr ⟨w, .head _, eq_of_beq same, Option.some.inj first⟩
      · exact .inl first
    · exact .inr ⟨x, .tail _ mem, same⟩

set_option maxHeartbeats 700000 in
/-- With retained observations enabled, a positive worker result came
from the authorized winner. Only a clean absence permits a live probe.
A stored answer ends the worker read in the lookup's final world. -/
public theorem result_source_iff {sqlite database : System.FilePath} {store : ReservedStore}
    {scope : String} {workers : Array NamedRealizationConsumer.Route} {activities : Bool}
    {reader : Nat → NamedResult.Reader} {activityRoute} {i j : World}
    (opened : openResults sqlite database store scope workers activities true i =
      .ok (reader, activityRoute) j) :
    ∃ (lineage : LedgerLineage) (routes : Std.HashMap UInt64 Transport.Grpc.Endpoint),
      store.lineage = some lineage ∧
      (∀ claimant route, routes[claimant]? = some route →
        ∃ w ∈ workers, w.claimant = claimant ∧
          (⟨w.host, w.port.toUInt16, w.timeoutMs.getD 5000⟩ : Transport.Grpc.Endpoint) = route) ∧
      ∀ (started : Nat) (q : NamedResult.Query) (r : NamedResult.Result q) (s t : World),
      reader started q s = .ok (some r) t ↔
        ∃ first a dispatch b route second c,
          (liftM IO.monoMsNow : IO Nat) s = .ok first a ∧
          routes.isEmpty = false ∧ first < started + 1000 ∧
          ResourceReservedSQLite.successfulDispatch sqlite database lineage scope q.key a =
            .ok (some dispatch) b ∧
          routes[dispatch.claimant]? = some route ∧ dispatch.assignment = q.assignment ∧
          (liftM IO.monoMsNow : IO Nat) b = .ok second c ∧ second < started + 1000 ∧
          let h : Agent.Control.DispatchHandle := ⟨q.key, dispatch⟩
          let read := Agent.NamedObservation.readUsing
            (Agent.Recovery.DirectObservation.read sqlite database lineage) scope h
          (∃ ev rows, read c = .ok (some (ev, rows)) t ∧
            NamedResult.recorded q h ev (if activities then rows else none) = some r) ∨
          (∃ u deadline v, read c = .ok none u ∧
            (liftM route.deadline : IO Nat) u = .ok deadline v ∧
            NamedResult.probe q scope h (WorkerDispatch.ScopedTransport.viaGrpc
              (fun service method body => route.callBefore (min (started + 1000) deadline)
                service method body)) v = .ok (some r) t) := by
  unfold openResults at opened
  rcases found : store.lineage with _ | lineage
  · simp only [found] at opened; exact (EIO.throw_ok_absurd opened).elim
  simp only [found] at opened
  obtain ⟨routes, _, built, done⟩ := EIO.bind_ok opened
  obtain ⟨hEq, rfl⟩ := EIO.pure_ok done; cases hEq
  refine ⟨lineage, routes, rfl, fun claimant route found => ?_, fun started q r s t => ?_⟩
  · rw [← Array.forIn_toList] at built
    simpa [endpoint] using configured built (by
      intro w m i y j step; split at step
      · obtain ⟨rfl, rfl⟩ := EIO.pure_ok step; rfl
      · exfalso; apply Triple.of_ok step; set_option experimental.vcgen true in vcgen) found
  dsimp only; refine caught_some.trans ⟨?_, ?_⟩
  · rintro ⟨v, ok, result⟩
    obtain ⟨first, a, time, ok⟩ := EIO.bind_ok ok
    split at ok
    · obtain ⟨hEq, _⟩ := EIO.pure_ok ok; cases hEq; cases result
    rename_i early
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Nat.not_le] at early
    obtain ⟨_ | dispatch, b, won, ok⟩ := EIO.bind_ok ok
    · obtain ⟨hEq, _⟩ := EIO.pure_ok ok; cases hEq; cases result
    dsimp only at ok
    rcases routed : routes[dispatch.claimant]? with _ | route
    · simp only [routed] at ok; obtain ⟨hEq, _⟩ := EIO.pure_ok ok; cases hEq; cases result
    simp only [routed] at ok; split at ok
    case isFalse => obtain ⟨hEq, _⟩ := EIO.pure_ok ok; cases hEq; cases result
    rename_i same; simp only [↓reduceIte] at ok
    obtain ⟨second, c, tick, ok⟩ := EIO.bind_ok ok
    split at ok
    · obtain ⟨hEq, _⟩ := EIO.pure_ok ok; cases hEq; cases result
    rename_i left
    refine ⟨first, a, dispatch, b, route, second, c, time, early.1, early.2, won, routed,
      eq_of_beq same, tick, Nat.lt_of_not_ge left, ?_⟩
    obtain ⟨_ | ⟨ev, rows⟩, d, read, ok⟩ := EIO.bind_ok ok
    · obtain ⟨deadline, v, atRoute, probed⟩ := EIO.bind_ok ok
      obtain ⟨_, _, live, done⟩ := EIO.bind_ok probed
      obtain ⟨hEq, rfl⟩ := EIO.pure_ok done; cases hEq; cases result
      exact .inr ⟨d, deadline, v, read, atRoute, live⟩
    · obtain ⟨hEq, rfl⟩ := EIO.pure_ok ok; cases hEq; exact .inl ⟨ev, rows, read, result⟩
  · rintro ⟨first, a, dispatch, b, route, second, c, time, enabled, early, won, routed, same,
      tick, left, source⟩
    erw [EIO.bind_of_ok _ time]
    simp only [enabled, Nat.not_le.mpr early, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    erw [EIO.bind_of_ok _ won]; simp only [routed, same, beq_self_eq_true, ↓reduceIte]
    erw [EIO.bind_of_ok _ tick]; simp only [Nat.not_le.mpr left, ↓reduceIte]
    rcases source with ⟨ev, rows, recorded, returned⟩ | ⟨u, deadline, v, miss, atRoute, live⟩
    · erw [EIO.bind_of_ok _ recorded]; exact ⟨_, EIO.pure_eq _ t, returned⟩
    · erw [EIO.bind_of_ok _ miss]; dsimp only
      erw [EIO.bind_of_ok _ atRoute, EIO.bind_of_ok _ live]; exact ⟨_, EIO.pure_eq _ t, rfl⟩

private theorem mappedAt {α β : Type} {xs : Array α} {ys : Array β} {f : Nat → α → BaseIO β}
    (done : xs.mapIdxM f s = ⟨ys, t⟩) :
    ys.size = xs.size ∧ ∀ (index : Nat) y, ys[index]? = some y →
    ∃ x a b, xs[index]? = some x ∧ f index x a = ⟨y, b⟩ := by
  have loop (n j : Nat) (h : n + j = xs.size) (acc : Array β) (len : acc.size = j) (u : World)
      (out : Array.mapFinIdxM.map xs (fun i x _ => f i x) n j h acc u = ⟨ys, t⟩) :
      ys.size = xs.size ∧ ∀ (index : Nat) y, ys[index]? = some y →
      acc[index]? = some y ∨ ∃ x a b, xs[index]? = some x ∧ f index x a = ⟨y, b⟩ := by
    induction n generalizing j acc u with
    | zero => rw [Array.mapFinIdxM.map.eq_1, BaseIO.pure_eq] at out; cases out; exact ⟨by omega, fun _ _ => .inl⟩
    | succ n ih =>
      rw [Array.mapFinIdxM.map.eq_2, BaseIO.bind_eq] at out
      have bound : j < xs.size := by omega
      let step := f j xs[j] u
      obtain ⟨size, entries⟩ := ih (j + 1) (by omega) (acc.push step.val) (by simp [len]) step.state out
      refine ⟨size, fun index y row => (entries index y row).elim (fun first => ?_) .inr⟩
      rw [Array.getElem?_push, len] at first
      split at first
      · cases first; subst index; exact .inr ⟨_, u, step.state, Array.getElem?_eq_getElem bound, rfl⟩
      · exact .inl first
  obtain ⟨size, rows⟩ := loop xs.size 0 rfl _ (show (Array.emptyWithCapacity xs.size : Array β).size = 0 from rfl) s done
  exact ⟨size, fun i y row => (rows i y row).resolve_left (by simp)⟩

private theorem before {α β : Type} {xs : Array α} {ys : Array β} {f : α → IO β}
    {y : β} (done : xs.mapM f s = .ok ys t) (row : ys[index]? = some y) :
    ∃ x a b, xs[index]? = some x ∧ f x a = .ok y b := by
  obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp row
  have rel := mapped done
  have lt : index < xs.size := by simpa using (show index < xs.toList.length by rw [rel.length_eq]; simpa)
  obtain ⟨a, b, action⟩ := rel.get (i := index) (by simpa) (by simpa)
  exact ⟨_, a, b, Array.getElem?_eq_getElem lt, by simpa using action⟩

private def Consulted (pending : Pending) (original build : Build) (pub : Publication) : Prop :=
  original.publication = some pub ∨
  ∃ read deadline a b now c,
    pending.observe = some read ∧ read deadline a = ⟨some pub, b⟩ ∧
    IO.monoMsNow b = ⟨now, c⟩ ∧ now < deadline ∧ build = display original (some pub)

variable {build : Build} {pub : Publication}

/-- The page keeps every worker row in order. A change to a row requires
its own successful callback between two checks against the page deadline.
The checks constrain that callback only, even if other rows also change. -/
public theorem enrich_rows {budget : Nat} {pending : Array Pending} {original builds : Array Build}
    (run : enrich budget pending original s = ⟨builds, t⟩) :
    builds.size = original.size ∧
    ∀ (i : Nat) row, builds[i]? = some row →
      ∃ raw, original[i]? = some raw ∧
        (row = raw ∨ ∃ read pub a start b c finish d,
          let deadline := (IO.monoMsNow s).val + budget
          (pending[i]?.bind Pending.observe) = some read ∧
          IO.monoMsNow a = ⟨start, b⟩ ∧ start < deadline ∧
          read deadline b = ⟨some pub, c⟩ ∧
          IO.monoMsNow c = ⟨finish, d⟩ ∧ finish < deadline ∧
          row = { raw with publication := some pub, message := none }) := by
  unfold enrich at run; rw [BaseIO.bind_eq] at run
  obtain ⟨size, rows⟩ := mappedAt run
  refine ⟨size, fun i row shown => ?_⟩
  obtain ⟨raw, a, _, hx, call⟩ := rows i row shown
  refine ⟨raw, hx, ?_⟩
  cases obs : pending[i]?.bind Pending.observe with
  | none => rw [obs] at call; dsimp only at call; rw [BaseIO.pure_eq] at call; cases call; exact .inl rfl
  | some read =>
    rw [obs] at call; dsimp only at call; rw [BaseIO.bind_eq] at call
    split at call
    · rw [BaseIO.pure_eq] at call; cases call; exact .inl rfl
    rename_i early; rw [BaseIO.bind_eq, BaseIO.bind_eq] at call
    split at call
    · rw [BaseIO.pure_eq] at call; cases call; exact .inl rfl
    rename_i timely; rw [BaseIO.pure_eq] at call; cases call
    cases answer : (read ((IO.monoMsNow s).val + budget) (IO.monoMsNow a).state).val with
    | none => exact .inl rfl
    | some value =>
      exact .inr ⟨read, value, a, _, _, _, _, _, rfl, rfl, Nat.lt_of_not_ge early,
        by rw [← answer], rfl, Nat.lt_of_not_ge timely, rfl⟩

private theorem enriched {budget : Nat} {pending : Array Pending} {original builds : Array Build}
    (h : (liftM (enrich budget pending original) : IO _) s = .ok builds t)
    (shown : builds[index]? = some build) (published : build.publication = some pub)
    : ∃ raw, original[index]? = some raw ∧
      ∀ p, pending[index]? = some p → Consulted p raw build pub := by
  obtain ⟨raw, hx, result⟩ := (enrich_rows (EIO.lift_BaseIO_ok h)).2 index build shown
  refine ⟨raw, hx, fun p deferred => ?_⟩
  rcases result with rfl | ⟨read, value, _, _, b, c, finish, d, obs, _, _, got, tick, timely, rfl⟩
  · exact .inl published
  cases published
  exact .inr ⟨read, _, b, c, finish, d, by simpa [deferred] using obs, got, tick, timely, rfl⟩

variable {service : RemoteService} {gateway : NamedQueue.Gateway} {observer : Observer}
  {run : DurableReceipt} {grant : NamedQueue.EvaluationGrant}

/-- One worker result and timely observation at the same selected row. -/
public def Witness (gateway : NamedQueue.Gateway) (observer : Observer)
    (run : DurableReceipt) (grant : NamedQueue.EvaluationGrant)
    (row : SelectedIntent × Key) (build : Build) (pub : Publication) : Prop :=
  ∃ q : NamedResult.Query, ∃ result : NamedResult.Result q, ∃ started evidence message a b c d deadline u v now w,
    q.key = row.2 ∧ q.selection = ⟨row.1.origin.name, row.1.origin.selection⟩ ∧
    gateway.progress q.key a = .ok (.terminal q.assignment .succeeded, message) b ∧
    WorkEvidence.decode row.1 b = .ok evidence c ∧
    q.derivationPath = evidence.derivationPath ∧ q.outputs = evidence.outputs ∧
    gateway.results started q c = .ok (some result) d ∧
    observer.read run grant row.1 q result deadline u = ⟨some pub, v⟩ ∧
    IO.monoMsNow v = ⟨now, w⟩ ∧ now < deadline ∧
    build.selection = q.selection ∧ build.derivationPath = q.derivationPath ∧
    build.outputPath = some result.evidence.outputPath ∧ build.status = .succeeded

private theorem unchanged {q : NamedResult.Query} (r : NamedResult.Result q)
    (scope route ms) (u : World) :
    ((r.withActivities scope route ms) u).val.evidence = r.evidence := by
  unfold NamedResult.Result.withActivities
  split
  · rw [BaseIO.pure_eq]
  rw [BaseIO.bind_eq, BaseIO.pure_eq]
  split <;> rfl

private theorem worker {started deadline : Nat}
    {intent : SelectedIntent} {key : Key} {p : Pending} {raw : Build} {a b : World}
    (read : Hydra.Web.Jobsets.scheduledBuild gateway (some observer) started intent key (some (run, grant)) s = .ok p t)
    (done : (liftM (p.finish deadline) : IO Build) a = .ok raw b)
    (seen : Consulted p raw build pub) :
    Witness gateway observer run grant (intent, key) build pub := by
  apply Triple.of_ok read
  unfold Hydra.Web.Jobsets.scheduledBuild
  set_option experimental.vcgen true in vcgen <;> simp_all
  · subst_vars
    have hfin := EIO.lift_BaseIO_ok done; dsimp only at hfin
    rw [BaseIO.bind_eq, BaseIO.map_eq] at hfin; cases hfin
    rcases seen with h | ⟨read, time, u, v', now, z, obs, call, tick, timely, rfl⟩
    · cases h
    cases obs
    exact ⟨_, _, started, _, _, s, _, _, _, time, u, v', now, z, rfl, rfl, ‹_›, ‹_›, rfl, rfl, ‹_›,
      call, tick, timely, rfl, rfl,
      congrArg (fun e : Hydra.Agent.Control.Evidence => some e.outputPath) (unchanged _ _ _ _ _), rfl⟩
  all_goals
    subst_vars
    have hfin := EIO.lift_BaseIO_ok done; dsimp only at hfin
    rw [BaseIO.pure_eq] at hfin; cases hfin
    first
    | (rcases seen with h | ⟨read, time, u, v', now, z, obs, call, tick, timely, rfl⟩
       · cases h
       cases obs
       exact ⟨_, _, started, _, _, s, _, _, _, time, u, v', now, z, rfl, rfl, ‹_›, ‹_›, rfl, rfl, ‹_›,
         call, tick, timely, rfl, rfl, rfl, rfl⟩)
    | (rcases seen with h | ⟨_, _, _, _, _, _, h, _⟩ <;> cases h)

private theorem origin {shown : DurableService.Displayed run}
    (queue : RemoteService.scheduled service = some gateway)
    (installed : RemoteService.namedPublication service = some observer)
    (ordinary : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (read : Hydra.Web.Jobsets.RemoteService.readRun service run s = .ok shown t)
    : ∃ u, ∀ (index : Nat) (build : Build) (pub : Publication), shown.val.builds[index]? = some build → build.publication = some pub →
        ∃ grant selected entry v, gateway.evaluation run u = .ok (some (grant, selected)) v ∧
          selected[index]? = some entry ∧ Witness gateway observer run grant entry build pub := by
  unfold Hydra.Web.Jobsets.RemoteService.readRun at read
  simp only [queue, installed, ordinary, Hydra.Web.Jobsets.readScheduledRun,
    Hydra.Web.Jobsets.classifyScheduled, Hydra.Web.Jobsets.finishRun, pure_bind] at read
  obtain ⟨observed, u, _, read⟩ := EIO.bind_ok read
  refine ⟨u, fun index build pub row published => ?_⟩
  obtain ⟨found, v, inspected, h⟩ := EIO.bind_ok read
  rcases found with _ | ⟨grant, rows, result⟩
  all_goals
    obtain ⟨started, a, clock, h⟩ := EIO.bind_ok h
    obtain ⟨pending, b, first, h⟩ := EIO.bind_ok h
  case' some =>
    rcases answer : (Hydra.Web.Jobsets.classifyEvaluation result).2 with _ | ⟨terminal, session⟩
    all_goals rw [answer] at h
    case' some =>
      cases conflict : observed.bind RunObservation.reportConflict
      all_goals rw [conflict] at h
  all_goals split at h
  all_goals simp only [pure_bind] at h
  case' some.some.none.isFalse => obtain ⟨_, _, _, h⟩ := EIO.bind_ok h
  all_goals
    obtain ⟨_, _, _, h⟩ := EIO.bind_ok h; obtain ⟨_, _, second, h⟩ := EIO.bind_ok h
    obtain ⟨_, _, third, h⟩ := EIO.bind_ok h; obtain ⟨hEq, rfl⟩ := EIO.pure_ok h; cases hEq
    obtain ⟨raw, original, receipt⟩ := enriched third row published
    obtain ⟨p, _, _, deferred, finished⟩ := before second original
    obtain ⟨⟨intent, key⟩, _, _, entry, checked⟩ := before first deferred
    simp at entry
  all_goals
    unfold RemoteEvaluator.inspect at inspected
    obtain ⟨_ | ⟨g, items⟩, _, granted, inspected⟩ := EIO.bind_ok inspected
    · cases (EIO.pure_ok inspected).1
    obtain ⟨_, _, _, done⟩ := EIO.bind_ok inspected; obtain ⟨hEq2, rfl⟩ := EIO.pure_ok done; cases hEq2
    exact ⟨_, _, _, _, granted, entry, worker checked finished (receipt _ deferred)⟩

open Std.Http (URI)
open Hydra.Web.Http.Observation

/-- One successful GET fixes the exact displayed bytes, historical receipt
and input to the scheduler lookup. Each publication follows the worker and
receiver at its own index. A failed evaluator probe need not hide the
historical jobs, so no journal seal is inferred here. -/
public theorem published_get {front : Hydra.Jobset.Service}
    {req : Std.Http.Request Std.Http.Body.Stream} {p n epoch segment : String} {id : Nat}
    {path : URI.Path} {query : Option URI.Query} {ctx : Std.CancellationContext} {bytes : ByteArray}
    (queue : RemoteService.scheduled service = some gateway)
    (installed : RemoteService.namedPublication service = some observer)
    (ordinary : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service)
      (Hydra.Web.Jobsets.RemoteService.readRun service))
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (ok : ∃ response u, handleRequest front req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes) :
    ∃ detail t page a receipt shown u,
      front.run p n epoch id s = .ok (some detail) t ∧
      bytes = (if front.logsEnabled then (Lean.toJson detail).setObjVal! "logsEnabled" true
        else Lean.toJson detail).compress.toUTF8 ∧
      (RemoteService.durable service).inventoryPage (p, n) (id - 1).toUInt64 1 s = .ok page a ∧
      page[0]? = some receipt ∧ receipt.attempt.invocation.toNat = id ∧
      receipt.binding.producer.historyEpoch = some epoch ∧
      Hydra.Web.Jobsets.RemoteService.readRun service receipt a = .ok shown t ∧
      detail = ⟨p, n, epoch, receipt.binding.selections, shown.val, DurableService.restartParent receipt⟩ ∧
      ∀ (index : Nat) (build : Build) (pub : Publication), detail.run.builds[index]? = some build → build.publication = some pub →
        ∃ grant selected entry v, gateway.evaluation receipt u = .ok (some (grant, selected)) v ∧
          selected[index]? = some entry ∧ Witness gateway observer receipt grant entry build pub := by
  obtain ⟨_, _, answer, t, _, served, rendered⟩ :=
    (historical_body_iff front ctx s target method parts parsed bytes).mp ok
  have get := served; rw [route] at get
  obtain ⟨_, _, _, _, _, _, _, page, head, invocation, epoch, read, detail⟩ := DurableService.history_iff.mp get
  obtain ⟨u, atIndex⟩ := origin queue installed ordinary read
  refine ⟨answer.val, t, _, _, _, _, u, served, rendered, page, head, invocation, epoch, read, detail, ?_⟩
  rw [detail]; exact atIndex

/-- At the scheduled binding the selected key, grant, dispatched worker and
observed receiving root agree with this displayed job and output. The
reader receives JSON parsed from a separate registry lookup. A reader
must still substantiate its reply from a protected delivery record. -/
public theorem Witness.confirmed {cap : Capability} {sqlite db : System.FilePath} {cfg : NamedQueue.Config}
    {lineage : LedgerLineage} {scope : String} {entry : SelectedIntent × Key}
    (seen : Witness gateway (bind cap sqlite db cfg lineage scope) run grant entry build pub) :
    ∃ q : NamedResult.Query, ∃ r : NamedResult.Result q, ∃ started c d raw citation evidence
      a b registered remaining u v, ∃ root : Hydra.Store.PublicationEvidence.Artifact,
      gateway.results started q c = .ok (some r) d ∧
      r.handle.key = entry.2 ∧ r.handle.dispatch.assignment = q.assignment ∧
      build.selection = ⟨entry.1.origin.name, entry.1.origin.selection⟩ ∧
      build.derivationPath = q.derivationPath ∧ build.outputPath = some root.path ∧
      NamedDelivery.SQLite.Registration.read sqlite db cfg.ledger lineage.identity scope cfg.resourceLimits
        run.scope.1 run.scope.2 run.triggerId run.attempt.invocation
        build.selection.name build.selection.output a = .ok (citation, evidence, registered) b ∧
      (registered == raw) = true ∧
      NamedQueue.citedReport run grant.authority grant.operation grant.assignment
        { entry.1 with evidence := (Lean.Json.mkObj [("headlessReport", evidence)]).compress.toUTF8 } =
        .ok (build.derivationPath, q.outputs) ∧
      citation.request = entry.2.request ∧ citation.generation = entry.2.generation ∧
      0 < remaining ∧
      cap.reader remaining {
        selection := ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
          toString run.attempt.invocation, build.selection.name, build.selection.output⟩
        attempt := run.attempt.number, citation, evidence, winner := r.handle, receiver := cap.receiver
        workerPath := some r.evidence.outputPath, registration := some raw } u = ⟨.observed root, v⟩ ∧
      root.path = r.evidence.outputPath ∧ pub = ⟨cap.receiver, true, none⟩ ∧
      ∃ retained text initial,
        SQLiteJobsetRunRegistry.lookupExisting sqlite db
          (Lean.toJson run.scope).compress.toUTF8 run.triggerId.toUTF8 initial = .ok (some retained) a ∧
        String.fromUTF8? retained.binding = some text ∧ Lean.Json.parse text = .ok raw := by
  obtain ⟨q, r, _, _, _, _, _, _, _, _, _, _, _, _, key, job, _, _, _, _, result,
    observation, _, _, selection, drv, path, _⟩ := seen
  obtain ⟨raw, _, _, _, regWorld, _, _, _, root, registeredAt, read, same, cited, request, generation, _, time,
    answered, output, destination⟩ := read_confirmed observation
  rw [← selection] at read answered
  rw [← drv] at cited
  have hret : ∃ retained text initial,
      SQLiteJobsetRunRegistry.lookupExisting sqlite db
        (Lean.toJson run.scope).compress.toUTF8 run.triggerId.toUTF8 initial = .ok (some retained) regWorld ∧
      String.fromUTF8? retained.binding = some text ∧ Lean.Json.parse text = .ok raw := by
    apply Triple.of_ok registeredAt
    unfold registration
    set_option experimental.vcgen true in vcgen; grind
  exact ⟨q, r, _, _, _, raw, _, _, _, _, _, _, _, _, root, result, r.supported.1.trans key,
    r.supported.2.1, selection.trans job, drv, path.trans (congrArg some output.symm), read, same,
    cited, by rw [← key]; exact request, by rw [← key]; exact generation, time, answered, output,
    destination, hret⟩

open NamedDelivery.Publication

private theorem indexed_read {paths : AckPaths} {budget remaining : Nat}
    {client : Nat → NamedDelivery.Call} {q : Query} {root : Store.PublicationEvidence.Artifact}
    (ok : indexedReader paths budget client remaining q s = ⟨.observed root, t⟩) :
    ∃ path e u v order reference deadline,
      paths[(q.selection.project, q.selection.jobset, q.selection.invocation,
        q.selection.job, q.selection.output)]? = some path ∧
      loadAck path u = .ok (some e) v ∧ ReadAck path e u v ∧
      bindEntry q e = some (order, reference) ∧
      NamedDelivery.Publication.observe order reference (indexedCall client deadline) v = .ok (.observed root) t := by
  unfold indexedReader at ok
  split at ok
  case isTrue => rw [BaseIO.pure_eq] at ok; cases ok
  rw [BaseIO.bind_eq] at ok
  obtain ⟨e, v, order, reference, found, bound, live⟩ := observed_iff.mp ok
  unfold lookupAck at found
  cases selected : paths[(q.selection.project, q.selection.jobset, q.selection.invocation,
      q.selection.job, q.selection.output)]? with
  | none => rw [selected] at found; cases (EIO.pure_ok found).1
  | some path =>
    rw [selected] at found
    exact ⟨_, _, _, _, _, _, _, rfl, found, loadAck_read found, bound, live⟩

variable {cap : Capability} {sqlite db : System.FilePath} {cfg : NamedQueue.Config}
  {lineage : LedgerLineage} {scope : String} {row : SelectedIntent × Key}
  {paths : AckPaths} {client : Nat → NamedDelivery.Call}

/-- A published historical row served with the indexed reader matches
the protected occurrence even when another run won the same output. -/
public theorem Witness.indexed (installed : cap.reader = indexedReader paths cap.deadlineMs client)
    (seen : Witness gateway (bind cap sqlite db cfg lineage scope) run grant row build pub) :
    ∃ (q : NamedResult.Query) (r : NamedResult.Result q), ∃ started c d raw citation evidence a b registered
        path e u v order reference deadline t root,
      gateway.results started q c = .ok (some r) d ∧
      paths[(run.scope.1, run.scope.2, toString run.attempt.invocation,
        build.selection.name, build.selection.output)]? = some path ∧
      loadAck path u = .ok (some e) v ∧ ReadAck path e u v ∧
      e.issued.request.selection = ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
        toString run.attempt.invocation, build.selection.name, build.selection.output⟩ ∧
      e.issued.request.receiver = cap.receiver ∧
      handle e.winner = r.handle ∧ r.handle.key = row.2 ∧ r.handle.dispatch.assignment = q.assignment ∧
      NamedDelivery.SQLite.Registration.read sqlite db cfg.ledger lineage.identity scope cfg.resourceLimits
        run.scope.1 run.scope.2 run.triggerId run.attempt.invocation
        build.selection.name build.selection.output a = .ok (citation, evidence, registered) b ∧
      (registered == raw) = true ∧
      bindEntry {
        selection := ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
          toString run.attempt.invocation, build.selection.name, build.selection.output⟩
        attempt := run.attempt.number, citation, evidence, winner := r.handle, receiver := cap.receiver
        workerPath := some r.evidence.outputPath, registration := some raw } e = some (order, reference) ∧
      order.checkReport e.first = .ok reference ∧
      NamedDelivery.Publication.observe order reference (indexedCall client deadline) v = .ok (.observed root) t ∧
      root.path = r.evidence.outputPath ∧ build.outputPath = some root.path ∧
      pub = ⟨cap.receiver, true, none⟩ := by
  obtain ⟨q, r, started, c, d, raw, citation, evidence, a, b, registered, _, _, _, root,
    result, key, assignment, _, _, output, checkpoint, same, cited, _, _, _, answered,
    rootPath, publication, _⟩ := seen.confirmed
  rw [installed] at answered
  obtain ⟨path, e, u, v, order, reference, deadline, selected, read, locked, bound, live⟩ :=
    indexed_read answered
  obtain ⟨_, occurrence, receiver, _, _, winner, _, _, _, _, _, _, first⟩ := bindEntry_iff.mp bound
  exact ⟨q, r, started, c, d, raw, citation, evidence, a, b, registered,
    path, e, u, v, order, reference, deadline, _, root, result, selected, read, locked,
    occurrence.symm, receiver.symm, winner.symm, key, assignment, checkpoint, same, bound,
    first, live, rootPath, output, publication⟩

/-- A misrouted file cannot witness this row when all successful
loads at the selected path belong to other occurrences. -/
public theorem no_crossed_publication {path : System.FilePath}
    (installed : cap.reader = indexedReader paths cap.deadlineMs client)
    (routed : paths[(run.scope.1, run.scope.2, toString run.attempt.invocation,
      build.selection.name, build.selection.output)]? = some path)
    (crossed : ∀ e u v, loadAck path u = .ok (some e) v →
      e.issued.request.selection ≠ ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
        toString run.attempt.invocation, build.selection.name, build.selection.output⟩) :
    ¬ Witness gateway (bind cap sqlite db cfg lineage scope) run grant row build pub := by
  intro seen
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, selected, read, _, same, _⟩ :=
    seen.indexed installed
  cases Option.some.inj (routed.symm.trans selected)
  exact crossed _ _ _ read same

end History

section Enrollment

open Hydra.Evaluator
open EvaluationEnrollment ScheduledRead NativeAttribution DurableService
open Hydra.Web.Http.ReadRecovery
open Hydra.Web.Http.Observation (registration_iff)
open Hydra.Protocol.JobsetRegistryRead (observe)

local notation "Rows" => Array (SelectedIntent × Key)
local notation "Reports" => DurableReceipt → String → UInt64 → Nat → IO Rows

variable {s t : World} {cfg : NamedQueue.Config} {registry : Port} {raw : Raw}
  {store : ReservedStore} {reports : Reports} {run : DurableReceipt}
  {grant : NamedQueue.EvaluationGrant} {selected : Rows}

/-- A successful enrollment lookup cannot silently substitute a later
invocation, even if its producer binding and request are identical. -/
public theorem registered_enrollment {roster : Array GrantOffer} {u : World}
    (hit : registry.lookup (scopeBytes run.scope) run.triggerId.toUTF8 s = .ok (some raw) u)
    (read : NamedQueue.registeredOffers registry cfg run s = .ok roster t) :
    raw.attempt = run.attempt ∧ NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster ∧ t = u := by
  apply Triple.of_ok read
  unfold NamedQueue.registeredOffers Hydra.Web.Jobsets.DurableReceipt.verifyRegistration
  set_option experimental.vcgen true in vcgen <;>
    simp_all [scopeBytes, encode, NamedQueue.decodeOffers, NamedQueue.parse, Bind.bind, Except.bind]

/-- The original roster, its ordered grant scan and the report read that
immediately followed it. No choice of a latest run is involved. -/
public def Assigned (cfg : NamedQueue.Config) (store : ReservedStore) (reports : Reports)
    (run : DurableReceipt) (raw : Raw) (grant : NamedQueue.EvaluationGrant)
    (selected : Rows) (s t : World) : Prop :=
  ∃ roster answers u, NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster ∧
    Scan store (attemptKey run) roster.toList s answers u ∧
    selectGrant answers = .ok (some (grant.authority, grant.operation, grant.assignment)) ∧
    reports run grant.authority grant.operation grant.assignment u = .ok selected t

private theorem assigned {u : World}
    (hit : registry.lookup (scopeBytes run.scope) run.triggerId.toUTF8 s = .ok (some raw) u)
    (ok : NamedQueue.readAssignment registry cfg store reports run s = .ok (some (grant, selected)) t) :
    Assigned cfg store reports run raw grant selected u t := by
  unfold NamedQueue.readAssignment at ok
  obtain ⟨_ | ⟨authority, operation, assignment⟩, v, winner, rest⟩ := EIO.bind_ok ok
  · cases (EIO.pure_ok rest).1
  obtain ⟨_, _, rows, done⟩ := EIO.bind_ok rest
  obtain ⟨hEq, rfl⟩ := EIO.pure_ok done; cases hEq
  have first := winner; unfold NamedQueue.winner at first
  obtain ⟨roster, _, enrolled, _⟩ := EIO.bind_ok first
  obtain ⟨_, decode, rfl⟩ := registered_enrollment hit enrolled
  obtain ⟨answers, scan, picked⟩ := (winner_iff enrolled).mp winner
  exact ⟨roster, answers, v, decode, scan, picked, rows⟩

/-- Pair an accepted trigger with the page and assignment recovered from
the later GET. Each read has its own serving view and IO states. Either
view may already contain newer registrations. -/
public theorem protected_assignment {front : Hydra.Jobset.Service} {initial replacement : DurableService}
    {wake} {old current : Port} {p n token : String} {force replayed : Bool} {id : Nat}
    {issued : Issued} {before : Log} {pageView lookupView : View} {page : Array DurableReceipt}
    {a b u v w : World} {gateway : NamedQueue.Gateway}
    (start : @Hydra.Jobset.Service.trigger front = initial.trigger wake)
    (uses : initial.Uses old)
    (triggered : Hydra.Web.Http.dispatch front (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s)
    (pages : Serves issued before (scopeBytes (p, n)) pageView)
    (opened : replacement.Uses current)
    (served : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (observe pageView (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (read : replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok page b)
    (first : page[0]? = some run)
    (lookups : Serves issued before (scopeBytes (p, n)) lookupView)
    (lookup : registry.lookup (scopeBytes (p, n)) token.toUTF8 u =
      .ok (observe lookupView (.lookup (scopeBytes (p, n)) token.toUTF8)) v)
    (installed : gateway.evaluation = NamedQueue.readAssignment registry cfg store reports)
    (chosen : gateway.evaluation run u = .ok (some (grant, selected)) w) :
    ∃ raw x, initial.Recorded old (p, n) token force replayed raw s x ∧
      run.scope = (p, n) ∧ run.triggerId = token ∧ run.force = force ∧
      Decodes (p, n) token raw run ∧ (wake run x).state = t ∧
      raw.attempt.invocation.toNat = id ∧ page = #[run] ∧
      registry.lookup (scopeBytes (p, n)) token.toUTF8 u = .ok (some raw) v ∧
      Assigned cfg store reports run raw grant selected v w := by
  obtain ⟨valid, submit⟩ := registration_iff.mp triggered
  rw [start] at submit
  obtain ⟨receipt, x, accepted, number, woke⟩ := (registered_iff valid).mp submit
  obtain ⟨raw, saved, decoded⟩ := register_recorded uses accepted
  have protectedRow := covered _ _ saved
  have hit := protected_page pages protectedRow
  rw [← decoded.attempt, number] at hit
  rw [hit] at served
  cases read.symm.trans (NativeAttribution.singleton opened decoded served)
  simp only [Array.getElem?_singleton] at first
  cases first
  obtain ⟨scope, key, force⟩ := receipt.property
  rw [Hydra.Web.Http.ReadRecovery.lookup_saved lookups protectedRow] at lookup
  rw [installed] at chosen
  refine ⟨raw, x, saved, scope, key, force, decoded, woke, by rw [← decoded.attempt, number], rfl, lookup,
    assigned ?_ chosen⟩
  · rwa [scope, key]

open RemoteEvaluationWork

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String

private theorem reflected {key : Key} {op : UInt64} {request : GrantRecovery.Request UInt64 String}
    {n : Nat} {cut : Ledger}
    (faithful : Faithful store key (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut))
    (hit : store.lookupGrantReceipt key op request s = .ok (some (.recorded (.granted n))) t) :
    cut.records (key, op) = some ⟨request, .granted n⟩ := by
  obtain ⟨ledger, steps, observed⟩ := faithful _ _ _ _ _ hit
  exact EvaluationEnrollment.recorded
    (GrantRecovery.State.lookupGrantReceipt_survives_steps steps key op request observed)

private theorem step {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ v, x = .ok v ∧ f v = .ok y := by
  cases x with
  | error => cases h
  | ok v => exact ⟨v, rfl, h⟩

private theorem source {α β : Type} {xs : Array α} {ys : Array β} {v : β}
    {f : α → Except String β} (ok : xs.mapM f = .ok ys) (mem : v ∈ ys.toList) :
    ∃ x, f x = .ok v := by
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp] at ok
  obtain ⟨values, done, ret⟩ := step ok
  cases ret
  rw [List.toList_toArray] at mem
  clear ok
  generalize xs.toList = l at done
  induction l generalizing values with
  | nil => cases done; cases mem
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    obtain ⟨y, first, rest⟩ := step done
    obtain ⟨_, tail, ret⟩ := step rest
    cases ret
    exact (List.mem_cons.mp mem).elim (fun h => ⟨x, h ▸ first⟩) (ih _ · tail)

private theorem label {request : GrantRecovery.Request UInt64 String}
    {roster : Array GrantOffer} {work : Descriptor}
    (decode : NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster)
    (offered : (grant.authority, grant.operation, request) ∈ roster.toList)
    (valid : NamedCapacity.interpret request.descriptor = .ok work) :
    work.authority = grant.authority ∧ request.expected = none := by
  unfold NamedQueue.decodeOffers at decode; obtain ⟨_, _, h⟩ := step decode
  unfold NamedQueue.offers at h; obtain ⟨_, _, h⟩ := step h
  split at h <;> try cases h
  obtain ⟨_, _, h⟩ := step h; obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, h⟩ := source h offered
  obtain ⟨_, _, h⟩ := step h; obtain ⟨_, _, h⟩ := step h; obtain ⟨_, _, h⟩ := step h
  unfold grantOffer at h; obtain ⟨w, parsed, h⟩ := step h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨same, _, rfl⟩ := h; cases valid.symm.trans parsed; exact ⟨same, rfl⟩

private theorem Assigned.recorded {cut : Ledger}
    (chosen : Assigned cfg store reports run raw grant selected s t)
    (historical : Faithful store (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut)) :
    ∃ roster request, NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster ∧
      (grant.authority, grant.operation, request) ∈ roster.toList ∧
      cut.records (attemptKey run, grant.operation) = some ⟨request, .granted grant.assignment⟩ := by
  obtain ⟨roster, answers, _, decode, scan, picked, _⟩ := chosen
  obtain ⟨_, _, split, _, _⟩ := (selectGrant_some ..).mp picked
  have member : (grant.authority, grant.operation, some (.recorded (.granted grant.assignment))) ∈ answers :=
    by rw [split]; simp
  obtain ⟨candidate, offered, _, _, hit⟩ := ScheduledRead.Scan.positive scan member
  exact ⟨roster, candidate, decode, offered, reflected historical hit⟩

/-- Compare separate observations of the same grant operation. Neither the
charged request nor the assignment is assumed equal. The two positive
lookups must be faithful to states that extend to one common grant cut.
The final specialization requires the selected charge to decode the
registered inputs. The result can be admission, replay or Start failure. -/
public theorem Assigned.begin {e : Type} {id : JournalAuthority.Id}
    {route : Protected e id} {writer : ResourceReservation.Store}
    {request : GrantRecovery.Request UInt64 String} {cut : Ledger}
    {a b : World} {result : Except e Profiles.Admission}
    (chosen : Assigned cfg store reports run raw grant selected s t)
    (historical : Faithful store (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut))
    (original : Faithful writer.authority (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut))
    (began : NamedCapacity.begin writer (.bound route)
      ⟨attemptKey run, grant.operation, request⟩ a = .ok (result.mapError Error.start) b) :
    ∃ roster work answer,
      NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster ∧
      (grant.authority, grant.operation, request) ∈ roster.toList ∧
      cut.records (attemptKey run, grant.operation) = some ⟨request, .granted grant.assignment⟩ ∧
      NamedCapacity.interpret request.descriptor = .ok work ∧
      NamedCapacity.Sent writer route ⟨attemptKey run, grant.operation, request⟩ work grant.assignment answer a b ∧
      answer.map JournalAuthority.Receipt.value = result ∧
      grant.authority = id.val ∧ request.expected = none ∧
      ∀ token, run.binding.producer.operation = some token →
        Compatible run.attempt run.binding.producer.profile run.binding.producer.journalSource token
          (grant.authority, grant.operation, request) →
        work.source = run.binding.producer.reportSource ∧
        ∃ u, route.start ⟨run.attempt, run.binding.producer.profile⟩
          run.binding.producer.journalSource token u = .ok answer b := by
  obtain ⟨roster, recReq, decode, offered, stored⟩ := chosen.recorded historical
  cases decoded : NamedCapacity.interpret request.descriptor with
  | error msg =>
    unfold NamedCapacity.begin RemoteEvaluationWork.beginUsing at began
    rw [ExceptT.run_bind] at began
    obtain ⟨_, _, hchk, rest⟩ := EIO.bind_ok began
    unfold RemoteEvaluationWork.checkedUsing at hchk
    simp only [decoded, ExceptT.run_bind] at hchk
    obtain ⟨_, _, hdesc, hrest⟩ := EIO.bind_ok hchk
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok hdesc; obtain ⟨rfl, rfl⟩ := EIO.pure_ok hrest
    obtain ⟨hfin, _⟩ := EIO.pure_ok rest; cases result <;> cases hfin
  | ok work =>
    obtain ⟨n, answer, sent, response⟩ := NamedCapacity.begin_sent (call := ⟨attemptKey run,
      grant.operation, request⟩) decoded began
    have ⟨authority, _, _, u, checked, _, invoked⟩ := sent
    have eq := Option.some.inj (stored.symm.trans (reflected original checked))
    injection eq with hreq hreceipt; injection hreceipt with hn; subst hn
    rw [hreq] at offered stored
    obtain ⟨name, predecessor⟩ := label decode offered decoded
    refine ⟨roster, work, answer, decode, offered, stored, rfl, sent, response,
      name.symm.trans authority, predecessor, ?_⟩
    rintro token operation ⟨_, _, built, made, matched⟩
    cases decoded.symm.trans matched
    obtain ⟨attempt, _, profile, bytes, op, sourceEq, _⟩ := created made
    rw [attempt, profile, bytes, op] at invoked
    exact ⟨by rw [ProducerBinding.reportSource, operation]; exact sourceEq, u, invoked⟩

open NamedEvaluationConsumer

/-- A sealed protected inspection itself supplies an assignment. The lookup
must return the original registration, even if another run is now latest. -/
public theorem sealed_assignment {routes : Array RemoteEvaluator} {budget : Nat}
    {session : DurableEvaluator.Session ByteArray} {marker : Journal.Terminal EvaluationOutcome}
    {u : World}
    (eligible : run.binding.producer.authority = none ∨ JournalAuthority.valid grant.authority)
    (hit : registry.lookup (scopeBytes run.scope) run.triggerId.toUTF8 s = .ok (some raw) u)
    (ok : RemoteEvaluator.inspect routes (NamedQueue.readAssignment registry cfg store reports) run budget s =
      .ok (some (grant, selected, .ok (session, .ok (.sealed marker)))) t) :
    ∃ w, Assigned cfg store reports run raw grant selected u w ∧
      session.receipt = run ∧ session.source = run.binding.producer.reportSource ∧
      Served session routes grant.authority run marker w t budget := by
  have inspected := ok; unfold RemoteEvaluator.inspect NamedQueue.readAssignment at inspected
  obtain ⟨_, _, choice, _⟩ := EIO.bind_ok inspected
  obtain ⟨_, _, picked, _⟩ := EIO.bind_ok choice
  unfold NamedQueue.winner at picked; obtain ⟨roster, _, enrolled, _⟩ := EIO.bind_ok picked
  obtain ⟨_, decode, rfl⟩ := registered_enrollment hit enrolled
  obtain ⟨answers, v, w, scan, winner, rows, rest⟩ := ScheduledRead.protected_sealed eligible enrolled ok
  exact ⟨w, ⟨roster, answers, v, decode, scan, winner, rows⟩, rest⟩

/-- Match a held row to the gateway by key and numeric grant operation.
The grant histories must extend to a common cut. Equality of the request,
assignment and protected journal follows from that comparison. The queue
opportunity includes open settlement and a fresh dispatch check. -/
public theorem Assigned.issued {e : Type} {id : JournalAuthority.Id} {x : Target e id}
    {exe table} {writer : ResourceReservation.Store} {history receipts dispatch cut : Ledger}
    {a : World} {scope : Scope} {trigger : String} {token : ByteArray}
    (decoded : Decodes scope trigger raw run)
    (chosen : Assigned cfg store reports run raw grant selected s t)
    (operation : run.binding.producer.operation = some token)
    (compatible : ∀ roster, NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster →
      ∀ row ∈ roster.toList, Compatible run.attempt run.binding.producer.profile
        run.binding.producer.journalSource token row)
    (historical : Faithful store (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut))
    (later : Relation.ReflTransGen GrantRecovery.State.Step history cut)
    (record : history.records (x.grant.call.key, x.grant.call.operation) =
      some ⟨x.grant.call.request, .granted x.grant.assignment⟩)
    (key : x.grant.call.key = attemptKey run)
    (op : x.grant.call.operation = grant.operation)
    (ready : x.Opportunity exe writer table history receipts dispatch a) :
    x.Issued exe writer table a ∧
    cut.records (attemptKey run, grant.operation) =
      some ⟨x.grant.call.request, .granted grant.assignment⟩ ∧
    x.grant.assignment = grant.assignment ∧ grant.authority = id.val ∧
    x.work.attempt = raw.attempt ∧ x.work.operation = token ∧
    x.work.source = run.binding.producer.reportSource ∧
    ∃ u v answer, x.remote.start ⟨raw.attempt, run.binding.producer.profile⟩
      run.binding.producer.journalSource token u = .ok answer v ∧
      task exe writer table x.grant a = finish (answer.map JournalAuthority.Receipt.value) v := by
  have issued := ready.issued record
  have held := GrantRecovery.State.records_survive_steps later record
  rw [key, op] at held
  obtain ⟨roster, _, decode, offered, stored⟩ := chosen.recorded historical
  have eq := (Option.some.inj (stored.symm.trans held))
  injection eq with same assigned; injection assigned with number; rw [same] at offered
  obtain ⟨_, _, work, made, interpreted⟩ := compatible roster decode _ offered
  have h : work = x.work := Except.ok.inj (interpreted.symm.trans x.decoded); subst work
  obtain ⟨attempt, authority, profile, bytes, original, source, _⟩ := created made
  have routed := attempt.trans decoded.attempt
  refine ⟨issued, by rw [← same]; exact stored, number.symm, authority.symm.trans x.authority,
    routed, original, by rw [ProducerBinding.reportSource, operation]; exact source, ?_⟩
  obtain ⟨_, _, _, v, answer, _, _, ⟨_, _, _, u, _, _, start⟩, _, _, _, done⟩ := issued
  rw [routed, profile, bytes, original] at start; exact ⟨u, v, answer, start, done⟩

open Hydra.Protocol.JobsetRegistration

local notation "Command" => Hydra.Protocol.JobsetRegistration.Service.Command
  (ByteArray × ByteArray) ByteArray ByteArray
local notation "Response" => JobsetRunRegistry.Registration ByteArray ByteArray
local notation "Event" => Hydra.ConcurrentGrants.Invocation Command Response

/-- Recover a scheduled registration whose first caller need not have
observed any receipt. The protected command position supplies acceptance,
never the error itself. Later rows at other addresses cannot supply the
recovered invocation, even to a separately opened enrollment reader. -/
public theorem protected_unanswered {replacement : DurableService}
    {scope : Scope} {trigger : String} {force : Bool} {candidate : ByteArray}
    {a : JobsetRunRegistry.Allocation} {prior view : List Command}
    {before after : Hydra.AuthorityPromotion.State Command} {epoch : Nat}
    (valid : ¬ trigger.trimAscii.isEmpty = true)
    (accepted : (AllocationHistory.register a (AllocationHistory.recover a prior)
      (⟨⟨(scopeBytes scope, trigger.toUTF8), forceBytes force⟩, candidate⟩ : Command)).1 = .accepted raw)
    (protectedCalls : prior ++ [⟨⟨(scopeBytes scope, trigger.toUTF8), forceBytes force⟩, candidate⟩]
      <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch view)
    (opened : replacement.Uses registry)
    (lookup : registry.lookup (scopeBytes scope) trigger.toUTF8 s =
      .ok ((AllocationHistory.recover a view).history (scopeBytes scope, trigger.toUTF8)) t)
    (decoded : Decodes scope trigger raw run) :
    replacement.register scope trigger force s = .ok (.accepted run true) t ∧
      run.attempt = raw.attempt ∧ raw.binding = candidate ∧
      ∀ address row, address ≠ (scopeBytes scope, trigger.toUTF8) →
        (AllocationHistory.recover a view).history address = some row →
        row.attempt.invocation ≠ run.attempt.invocation ∧
        ∀ (reader : Port) (cfg : NamedQueue.Config) (x y z : World) (roster : Array GrantOffer),
          reader.lookup (scopeBytes run.scope) run.triggerId.toUTF8 x = .ok (some row) y →
          NamedQueue.registeredOffers reader cfg run x ≠ .ok roster z := by
  have agrees := AllocationHistory.after_register (a := a)
    (protectedCalls.trans (Hydra.AuthorityPromotion.State.served_prefix_of_steps steps served))
  rw [accepted] at agrees; obtain ⟨saved, request, binding⟩ := agrees; rw [saved] at lookup
  refine ⟨register_retained valid (retained_of_lookup opened lookup (congrArg ByteArray.data request) decoded),
    decoded.attempt, binding, fun address row changed later => ?_⟩
  have different : row.attempt.invocation ≠ run.attempt.invocation := by
    intro eq; obtain ⟨_, _, pin⟩ := a.exists_reserve; rw [decoded.attempt] at eq
    exact changed (AllocationHistory.same_invocation pin pin (fun _ => .inl (List.prefix_refl _))
      later saved eq).2.1
  exact ⟨different, fun reader cfg x y z roster hit read =>
    different (congrArg Journal.Attempt.invocation (registered_enrollment hit read).1)⟩

/-- Compare a successful first registration with the actual Ensure occurrence
after its empty lookup. A racing caller may already see a replay. Retaining
that order across promotion suffices to replay the full receipt directly
on the replacement, even if it has a different resolver. -/
public theorem protected_first {initial replacement : DurableService} {old : Port}
    {scope : Scope} {trigger : String} {force replayed : Bool}
    {a : JobsetRunRegistry.Allocation} {calls : List Event} {log view : List Command}
    {before after : Hydra.AuthorityPromotion.State Command} {epoch : Nat} {x y z : World}
    (valid : ¬ trigger.trimAscii.isEmpty = true)
    (uses : initial.Uses old)
    (miss : old.lookup (scopeBytes scope) trigger.toUTF8 s = .ok none z)
    (first : initial.register scope trigger force s = .ok (.accepted run replayed) t)
    (compared : ∀ candidate u reply, initial.Candidate scope candidate z u →
      old.ensure (scopeBytes scope) trigger.toUTF8 (forceBytes force) candidate u = .ok reply t →
      ∃ i ∈ calls, i.call = ⟨⟨(scopeBytes scope, trigger.toUTF8), forceBytes force⟩, candidate⟩ ∧
        ∃ n, i.reply = some (n, reply))
    (explained : Hydra.InvocationHistory.Explains (AllocationHistory.register a)
      (AllocationHistory.empty a) calls log)
    (protectedCalls : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch view)
    (opened : replacement.Uses registry)
    (lookup : registry.lookup (scopeBytes scope) trigger.toUTF8 x =
      .ok ((AllocationHistory.recover a view).history (scopeBytes scope, trigger.toUTF8)) y) :
    ∃ raw, Decodes scope trigger raw run ∧ run.scope = scope ∧ run.triggerId = trigger ∧
      (AllocationHistory.recover a log).history (scopeBytes scope, trigger.toUTF8) = some raw ∧
      (∃ i ∈ calls, i.call = ⟨⟨(scopeBytes scope, trigger.toUTF8), raw.request⟩, raw.binding⟩) ∧
      registry.lookup (scopeBytes scope) trigger.toUTF8 x = .ok (some raw) y ∧
      replacement.register scope trigger force x = .ok (.accepted run true) y := by
  obtain ⟨raw, ⟨request, recorded⟩, decoded⟩ := register_recorded uses first
  rcases recorded with ⟨hit, _⟩ | ⟨_, _, candidate, missing, built, ensured, _⟩
  · cases miss.symm.trans hit
  cases miss.symm.trans missing
  obtain ⟨i, mem, call, _, reply⟩ := compared _ _ _ built ensured
  have stored := (AllocationHistory.returned_run (run := raw) explained mem reply
    (by cases replayed <;> simp)).1
  rw [call] at stored
  have retained := (AllocationHistory.protected_retry stored protectedCalls steps served candidate).1
  rw [retained] at lookup
  have address : run.scope = scope ∧ run.triggerId = trigger := by
    apply Triple.of_ok (decoded.2 y); unfold receipt
    set_option experimental.vcgen true in vcgen <;> (subst_vars; rfl)
  refine ⟨raw, decoded, address.1, address.2, stored, AllocationHistory.originating_call explained stored,
    lookup, register_retained valid (by cases opened; exact ⟨raw, y, lookup, request, decoded.2 y⟩)⟩

/-- One sealed inspection fixes the request and selected journal for every
typed Begin on this attempt and grant operation that compares to the same
ledger history. Different callers may supply different routes and see
different replies. A Start error does not imply an unused attempt. -/
public theorem sealed_starts {routes : Array RemoteEvaluator} {budget : Nat}
    {session : DurableEvaluator.Session ByteArray} {marker : Journal.Terminal EvaluationOutcome}
    {scope : Scope} {trigger : String} {token : ByteArray} {cut : Ledger} {u : World}
    (decoded : Decodes scope trigger raw run)
    (operation : run.binding.producer.operation = some token)
    (compatible : ∀ roster, NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster →
      ∀ row ∈ roster.toList, Compatible run.attempt run.binding.producer.profile
        run.binding.producer.journalSource token row)
    (eligible : run.binding.producer.authority = none ∨ JournalAuthority.valid grant.authority)
    (hit : registry.lookup (scopeBytes run.scope) run.triggerId.toUTF8 s = .ok (some raw) u)
    (ok : RemoteEvaluator.inspect routes (NamedQueue.readAssignment registry cfg store reports) run budget s =
      .ok (some (grant, selected, .ok (session, .ok (.sealed marker)))) t)
    (historical : Faithful store (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut)) :
    ∃ w request, Served session routes grant.authority run marker w t budget ∧
      session.receipt = run ∧ session.source = run.binding.producer.reportSource ∧
      cut.records (attemptKey run, grant.operation) = some ⟨request, .granted grant.assignment⟩ ∧
      ∀ {e : Type} {id : JournalAuthority.Id} (route : Protected e id)
        (writer : ResourceReservation.Store) proposed (a b : World) (result : Except e Profiles.Admission),
        Faithful writer.authority (attemptKey run)
          (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut) →
        NamedCapacity.begin writer (.bound route) ⟨attemptKey run, grant.operation, proposed⟩ a =
          .ok (result.mapError Error.start) b →
        proposed = request ∧ grant.authority = id.val ∧
        ∃ v answer, route.start ⟨raw.attempt, run.binding.producer.profile⟩
          run.binding.producer.journalSource token v = .ok answer b ∧
          answer.map JournalAuthority.Receipt.value = result := by
  obtain ⟨w, chosen, receipt, source, served⟩ := sealed_assignment eligible hit ok
  obtain ⟨roster, request, decode, offered, stored⟩ := chosen.recorded historical
  refine ⟨w, request, served, receipt, source, stored, fun {e id} route writer proposed a b result faithful began => ?_⟩
  obtain ⟨_, _, answer, _, _, bwStored, _, _, response, authority, _, start⟩ :=
    chosen.begin historical faithful began
  have eq := Option.some.inj (bwStored.symm.trans stored); injection eq with same; rw [← same] at offered
  obtain ⟨_, v, sent⟩ := start token operation (compatible roster decode _ offered)
  rw [decoded.attempt] at sent; exact ⟨same, authority, v, answer, sent, response⟩

end Enrollment

section Receiving

open Hydra.Store
open NamedDelivery NamedDelivery.Publication
open Hydra.Protocol.NamedDelivery
open NamedReceipt hiding observe
open PublicationRefinement.Joint (VerifiedRead Interprets)

/-- Connection parameters independent of the remaining time budget. -/
public structure Route where
  /-- Host of the configured receiving endpoint. -/
  host : String
  /-- Port of the receiving service. -/
  port : UInt16
  /-- Maximum encoded payload size in bytes. -/
  limit : Nat

/-- Unary client installed on the scheduled reader. -/
public def Route.call (route : Route) (remaining : Nat) : Call :=
  Grpc.client ⟨route.host, route.port, remaining⟩ route.limit

/-- Pair the local exchange with a handler at the provisioned receiver.
No confirmation or successful capture is assumed. -/
public def Route.Paired (route : Route) (registry : Retention.Registry)
    (order : Order) (reference : String) : Prop :=
  ∀ remaining nonce bytes,
    let q : Request := ⟨order, nonce, .observe reference⟩
    Grpc.Received ⟨route.host, route.port, remaining⟩ route.limit q bytes →
    ∃ transfer peer a b x y, Receiver.openCallWith order registry transfer a = .ok peer b ∧
      Grpc.handle route.limit peer (Grpc.encodeRequest q) x = .ok (bytes, .ok) y

/-- An active observation with exact metadata and its receiving query. -/
public def Capture (registry : Retention.Registry) (order : Order)
    (reference : String) (root : PublicationEvidence.Artifact) : Prop :=
  ∃ claim, order.check = .ok claim ∧ claim.root = root ∧ registry.destination = claim.destination ∧
    registry.directory.toString = order.directory ∧
    ∃ (result : Confirmed claim) (s t y : World),
      NamedReceipt.observe claim registry reference s = .ok result t ∧
      result.retained.observation.roots = #[root] ∧
      (∀ path : String, claim.table[path]? = result.retained.observation.table[path]?) ∧
      VerifiedRead registry (Handoff.answer result).tag result.retained y

variable {order : Order} {reference : String} {registry : Retention.Registry}
    {route : Route} {s t : World} {report : Lean.Json} {root : PublicationEvidence.Artifact}

private theorem Route.Paired.capture {remaining : Nat} {nonce : String} {echo : Request}
    (paired : route.Paired registry order reference)
    (returned : route.call remaining ⟨order, nonce, .observe reference⟩ s =
      .ok ⟨echo, .confirmed report⟩ t) :
    ∃ claim, order.check = .ok claim ∧ Capture registry order reference claim.root := by
  obtain ⟨same, received, accepted⟩ := Grpc.client_received returned
  change echo = _ at same
  subst echo
  obtain ⟨_, decoded, _, _, _, action⟩ := Grpc.client_decoded returned
  obtain ⟨_, peer, _, _, _, _, opened, ok⟩ := paired remaining nonce _ received
  obtain ⟨_, _, _, _, _, claim, _, _, _, checked, destination, directory, result,
    x, y, z, live, _, roots, rows, trace⟩ := Grpc.handle_observe opened decoded action ok accepted
  exact ⟨claim, checked, claim, checked, rfl, destination, directory, result,
    x, y, z, live, roots, rows, trace⟩

private theorem indexed {deadline : Nat} {request : Request} {reply : Reply}
    (read : indexedCall route.call deadline request s = .ok reply t) :
    ∃ remaining u, 0 < remaining ∧ route.call remaining request u = .ok reply t := by
  apply Triple.of_ok read; unfold indexedCall; set_option experimental.vcgen true in vcgen
  subst_vars; exact ⟨_, _, Nat.sub_pos_of_lt (by assumption), by assumption⟩

/-- The live indexed call reached the paired receiver for this exact root. -/
public theorem Route.Paired.observed {deadline : Nat} (paired : route.Paired registry order reference)
    (run : NamedDelivery.Publication.observe order reference (indexedCall route.call deadline) s =
      .ok (.observed root) t) : Capture registry order reference root := by
  apply Triple.of_ok run; unfold NamedDelivery.Publication.observe
  set_option experimental.vcgen true in vcgen
  · rename_i eq _; cases eq
  · rename_i sent ack hresp eq _
    cases eq; cases hresp
    have prep : prepare order (some reference) = .ok session := by assumption
    obtain ⟨same, expected, checked, _⟩ := confirmed prep ack
    obtain ⟨action, nonce, ⟨echo, outcome⟩, _, routed, request, reply, _⟩ :=
      send_origin (session := session) (call := indexedCall route.call deadline) (p := .observe) (exchange_iff.mpr sent)
    rw [expected] at routed; change action = .observe reference at routed
    change outcome = .confirmed ack.json at reply; subst action outcome; rw [same] at request
    obtain ⟨_, _, _, returned⟩ := indexed (exchange_iff.mp request)
    obtain ⟨_, valid, captured⟩ := paired.capture returned
    rw [checked] at valid; cases valid; exact captured

private theorem Route.Paired.retry {budget : Nat} {publish : Publish}
    (paired : route.Paired registry order reference)
    (done : deliver order (some reference) (route.call budget) publish s = .ok report t) :
    ∃ claim, order.check = .ok claim ∧ Capture registry order reference claim.root := by
  obtain ⟨session, ack, _, _, same, expected, exchange⟩ := Hydra.Protocol.NamedDelivery.delivered done
  rw [expected] at exchange; simp only [Conversation, Option.isSome_some, ↓reduceIte] at exchange
  obtain ⟨action, nonce, ⟨echo, outcome⟩, _, routed, request, reply, _⟩ :=
    send_origin (session := session) (call := route.call budget) (p := .observe) exchange
  rw [expected] at routed; change action = .observe reference at routed
  change outcome = .confirmed ack.json at reply; subst action outcome; rw [same] at request
  exact paired.capture (exchange_iff.mp request)

open Hydra.Availability PublicationEvidence JobPublication Hydra.Protocol.JointObservation

/-- An observation-only restart under the same protected first confirmation
and a public read each verified the same decoded handle. Their interpreted
closures coincide even when tags differ. -/
public theorem Capture.restart {budget : Nat} {publish : Publish}
    {state : System.FilePath} {direct : Option Command.DirectRoute} {initial : Lean.Json}
    (captured : Capture registry order reference root)
    (paired : route.Paired registry order reference)
    (first : order.checkReport initial = .ok reference)
    (stable : ∀ prior a b, Issue.ReadConfirmation order direct state prior a b → prior = initial)
    (run : Command.run order state true (route.call budget) publish direct s = .ok report t) :
    ∃ a b, Issue.ReadConfirmation order direct state initial a b ∧
    ∃ claim, order.check = .ok claim ∧ claim.root = root ∧
    ∃ (retry publicRead : Confirmed claim), ∃ u v x y earlier later i j,
      NamedReceipt.observe claim registry reference u = .ok retry v ∧
      NamedReceipt.observe claim registry reference x = .ok publicRead y ∧
      retry.retained.handle = publicRead.retained.handle ∧
      VerifiedRead registry earlier retry.retained i ∧
      VerifiedRead registry later publicRead.retained j ∧
      ∀ (previous view : DestinationObservation Artifact String),
        Interprets registry earlier retry.retained i previous →
        Interprets registry later publicRead.retained j view →
        referenceClosure view.resolved.refersTo {root} =
          referenceClosure previous.resolved.refersTo {root} ∧
        ∀ lost, usable view.resolved.refersTo (view.accepted \ lost) {root} ↔
          Disjoint (referenceClosure previous.resolved.refersTo {root}) lost := by
  obtain ⟨prior, ref, a, b, read, pinned, done⟩ := Issue.restart_pinned run
  obtain rfl := stable prior a b read
  rw [first] at pinned
  cases pinned
  obtain ⟨claim, checked, rfl, _, _, publicRead, x, y, _, live, _⟩ := captured
  obtain ⟨_, _, _, valid, _, _, _, retry, u, v, _, again, _⟩ := paired.retry done
  rw [checked] at valid
  cases valid
  obtain ⟨same, _, _, earlier, later, i, j, left, right, replay⟩ :=
    PublicationRefinement.Joint.named_replay again live
  exact ⟨a, b, read, claim, checked, rfl, retry, publicRead, u, v, x, y, earlier, later,
    i, j, again, live, same, left, right, replay⟩

variable {gateway : NamedQueue.Gateway} {run : DurableReceipt} {grant : NamedQueue.EvaluationGrant}
  {cap : Capability} {sqlite db : System.FilePath} {cfg : NamedQueue.Config}
  {lineage : LedgerLineage} {scope : String} {row : SelectedIntent × Key}
  {build : Hydra.Jobset.Build} {pub : Hydra.Jobset.Publication} {paths : AckPaths}

/-- The indexed path selects the protected issuance. Its winning dispatch
and worker selection follow from the original worker read. Pairing the
timed call supplies a verified receiving capture at the first reference. -/
public theorem Witness.at_capture {path : System.FilePath} {event : Entry}
    (installed : cap.reader = indexedReader paths cap.deadlineMs route.call)
    (routed : paths[(run.scope.1, run.scope.2, toString run.attempt.invocation,
      build.selection.name, build.selection.output)]? = some path)
    (stable : ∀ e u v, ReadAck path e u v → e = event)
    (seen : Witness gateway (bind cap sqlite db cfg lineage scope) run grant row build pub) :
    ∃ (q : NamedDelivery.Publication.Query), ∃ u v order reference root a b registered raw,
      ReadAck path event u v ∧
      q.selection = ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
        toString run.attempt.invocation, build.selection.name, build.selection.output⟩ ∧
      q.attempt = run.attempt.number ∧ q.receiver = cap.receiver ∧
      q.winner.key = row.2 ∧ handle event.winner = q.winner ∧
      NamedDelivery.SQLite.Registration.read sqlite db cfg.ledger lineage.identity scope cfg.resourceLimits
        run.scope.1 run.scope.2 run.triggerId run.attempt.invocation
        build.selection.name build.selection.output a = .ok (q.citation, q.evidence, registered) b ∧
      q.registration = some raw ∧ (registered == raw) = true ∧
      bindEntry q event = some (order, reference) ∧ order.checkReport event.first = .ok reference ∧
      q.workerPath = some root.path ∧
      build.outputPath = some root.path ∧ pub = ⟨cap.receiver, true, none⟩ ∧
      (Subscriber.Issued q event → Subscriber.DispatchRead q root.path) ∧
      ∀ registry, route.Paired registry order reference → Capture registry order reference root := by
  obtain ⟨_, r, _, _, _, raw, citation, evidence, a, b, registered, _, e, u, v, order,
    reference, _, _, root, _, selected, _, locked, _, _, winner, key, _, checkpoint,
    same, bound, first, live, pathEq, output, publication⟩ := seen.indexed installed
  rw [routed] at selected; cases Option.some.inj selected; obtain rfl := stable e u v locked
  let q : NamedDelivery.Publication.Query := {
    selection := ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
      toString run.attempt.invocation, build.selection.name, build.selection.output⟩
    attempt := run.attempt.number, citation, evidence, winner := r.handle, receiver := cap.receiver
    workerPath := some r.evidence.outputPath, registration := some raw }
  exact ⟨q, u, v, order, reference, root, a, b, registered, raw, locked, rfl, rfl, rfl, key, winner,
    checkpoint, rfl, same, bound, first, congrArg some pathEq.symm, output, publication,
    fun issued => issued.dispatch bound (congrArg some pathEq.symm), fun _ paired => paired.observed live⟩

/-- The receiving check verifies the whole table decoded from the issued
worker receipt. Equal output paths alone cannot establish this match. -/
public theorem Capture.issued {q : NamedDelivery.Publication.Query} {event : Entry}
    (bound : bindEntry q event = some (order, reference))
    (captured : Capture registry order reference root) :
    root.path = event.winner.path ∧ (q.citation.path = none ∨ q.citation.path = some root.path) ∧
    ∃ held claim, NamedReceipt.decode event.winner.retained event.issued.request.source = .ok held ∧
      held.root = root ∧ order.check = .ok claim ∧ claim.root = root ∧
      ∃ (result : Confirmed claim), ∃ x y z,
        NamedReceipt.observe claim registry reference x = .ok result y ∧
        (∀ p : String, held.table[p]? = result.retained.observation.table[p]?) ∧
        VerifiedRead registry (Handoff.answer result).tag result.retained z := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, issued, _⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, original, held, _, _, _, _, _,
    _, cited, check, dec, _, _, path_eq, root_eq, rows⟩ := Issue.attributed issued
  obtain ⟨_, valid, rfl, _, _, result, x, y, z, live, _, table, trace⟩ := captured
  rw [check] at valid; cases valid
  exact ⟨path_eq, by rw [path_eq]; exact cited, held, original, dec,
    root_eq, check, rfl, result, x, y, z, live, fun p => (rows p).symm.trans (table p), trace⟩

/-- The indexed observation of one named output certifies its addressed
closure at the receiving query. The worker read must belong to the bound
entry. The admissible interpretations come from the caller, independently
of the dispatch and the successful observation. -/
public theorem Capture.direct_singleton_iff {Fact : Type*}
    {q : NamedDelivery.Publication.Query} {event : Entry}
    (bound : bindEntry q event = some (order, reference))
    (issued : Subscriber.Issued q event) (picked : q.workerPath = some root.path)
    (captured : Capture registry order reference root) :
    Subscriber.DispatchRead q root.path ∧
    event.winner.derivation = q.citation.derivation ∧ event.winner.output = q.selection.output ∧
    order.receiver = q.receiver ∧ registry.directory.toString = event.issued.request.directory ∧
    ∃ held claim, NamedReceipt.decode event.winner.retained event.issued.request.source = .ok held ∧
      held.root = root ∧ order.check = .ok claim ∧ registry.destination = claim.destination ∧
      ∃ (result : Confirmed claim) (x y z : World),
        NamedReceipt.observe claim registry reference x = .ok result y ∧
        (∀ p : String, held.table[p]? = result.retained.observation.table[p]?) ∧
        VerifiedRead registry (Handoff.answer result).tag result.retained z ∧
        ∀ view, Interprets registry (Handoff.answer result).tag result.retained z view →
          ∀ (allowed : Demand Fact (Hydra.Realization.Interpretation String String
              PublicationEvidence.Artifact)) facts,
            (fun _ => root) ∈ JobPublication.directResults allowed (fun _ => none)
              q.citation.derivation [] {q.selection.output} view facts ↔
            ∃ i ∈ allowed facts, i.output q.citation.derivation q.selection.output = some root := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_iss, _⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, routeEq, _, _, original, held, _, _, _, _, drv,
    output, _, check, dec, _, _, _, root_eq, rows⟩ := Issue.attributed h_iss
  obtain ⟨claim, checked, pickedRoot, dest, dir, result, x, y, _, observed, roots, table, _⟩ :=
    captured
  have eq := Except.ok.inj (check.symm.trans checked)
  obtain ⟨_, _, tag, _, _, seen, tagEq⟩ := Handoff.observe_active observed
  obtain ⟨_, _, z, read⟩ := Handoff.active_capture seen
  rw [← tagEq] at read
  refine ⟨issued.dispatch bound picked, drv, output, by rw [routeEq],
    by rw [dir, routeEq], held, claim, dec, (eq ▸ root_eq).trans pickedRoot,
    checked, dest, result, x, y, z, observed,
    fun p => (eq ▸ rows p).symm.trans (table p), PublicationRefinement.Joint.retained_read read, ?_⟩
  intro view meaning allowed facts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verify, last, same⟩ := PublicationEvidence.capture_calls read
  obtain ⟨rows, trusted⟩ := meaning _ _ _ _ verify last
  have usable := result.retained.observation.usable
    (PublicationRefinement.Joint.verified_rows (receiver := view) same rows trusted)
  rw [roots] at usable
  have range : Set.range (fun _ : ↥({q.selection.output} : Set String) => root) =
      {x | x ∈ #[root]} := by ext; simp
  rw [JobPublication.mem_directResults_iff, range, ← AddressedClosure.usable_iff_exists_closed_subset,
    and_iff_left usable]
  simp [Hydra.Realization.Interpretation.resolveChain_nil]

open PublicationEvidence (Artifact)
open JobPublication (DestinationObservation)
open PublicationRefinement.Joint

private theorem through_steps {receipt : PublicationEvidence.Receipt}
    {views : Nat → DestinationObservation Artifact String} {active : Nat → Set Artifact}
    {start last : Nat} (dates : start ≤ last)
    (protectedSteps : ∀ n, start ≤ n → n < last →
      Protected {x | x ∈ receipt.roots} (active n) (views n) (views (n + 1))) :
    ProtectedUntil receipt (views start) (views last) := by
  induction last, dates using Nat.le_induction with
  | base => exact .refl
  | succ n le ih =>
    exact (ih fun j hj lt => protectedSteps j hj (Nat.lt_succ_of_lt lt)).tail
      ⟨active n, protectedSteps n le (Nat.lt_succ_self n)⟩

/-- Each paired observation has its own first confirmation, source handle
and final query. The caller identifies the physical site and dates every
query on an exhaustive history. Protect each root at every subsequent
transition through the common observation. Acceptance is tested there. -/
public theorem Capture.shared_cut_iff {Fact Site : Type*}
    (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (drv receiver history scope : String) (registration : Lean.Json)
    (selection : Issuance.Selection)
    (names : Set String) (answer : names → Artifact)
    (query : names → NamedDelivery.Publication.Query) (event : names → Entry)
    (orders : names → Order) (refs : names → String) (registries : names → Retention.Registry)
    (selected : ∀ i, (query i).selection = {selection with output := i.val} ∧
      (query i).citation.derivation = drv ∧ (query i).receiver = receiver ∧
      (query i).workerPath = some (answer i).path ∧
      (query i).citation.history = history ∧ (query i).citation.scope = scope ∧
      (query i).registration = some registration)
    (issued : ∀ i, Subscriber.Issued (query i) (event i))
    (bound : ∀ i, bindEntry (query i) (event i) = some (orders i, refs i))
    (captured : ∀ i, Capture (registries i) (orders i) (refs i) (answer i)) :
    ∃ (claim : names → Claim) (result : ∀ i, Confirmed (claim i)) (endQuery : names → World),
      (∀ i, Subscriber.DispatchRead (query i) (answer i).path ∧
        (event i).issued.request.selection = {selection with output := i.val} ∧
        (event i).issued.request.history = history ∧ (event i).issued.request.scope = scope ∧
        ((event i).registration? == some registration) = true ∧
        (orders i).checkReport (event i).first = .ok (refs i) ∧
        (event i).winner.derivation = drv ∧ (event i).winner.output = i.val ∧
        (orders i).receiver = receiver ∧
        (registries i).directory.toString = (event i).issued.request.directory ∧
        (registries i).destination = "received:" ++ (event i).issued.request.source ∧
        (orders i).check = .ok (claim i) ∧ (result i).retained.observation.roots = #[answer i] ∧
        (∃ x y, NamedReceipt.observe (claim i) (registries i) (refs i) x = .ok (result i) y) ∧
        VerifiedRead (registries i) (Handoff.answer (result i)).tag (result i).retained (endQuery i)) ∧
      ∀ (site : Site) (locate : names → Retention.Registry → World → Site × Nat)
          (views : Site → Nat → DestinationObservation Artifact String)
          (cut : names → Nat) (last : Nat) (active : Nat → Set Artifact),
        (∀ i, locate i (registries i) (endQuery i) = (site, cut i)) →
        (∀ i, Interprets (registries i) (Handoff.answer (result i)).tag (result i).retained
          (endQuery i) (Function.uncurry views (locate i (registries i) (endQuery i)))) →
        (∀ i, cut i ≤ last) →
        (∀ i n, cut i ≤ n → n < last →
          Protected {answer i} (active n) (views site n) (views site (n + 1))) →
        (answer ∈ JobPublication.directResults allowed (fun _ => none) drv [] names
            (views site last) facts ↔
          (∃ interpretation ∈ allowed facts, ∀ i, interpretation.output drv i.val = some (answer i)) ∧
          (⋃ i, required (result i).retained.observation) ⊆ (views site last).accepted) := by
  let claim i := Classical.choose (captured i)
  have hc i := Classical.choose_spec (captured i)
  let result i := Classical.choose (hc i).2.2.2.2
  have hr i := Classical.choose_spec (hc i).2.2.2.2
  let endQuery i := Classical.choose (Classical.choose_spec (Classical.choose_spec (hr i)))
  have hobs i := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hr i)))
  refine ⟨claim, result, endQuery, fun i => ?_, ?_⟩
  · obtain ⟨job, derivation, receiverEq, picked, hist, scopeLabel, launch⟩ := selected i
    obtain ⟨_, sel, _, hst, scp, _, _, _, _, reg, h_iss, _, fst⟩ := bindEntry_iff.mp (bound i)
    obtain ⟨_, _, _, _, _, _, _, routeEq, _, _, original, _, _, _, _, _, drvEq,
      outEq, _, chk, _, src, _⟩ := Issue.attributed h_iss
    obtain ⟨checked, _, dest, dir, hres⟩ := hc i
    obtain ⟨live, roots, _, verified⟩ := hobs i
    have eq := Except.ok.inj (chk.symm.trans checked)
    exact ⟨(issued i).dispatch (bound i) picked, sel.symm.trans job, hst.symm.trans hist,
      scp.symm.trans scopeLabel, by rwa [launch] at reg, fst, drvEq.trans derivation,
      by rw [outEq, job], by rw [routeEq, receiverEq], by rw [dir, routeEq],
      by rw [dest, Claim.destination, ← eq, src], checked, roots, ⟨_, _, live⟩, verified⟩
  · intro site locate views cut last active colocated observed dates steps
    apply protected_direct_iff allowed facts drv names answer
      (fun i => (result i).retained.observation)
    intro i
    have meaning := observed i
    rw [colocated i] at meaning
    obtain ⟨_, roots, _, verified⟩ := hobs i
    refine ⟨roots, views site (cut i), (present_of_coherent (verified.coherent meaning)).1,
      through_steps (active := active) (dates i) ?_⟩
    intro n before after
    rw [roots]
    simpa using steps i n before after

end Receiving

section Trigger

open Hydra.Jobset Hydra.Web.Http.Observation Hydra.Web.Http.ReadRecovery
open Hydra.Protocol.JobsetRegistryRead (observe)
open DurableService NativeAttribution
open Std.Http (URI)
open Std.Async (ContextAsync EAsync)
open Hydra.Web.Http.Observation (registered_reply)

/-- Pair the ordinary POST continuation from `browser_start` with the
historical response for its returned invocation. A published row fixes
both the assigned enrollment and the receiving observation at that index.
The lookup premise is local to the actual scheduler input state. -/
public theorem trigger_publication {first front : Jobset.Service} {initial : DurableService}
    {wake} {old current registry : Port} {issued : Issued} {before : Log} {pageView : View}
    {p n token epoch segment : String} {body bytes : ByteArray} {id : Nat} {replayed : Bool}
    {post get : Std.CancellationContext} {s g h : World}
    {service : RemoteService} {gateway : NamedQueue.Gateway} {observer : Observer}
    {cfg : NamedQueue.Config} {store : ReservedStore} {reports}
    {req : Std.Http.Request Std.Http.Body.Stream} {path : URI.Path} {query : Option URI.Query}
    (start : @Jobset.Service.trigger first = initial.trigger wake)
    (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s).val.get =
      .ok (Http.Trigger.reply (.registered id replayed)))
    (covered : Protects before initial old p n token false replayed s)
    (pages : Serves issued before (scopeBytes (p, n)) pageView)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 g =
      .ok (observe pageView (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) h)
    (assignment : gateway.evaluation = NamedQueue.readAssignment registry cfg store reports)
    (queue : RemoteService.scheduled service = some gateway)
    (installed : RemoteService.namedPublication service = some observer)
    (ordinary : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service)
      (Hydra.Web.Jobsets.RemoteService.readRun service))
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (ok : ∃ response u, handleRequest front req get g = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes) :
    ∃ (run : Matched (p, n) token false), ∃ raw x detail t u, ∃ shown : Displayed run.val,
      initial.register (p, n) token false s = .ok (.accepted run.val replayed) x ∧
      initial.Recorded old (p, n) token false replayed raw s x ∧
      Decodes (p, n) token raw run.val ∧
      (wake run.val x).state = ((liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s).state ∧
      run.val.attempt.invocation.toNat = id ∧ run.val.binding.producer.historyEpoch = some epoch ∧
      (RemoteService.durable service).inventoryPage (p, n) (id - 1).toUInt64 1 g = .ok #[run.val] h ∧
      front.run p n epoch id g = .ok (some detail) t ∧
      Hydra.Web.Jobsets.RemoteService.readRun service run.val h = .ok shown t ∧
      detail = ⟨p, n, epoch, run.val.binding.selections, shown.val, restartParent run.val⟩ ∧
      bytes = (if front.logsEnabled then (Lean.toJson detail).setObjVal! "logsEnabled" true
        else Lean.toJson detail).compress.toUTF8 ∧
      ∀ (index : Nat) (build : Build) (pub : Publication), detail.run.builds[index]? = some build →
        build.publication = some pub →
        ∃ grant selected entry w, gateway.evaluation run.val u = .ok (some (grant, selected)) w ∧
          selected[index]? = some entry ∧ Witness gateway observer run.val grant entry build pub ∧
          ∀ (view : View) v, Serves issued before (scopeBytes (p, n)) view →
            registry.lookup (scopeBytes (p, n)) token.toUTF8 u =
              .ok (observe view (.lookup (scopeBytes (p, n)) token.toUTF8)) v →
            registry.lookup (scopeBytes (p, n)) token.toUTF8 u = .ok (some raw) v ∧
            Assigned cfg store reports run.val raw grant selected v w := by
  obtain ⟨num, reused, reply, submitted⟩ :=
    Hydra.Web.Http.Observation.accepted_submission start decoded taken
  cases registered_reply.mp (Prod.ext rfl reply :
    Http.Trigger.reply (.registered id replayed) = Http.Trigger.reply (.registered num reused))
  obtain ⟨_, _, parsedPost, triggered⟩ := submit_registered_iff.mp submitted
  rw [decoded] at parsedPost; cases parsedPost
  obtain ⟨_, _, answer, t, returned, served, rendered⟩ :=
    (historical_body_iff front get g target method parts parsed bytes).mp ok
  obtain ⟨run, raw, x, shown, saved, recorded, decodedRun, woke, number, _, inventory,
    history, _, read, detail⟩ := trigger_history start uses triggered covered pages opened page route returned
  obtain ⟨u, entries⟩ := origin queue installed ordinary read
  refine ⟨run, raw, x, answer.val, t, u, shown, saved, recorded, decodedRun, woke, number, history,
    inventory, served, read, detail, rendered, ?_⟩
  rw [detail]
  intro index build pub row published
  obtain ⟨grant, selected, entry, w, evaluated, found, witness⟩ := entries index build pub row published
  refine ⟨grant, selected, entry, w, evaluated, found, witness, fun view v faithful lookup => ?_⟩
  rw [Hydra.Web.Http.ReadRecovery.lookup_saved faithful (covered _ _ recorded)] at lookup
  rw [assignment] at evaluated
  exact ⟨lookup, assigned (by rwa [run.property.1, run.property.2.1]) evaluated⟩

end Trigger

end Hydra.Web.Jobsets.NamedPublication
