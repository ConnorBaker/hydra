module

public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.NamedPublication
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraSystemLaws.Delivery.NamedDelivery.Publication
public import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.Remote
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.NamedQueue
import all HydraWeb.Jobsets.NamedPublication
import all HydraWeb.Jobsets.NamedResult
import all HydraWeb.Jobsets.Verdict
import all HydraJobsetApi.Service.Types
import all Std.Http.Data.Body.Full


namespace Hydra.Web.Jobsets.NamedPublication

open Hydra.Controller Hydra.Completion Hydra.Jobset
open scoped Hydra.Controller.RealizationInventory
open RealizationHandoff (SelectedIntent)
open RealizationInventory (mapped)
open Hydra.WP Std.WP

variable {s t : World} {index : Nat}

open Hydra.Web.Jobsets.NamedQueue (openResults)

private theorem caught_some {α : Type} {action : EarlyReturnT (Option α) IO (Option α)} {x : α} :
    ((tryCatchThe IO.Error action fun _ => EarlyReturnT.return none) >>= fun e =>
      EarlyReturn.runK e pure pure : IO (Option α)) s = .ok (some x) t ↔
    ∃ v, action s = .ok v t ∧ EarlyReturn.runK v id id = some x := by
  constructor
  · intro ok
    obtain ⟨r, u, h, out⟩ := EIO.bind_ok ok
    have htry : action s = .ok r u ∨ ∃ e v, action s = .error e v ∧
        (EarlyReturnT.return none : EarlyReturnT (Option α) IO (Option α)) v = .ok r u := by
      apply Triple.of_ok h
      set_option experimental.vcgen true in vcgen <;> subst_vars
      · left; assumption
      · right; exact ⟨_, _, by assumption, by assumption⟩
    rcases htry with ran | ⟨e, v, _, caught⟩
    · cases r with
      | error a =>
        obtain ⟨hEq, rfl⟩ := EIO.pure_ok out
        exact ⟨.error a, ran, hEq⟩
      | ok a =>
        obtain ⟨hEq, rfl⟩ := EIO.pure_ok out
        exact ⟨.ok a, ran, hEq⟩
    · obtain ⟨rfl, rfl⟩ := EIO.pure_ok caught
      cases (EIO.pure_ok out).1
  · rintro ⟨v, ran, found⟩
    let act : IO (Except (Option α) (Option α)) := action
    have htry : (tryCatch act fun _ => pure (.error none) : IO _) s = .ok v t := by
      apply Triple.ok_of
      set_option experimental.vcgen true in vcgen <;> simp_all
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
      · rename_i same
        exact .inr ⟨w, .head _, eq_of_beq same, Option.some.inj first⟩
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
  obtain ⟨hEq, rfl⟩ := EIO.pure_ok done
  cases hEq
  refine ⟨lineage, routes, rfl, ?_, ?_⟩
  · intro claimant route found
    rw [← Array.forIn_toList] at built
    have origin := configured built (by
      intro w m i y j step
      split at step
      · obtain ⟨rfl, rfl⟩ := EIO.pure_ok step; rfl
      · exfalso; apply Triple.of_ok step; set_option experimental.vcgen true in vcgen) found
    simpa [endpoint] using origin
  intro started q r s t
  dsimp only
  refine caught_some.trans ?_
  constructor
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
    simp only [routed] at ok
    split at ok
    case isFalse => obtain ⟨hEq, _⟩ := EIO.pure_ok ok; cases hEq; cases result
    rename_i same
    simp only [↓reduceIte] at ok
    obtain ⟨second, c, tick, ok⟩ := EIO.bind_ok ok
    split at ok
    · obtain ⟨hEq, _⟩ := EIO.pure_ok ok; cases hEq; cases result
    rename_i left
    refine ⟨first, a, dispatch, b, route, second, c, time, early.1, early.2, won, routed,
      eq_of_beq same, tick, Nat.lt_of_not_ge left, ?_⟩
    obtain ⟨value, d, read, ok⟩ := EIO.bind_ok ok
    rcases value with _ | ⟨ev, rows⟩
    · obtain ⟨deadline, v, atRoute, probed⟩ := EIO.bind_ok ok
      obtain ⟨output, _, live, done⟩ := EIO.bind_ok probed
      obtain ⟨hEq, rfl⟩ := EIO.pure_ok done
      cases hEq
      cases result
      exact .inr ⟨d, deadline, v, read, atRoute, live⟩
    · obtain ⟨hEq, rfl⟩ := EIO.pure_ok ok
      cases hEq
      exact .inl ⟨ev, rows, read, result⟩
  · rintro ⟨first, a, dispatch, b, route, second, c, time, enabled, early, won, routed, same,
      tick, left, source⟩
    erw [EIO.bind_of_ok _ time]
    simp only [enabled, Nat.not_le.mpr early, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    erw [EIO.bind_of_ok _ won]
    simp only [routed, same, beq_self_eq_true, ↓reduceIte]
    erw [EIO.bind_of_ok _ tick]
    simp only [Nat.not_le.mpr left, ↓reduceIte]
    rcases source with ⟨ev, rows, recorded, returned⟩ | ⟨u, deadline, v, miss, atRoute, live⟩
    · erw [EIO.bind_of_ok _ recorded]
      exact ⟨Except.error (NamedResult.recorded q ⟨q.key, dispatch⟩ ev (if activities then rows else none)),
        EIO.pure_eq (Except.error (NamedResult.recorded q ⟨q.key, dispatch⟩ ev (if activities then rows else none))) t,
        returned⟩
    · erw [EIO.bind_of_ok _ miss]
      dsimp only
      erw [EIO.bind_of_ok _ atRoute, EIO.bind_of_ok _ live]
      exact ⟨Except.ok (some r), EIO.pure_eq (Except.ok (some r)) t, rfl⟩

private theorem mappedAt {α β : Type} {xs : Array α} {ys : Array β} {f : Nat → α → BaseIO β}
    (done : xs.mapIdxM f s = ⟨ys, t⟩) :
    ys.size = xs.size ∧ ∀ (index : Nat) y, ys[index]? = some y →
    ∃ x a b, xs[index]? = some x ∧ f index x a = ⟨y, b⟩ := by
  have loop (n j : Nat) (h : n + j = xs.size) (acc : Array β) (len : acc.size = j)
      (u : World)
      (out : Array.mapFinIdxM.map xs (fun i x _ => f i x) n j h acc u = ⟨ys, t⟩) :
      ys.size = xs.size ∧ ∀ (index : Nat) y, ys[index]? = some y →
      acc[index]? = some y ∨ ∃ x a b, xs[index]? = some x ∧ f index x a = ⟨y, b⟩ := by
    induction n generalizing j acc u with
    | zero =>
      rw [Array.mapFinIdxM.map.eq_1, BaseIO.pure_eq] at out
      cases out
      exact ⟨by omega, fun _ _ row => .inl row⟩
    | succ n ih =>
      rw [Array.mapFinIdxM.map.eq_2, BaseIO.bind_eq] at out
      have bound : j < xs.size := by omega
      let step := f j xs[j] u
      obtain ⟨size, entries⟩ := ih (j + 1) (by omega) (acc.push step.val)
        (by simp [len]) step.state out
      refine ⟨size, ?_⟩
      intro index y row
      obtain first | later := entries index y row
      · rw [Array.getElem?_push, len] at first
        split at first
        · rename_i eq
          subst index
          cases first
          exact .inr ⟨_, u, step.state, Array.getElem?_eq_getElem bound, rfl⟩
        · exact .inl first
      · exact .inr later
  obtain ⟨size, rows⟩ := loop xs.size 0 rfl _ (show (Array.emptyWithCapacity xs.size : Array β).size = 0 from rfl)
    s done
  exact ⟨size, fun i y row => (rows i y row).resolve_left (by simp)⟩

private theorem before {α β : Type} {xs : Array α} {ys : Array β} {f : α → IO β}
    {y : β} (done : xs.mapM f s = .ok ys t) (row : ys[index]? = some y) :
    ∃ x a b, xs[index]? = some x ∧ f x a = .ok y b := by
  have rel := mapped done
  obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp row
  have lt : index < xs.size := by simpa using
    (show index < xs.toList.length by rw [rel.length_eq]; simpa)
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
  unfold enrich at run
  rw [BaseIO.bind_eq] at run
  obtain ⟨size, rows⟩ := mappedAt run
  refine ⟨size, ?_⟩
  intro i row shown
  obtain ⟨raw, a, _, hx, call⟩ := rows i row shown
  refine ⟨raw, hx, ?_⟩
  cases obs : pending[i]?.bind Pending.observe with
  | none => rw [obs] at call; dsimp only at call; rw [BaseIO.pure_eq] at call; cases call; exact .inl rfl
  | some read =>
    rw [obs] at call
    dsimp only at call
    rw [BaseIO.bind_eq] at call
    split at call
    · rw [BaseIO.pure_eq] at call; cases call
      exact .inl rfl
    rename_i early
    rw [BaseIO.bind_eq, BaseIO.bind_eq] at call
    split at call
    · rw [BaseIO.pure_eq] at call; cases call
      exact .inl rfl
    rename_i timely
    rw [BaseIO.pure_eq] at call
    cases call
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
  refine ⟨raw, hx, ?_⟩
  intro p deferred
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

private theorem worker {observed : Option RunObservation} {started deadline : Nat}
    {intent : SelectedIntent} {key : Key} {p : Pending} {raw : Build} {a b : World}
    (queue : RemoteService.scheduled service = some gateway)
    (installed : RemoteService.namedPublication service = some observer)
    (read : Hydra.Web.Jobsets.RemoteService.readBuild service observed started intent key (some (run, grant)) s = .ok p t)
    (done : (liftM (p.finish deadline) : IO Build) a = .ok raw b)
    (seen : Consulted p raw build pub) :
    Witness gateway observer run grant (intent, key) build pub := by
  unfold Hydra.Web.Jobsets.RemoteService.readBuild at read
  simp only [queue, installed] at read
  obtain ⟨⟨entry, msg⟩, v, progress, read⟩ := EIO.bind_ok read
  obtain ⟨evidence, w, decoded, read⟩ := EIO.bind_ok read
  dsimp only at read
  split at read
  · obtain ⟨result, x, checked, read⟩ := EIO.bind_ok read
    cases result with
    | none =>
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok read
      have hfin := EIO.lift_BaseIO_ok done
      dsimp only at hfin
      rw [BaseIO.pure_eq] at hfin
      cases hfin
      rcases seen with h | ⟨_, _, _, _, _, _, h, _⟩ <;> cases h
    | some r =>
      dsimp only at read
      rcases h : gateway.activityRoute r.handle.dispatch.claimant with _ | ⟨scope, route⟩
      · rw [h] at read
        obtain ⟨rfl, rfl⟩ := EIO.pure_ok read
        have hfin := EIO.lift_BaseIO_ok done
        dsimp only at hfin
        rw [BaseIO.pure_eq] at hfin
        cases hfin
        rcases seen with impossible | ⟨read, time, u, v', now, z, obs, call, tick, timely, rfl⟩
        · cases impossible
        cases obs
        refine ⟨_, r, started, evidence, msg, s, v, w, _, time, u, v', now, z, rfl, rfl, progress,
          decoded, rfl, rfl, checked, call, tick, timely, rfl, rfl, rfl, rfl⟩
      · rw [h] at read
        obtain ⟨rfl, rfl⟩ := EIO.pure_ok read
        have hfin := EIO.lift_BaseIO_ok done
        dsimp only at hfin
        rw [BaseIO.bind_eq, BaseIO.bind_eq, BaseIO.pure_eq] at hfin
        cases hfin
        rcases seen with impossible | ⟨read, time, u, v', now, z, obs, call, tick, timely, rfl⟩
        · cases impossible
        cases obs
        refine ⟨_, r, started, evidence, msg, s, v, w, _, time, u, v', now, z, rfl, rfl, progress,
          decoded, rfl, rfl, checked, call, tick, timely, rfl, rfl, ?_, rfl⟩
        exact congrArg (fun e : Hydra.Agent.Control.Evidence => some e.outputPath)
          (unchanged r scope route _ _)
  all_goals
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok read
    have hfin := EIO.lift_BaseIO_ok done
    dsimp only at hfin
    rw [BaseIO.pure_eq] at hfin
    cases hfin
    rcases seen with h | ⟨_, _, _, _, _, _, h, _⟩ <;> cases h

private theorem origin {shown : DurableService.Displayed run}
    (queue : RemoteService.scheduled service = some gateway)
    (installed : RemoteService.namedPublication service = some observer)
    (ordinary : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (read : Hydra.Web.Jobsets.RemoteService.readRun service run s = .ok shown t)
    : ∃ u, ∀ (index : Nat) (build : Build) (pub : Publication), shown.val.builds[index]? = some build → build.publication = some pub →
        ∃ grant selected entry v, gateway.evaluation run u = .ok (some (grant, selected)) v ∧
          selected[index]? = some entry ∧ Witness gateway observer run grant entry build pub := by
  unfold Hydra.Web.Jobsets.RemoteService.readRun at read
  simp only [queue, installed, ordinary] at read
  obtain ⟨observed, u, _, read⟩ := EIO.bind_ok read
  refine ⟨u, ?_⟩
  intro index build pub row published
  obtain ⟨found, v, inspected, h⟩ := EIO.bind_ok read
  rcases found with _ | ⟨grant, rows, result⟩
  all_goals simp only [pure_bind] at h
  all_goals
    obtain ⟨started, a, clock, h⟩ := EIO.bind_ok h
    obtain ⟨pending, b, first, h⟩ := EIO.bind_ok h
  case' some =>
    rcases answer : (Hydra.Web.Jobsets.classifyEvaluation result).2 with _ | ⟨terminal, session⟩
    all_goals rw [answer] at h
    case' some =>
      cases conflict : observed.bind RunObservation.reportConflict
      all_goals rw [conflict] at h
  all_goals
    split at h
  case' some.some.none.isFalse => obtain ⟨_, _, _, h⟩ := EIO.bind_ok h
  all_goals
    obtain ⟨_, _, _, h⟩ := EIO.bind_ok h
    obtain ⟨_, _, second, h⟩ := EIO.bind_ok h
    obtain ⟨_, _, third, h⟩ := EIO.bind_ok h
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok h
    cases hEq
    obtain ⟨raw, original, receipt⟩ := enriched third row published
    obtain ⟨p, _, _, deferred, finished⟩ := before second original
    obtain ⟨⟨intent, key⟩, _, _, entry, checked⟩ := before first deferred
    try simp at entry
  all_goals
    unfold RemoteEvaluator.inspect at inspected
    obtain ⟨response, _, granted, inspected⟩ := EIO.bind_ok inspected
    rcases response with _ | ⟨g, items⟩
    · cases (EIO.pure_ok inspected).1
    obtain ⟨_, _, _, done⟩ := EIO.bind_ok inspected
    obtain ⟨hEq2, rfl⟩ := EIO.pure_ok done
    cases hEq2
    exact ⟨_, _, _, _, granted, entry, worker queue installed checked finished (receipt _ deferred)⟩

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
  have get := served
  rw [route] at get
  obtain ⟨_, _, _, _, _, _, _, page, head, invocation, epoch, read, detail⟩ := DurableService.history_iff.mp get
  obtain ⟨u, atIndex⟩ := origin queue installed ordinary read
  refine ⟨answer.val, t, _, _, _, _, u, served, rendered, page, head, invocation, epoch, read, detail, ?_⟩
  rw [detail]
  exact atIndex


private structure ConfirmedWitness (gateway : NamedQueue.Gateway) (cap : Capability)
    (sqlite db : System.FilePath) (cfg : NamedQueue.Config) (lineage : LedgerLineage)
    (scope : String) (run : DurableReceipt) (grant : NamedQueue.EvaluationGrant)
    (entry : SelectedIntent × Key) (build : Build) (pub : Publication) where
  q : NamedResult.Query
  r : NamedResult.Result q
  started : Nat
  c : World
  d : World
  raw : Lean.Json
  citation : NamedDelivery.Issue.Citation
  evidence : Lean.Json
  a : World
  b : World
  registered : Lean.Json
  remaining : Nat
  u : World
  v : World
  root : Hydra.Store.PublicationEvidence.Artifact
  results : gateway.results started q c = .ok (some r) d
  key : r.handle.key = entry.2
  assignment : r.handle.dispatch.assignment = q.assignment
  selection : build.selection = ⟨entry.1.origin.name, entry.1.origin.selection⟩
  derivation : build.derivationPath = q.derivationPath
  output : build.outputPath = some root.path
  checkpoint : NamedDelivery.SQLite.Registration.read sqlite db cfg.ledger lineage.identity scope
    cfg.resourceLimits run.scope.1 run.scope.2 run.triggerId run.attempt.invocation
    build.selection.name build.selection.output a = .ok (citation, evidence, registered) b
  same : (registered == raw) = true
  cited : NamedQueue.citedReport run grant.authority grant.operation grant.assignment
    { entry.1 with evidence := (Lean.Json.mkObj [("headlessReport", evidence)]).compress.toUTF8 } =
    .ok (build.derivationPath, q.outputs)
  request : citation.request = entry.2.request
  generation : citation.generation = entry.2.generation
  pos : 0 < remaining
  answered : cap.reader remaining {
    selection := ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
      toString run.attempt.invocation, build.selection.name, build.selection.output⟩
    attempt := run.attempt.number, citation, evidence, winner := r.handle, receiver := cap.receiver
    workerPath := some r.evidence.outputPath, registration := some raw } u = ⟨.observed root, v⟩
  rootPath : root.path = r.evidence.outputPath
  publication : pub = ⟨cap.receiver, true, none⟩
  retained : ∃ retained text initial,
    SQLiteJobsetRunRegistry.lookupExisting sqlite db
      (Lean.toJson run.scope).compress.toUTF8 run.triggerId.toUTF8 initial = .ok (some retained) a ∧
    String.fromUTF8? retained.binding = some text ∧ Lean.Json.parse text = .ok raw

private theorem confirmed_witness {cap : Capability} {sqlite db : System.FilePath}
    {cfg : NamedQueue.Config} {lineage : LedgerLineage} {scope : String}
    {entry : SelectedIntent × Key}
    (seen : Witness gateway (bind cap sqlite db cfg lineage scope) run grant entry build pub) :
    Nonempty (ConfirmedWitness gateway cap sqlite db cfg lineage scope run grant entry build pub) := by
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
    unfold registration at registeredAt
    obtain ⟨retained, _, found, rest⟩ := EIO.bind_ok registeredAt
    cases retained with
    | none => exact (EIO.throw_ok_absurd rest).elim
    | some row =>
      dsimp only at rest
      cases valid : String.fromUTF8? row.binding with
      | none => rw [valid] at rest; exact (EIO.throw_ok_absurd rest).elim
      | some text =>
        rw [valid] at rest
        obtain ⟨_, _, parsed, rest⟩ := EIO.bind_ok rest
        obtain ⟨_, _, typed, rest⟩ := EIO.bind_ok rest
        obtain ⟨json, rfl⟩ := IO.ofExcept_ok parsed
        obtain ⟨_, rfl⟩ := IO.ofExcept_ok typed
        split at rest
        · obtain ⟨hEq, rfl⟩ := EIO.pure_ok rest
          cases hEq
          exact ⟨row, text, _, found, valid, json⟩
        · exfalso
          apply Triple.of_ok rest
          set_option experimental.vcgen true in vcgen
  exact ⟨⟨q, r, _, _, _, _, _, _, _, _, _, _, _, _, root, result, r.supported.1.trans key,
    r.supported.2.1, selection.trans job, drv, path.trans (congrArg some output.symm), read, same,
    cited, by rw [← key]; exact request, by rw [← key]; exact generation, time, answered, output,
    destination, hret⟩⟩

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
  obtain ⟨w⟩ := confirmed_witness seen
  exact ⟨w.q, w.r, w.started, w.c, w.d, w.raw, w.citation, w.evidence, w.a, w.b, w.registered,
    w.remaining, w.u, w.v, w.root, w.results, w.key, w.assignment, w.selection, w.derivation,
    w.output, w.checkpoint, w.same, w.cited, w.request, w.generation, w.pos, w.answered,
    w.rootPath, w.publication, w.retained⟩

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
  obtain ⟨w⟩ := confirmed_witness seen
  have result := w.answered
  rw [installed] at result
  obtain ⟨path, e, u, v, order, reference, deadline, selected, read, locked, bound, live⟩ :=
    indexed_read result
  obtain ⟨_, occurrence, receiver, _, _, winner, _, _, _, _, _, _, first⟩ := bindEntry_iff.mp bound
  exact ⟨w.q, w.r, w.started, w.c, w.d, w.raw, w.citation, w.evidence, w.a, w.b, w.registered,
    path, e, u, v, order, reference, deadline, _, w.root, w.results, selected, read, locked,
    occurrence.symm, receiver.symm, winner.symm, w.key, w.assignment, w.checkpoint, w.same, bound,
    first, live, w.rootPath, w.output, w.publication⟩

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

end Hydra.Web.Jobsets.NamedPublication
