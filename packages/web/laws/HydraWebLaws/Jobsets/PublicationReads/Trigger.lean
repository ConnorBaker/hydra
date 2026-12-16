import Batteries.Tactic.OpenPrivate
import HydraWeb.Jobsets.Remote
import HydraWebLaws.Jobsets.PublicationReads.Http
import HydraWebLaws.Jobsets.NativeAttribution.Browser
import HydraFoundation.EST

/-! Bind the observed ordinary browser submission to one direct controller
and the later reserved read. The work may be a replay. -/

namespace Hydra.Web.Jobsets.Publication

open Hydra.Controller Hydra.Evaluator DurableEvaluator
open IetsDurableEvaluator DurableService NativeAttribution
open Hydra.Web.Http.ReadRecovery
open Hydra.Web.Http.Observation (browser_start)
open private RemoteService RemoteService.readRun RemoteService.scheduled RemoteService.stores
  RemoteService.remote RemoteService.durable RemoteService.targets RemoteService.evaluator
  RemoteService.coordinateSingle RemoteService.reconcile ReservedPublication ReservedPublication.destination
  ReservedPublication.pool Stores.reservedPublication Stores.intents awaitBuilds
  from HydraWeb.Jobsets.Remote

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {service : RemoteService} {run : DurableReceipt} {s t : Token}

private theorem awaited {tasks : Array (Task (Except IO.Error Bool))}
    {evaluation : Except IO.Error Unit} {complete : Bool}
    (done : awaitBuilds tasks evaluation s = .ok complete t) :
    evaluation = .ok () := by
  unfold awaitBuilds at done
  obtain ⟨⟨a, b⟩, u, loop, finish⟩ := Hydra.EST.bind_ok.mp done
  obtain ⟨_, _, valid, _⟩ := Hydra.EST.bind_ok.mp finish
  cases a <;> cases valid
  clear done finish
  rw [← Array.forIn_toList] at loop
  generalize tasks.toList = xs at loop
  generalize true = active at loop
  induction xs generalizing evaluation active s with
  | nil =>
    rw [List.forIn_nil] at loop
    cases loop
    rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨step, v, read, rest⟩ := Hydra.EST.bind_ok.mp loop
    obtain ⟨answer, w, _, result⟩ := Hydra.EST.bind_ok.mp read
    cases answer <;> cases result
    · cases ih _ rest
    · exact ih _ rest

private theorem lifted {act : IO Unit}
    (ok : (liftM act.toBaseIO : IO (Except IO.Error Unit)) s = .ok (.ok ()) t) :
    act s = .ok () t := by
  change EST.Out.ok (act.toBaseIO s).val (act.toBaseIO s).state = _ at ok
  unfold EIO.toBaseIO at ok
  cases h : act s <;> rw [h] at ok <;> cases ok
  rfl

/-- The initial IO state of the session call after opening a direct
resolver and allocating both local arrays and the consumption flag. -/
def sessionStart (d : Token) : Token :=
  let tasks := IO.mkRef (#[] : Array (Task (Except IO.Error Bool))) d
  let confirmed := IO.mkRef (#[] : Array (RealizationHandoff.SelectedIntent × Completion.Key)) tasks.state
  (Std.Mutex.new true confirmed.state).state

/-- Even when some realizations are unsettled, a successful controller
return requires the direct session to have returned a marker. -/
theorem coordinated {complete}
    (done : RemoteService.coordinateSingle service run s = .ok complete t) :
    ∃ attached d callback marker w,
      (RemoteService.evaluator service).open run s = .ok attached d ∧
      attached.coordinate (Stores.intents (RemoteService.stores service)) 32
        { maxIdlePolls := 1200, wait := IO.sleep 250 } callback (sessionStart d) = .ok (.ok marker) w := by
  unfold RemoteService.coordinateSingle at done
  obtain ⟨attached, d, connected, done⟩ := Hydra.EST.bind_ok.mp done
  obtain ⟨tasks, _, alloc₁, done⟩ := Hydra.EST.bind_ok.mp done
  obtain ⟨confirmed, _, alloc₂, done⟩ := Hydra.EST.bind_ok.mp done
  obtain ⟨consuming, u, alloc₃, done⟩ := Hydra.EST.bind_ok.mp done
  obtain ⟨result, _, checked, done⟩ := Hydra.EST.bind_ok.mp done
  obtain ⟨_, _, _, done⟩ := Hydra.EST.bind_ok.mp done
  obtain ⟨_, _, _, done⟩ := Hydra.EST.bind_ok.mp done
  have good := awaited done
  subst result
  obtain ⟨answer, w, action, rest⟩ := Hydra.EST.bind_ok.mp (lifted checked)
  cases alloc₁
  cases alloc₂
  cases alloc₃
  cases answer with
  | ok marker => exact ⟨attached, d, _, marker, w, connected, action⟩
  | error reason =>
    cases reason <;> try cases rest
    rename_i problem
    cases problem <;> cases rest

open Lean (toJson)
open Std.Http (URI Header)
open Std.Async (ContextAsync EAsync)
open Hydra.Web.Http.Observation (handleRequest)
open private Std.Http.Body.Full.data from Std.Http.Data.Body.Full
open private Hydra.Web.Http.Observation.accepted_submission from HydraWebLaws.Jobsets.NativeAttribution.Browser
open private registered_reply from HydraWebLaws.Http.Endpoint
open private singleton from HydraWebLaws.Jobsets.NativeAttribution.History
open Hydra.Store.PublicationEvidence

local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Journal.Attempt → Prop

/-- Primary and retained evaluator routes in gateway order. -/
def directRoutes (remote : RemoteConfig) :=
  remote.evaluator.toList.toArray ++ remote.retainedEvaluators

/-- Follow a durable submission through direct recovery into the reserved
historical response. The GET reads from a descendant of the protection
point for the submission. Scheduling, request association and delivery are caller
obligations. A previously bound session can complete without Start. -/
theorem trigger_capture {front : Jobset.Service} {current : Port}
    {p n token epoch segment : String} {body bytes : ByteArray}
    {post get : Std.Http.Request Std.Http.Body.Stream} {postPath getPath : URI.Path}
    {query₁ query₂ : Option URI.Query} {value : Header.Value} {id : Nat} {replayed complete : Bool}
    {ctx₁ ctx₂ : Std.CancellationContext} {c e g h i j : Token}
    {issued : Issued} {before : Log} {late : View}
    {reserved : ReservedPublication} {tools : Tools} {cfg : Config}
    (start : @Jobset.Service.trigger front = (RemoteService.durable service).trigger
      (fun run => RemoteService.reconcile service run))
    (uses : (RemoteService.durable service).Uses current)
    (target : post.line.uri = .originForm postPath query₁) (method : post.line.method = .post)
    (parts : postPath.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "trigger"])
    (header : post.line.headers.get? (Header.Name.ofString! "content-type") = some value)
    (media : ((value.value.splitOn ";").headD "").trimAscii.toString.toLower = "application/json")
    (decoded : Http.Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (EAsync.lift (Http.Trigger.submit front p n body)) : ContextAsync _) ctx₁ s).val.get =
      .ok (Http.Trigger.reply (.registered id replayed)))
    (covered : Protects before (RemoteService.durable service) current p n token false replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) late)
    (direct : RemoteService.scheduled service = none)
    (configured : RemoteService.evaluator service =
      Resolver.combine ((directRoutes (RemoteService.remote service)).map fun route =>
        resolver route.authority route.endpoint none
          (fun job _ => WorkEvidence.encode job.drvPath job.outputs)
          (RemoteService.remote service).reconstructionBytes))
    (coordinator : ∀ run x, (RemoteService.durable service).register (p, n) token false s =
      .ok (.accepted run replayed) x →
      RemoteService.coordinateSingle service run c = .ok complete e ∧
      ∀ attached d, (RemoteService.evaluator service).open run c = .ok attached d →
        ∃ v, attached.observe (sessionStart d) = .ok (.ok .registered) v)
    (later : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 g =
      .ok (Protocol.JobsetRegistryRead.observe late (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) h)
    (installed : Stores.reservedPublication (RemoteService.stores service) = some reserved)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service)
      (RemoteService.readRun service))
    (opened : openDestination tools cfg i = .ok (ReservedPublication.destination reserved) j)
    (uri : get.line.uri = .originForm getPath query₂) (read : get.line.method = .get)
    (segments : getPath.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (returned : ∃ response u, handleRequest front get ctx₂ g = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Std.Http.Body.Full.data response.body = bytes) :
    ∃ run x raw attached callback marker v w route operation endpoint m d y z result,
      (RemoteService.durable service).register (p, n) token false s = .ok (.accepted run replayed) x ∧
      RemoteService.coordinateSingle service run c = .ok complete e ∧
      (RemoteService.evaluator service).open run c = .ok attached d ∧
      attached.observe (sessionStart d) = .ok (.ok .registered) v ∧
      attached.coordinate (Stores.intents (RemoteService.stores service)) 32
        { maxIdlePolls := 1200, wait := IO.sleep 250 } callback (sessionStart d) = .ok (.ok marker) w ∧
      (liftM IO.checkCanceled : IO Bool) v = .ok false y ∧
      (RemoteService.durable service).Recorded current (p, n) token false replayed raw s x ∧
      run.scope = (p, n) ∧ run.triggerId = token ∧ run.force = false ∧
      Decodes (p, n) token raw run ∧
      (RemoteService.reconcile service run false x).state =
        ((liftM (EAsync.lift (Http.Trigger.submit front p n body)) : ContextAsync _) ctx₁ s).state ∧
      run.attempt.invocation.toNat = id ∧ run.binding.producer.historyEpoch = some epoch ∧
      (directRoutes (RemoteService.remote service)).filter (fun r => r.authority == route.authority) = #[route] ∧
      run.binding.producer.authority = some route.authority ∧
      run.binding.producer.operation = some operation ∧
      EvaluationAdmission.endpointFor route.authority route.endpoint
        (RemoteService.remote service).reconstructionBytes m = .ok endpoint d ∧
      endpoint.start ⟨run.attempt, run.binding.producer.profile⟩ run.binding.producer.journalSource
        operation y = .ok (.ok result) z ∧
      (RemoteService.durable service).inventoryPage (p,n) (id-1).toUInt64 1 g = .ok #[run] h ∧
      ∃ (detail : Jobset.RunDetail), ∃ t requests u v all l k store,
        front.run p n epoch id g = .ok (some detail) t ∧
        bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
          else toJson detail).compress.toUTF8 ∧
        (Stores.intents (RemoteService.stores service)).observe l = .ok all k ∧
        List.Forall₂ (FromIntent store)
          (all.filter (·.1.origin.attempt == run.attempt)).toList requests.toList ∧
        (ReservedPublication.destination reserved).readSelected (ReservedPublication.pool reserved)
          run.binding.selections requests u = .ok detail.run.builds v ∧
        ∀ build ∈ detail.run.builds, ∀ path, build.outputPath = some path →
          ∃ held tag expected first last,
            capture tools.nix ⟨tools.nixStore, cfg.store⟩ ⟨cfg.destination, tag, tools.storeDir⟩
              held.roots (some expected) first = .ok held last ∧
            detail.run.builds.size = held.roots.size ∧
            ∀ (i : Nat) (h : i < detail.run.builds.size) (k : i < held.roots.size),
              detail.run.builds[i].outputPath = some held.roots[i].path ∧
              detail.run.builds[i].publication = some ⟨cfg.destination, true, none⟩ := by
  obtain ⟨_, paired⟩ := browser_start start uses target method parts header media
  obtain ⟨number, reused, equal, accepted⟩ := paired decoded taken
  have eq : Http.Trigger.reply (.registered id replayed) = Http.Trigger.reply (.registered number reused) :=
    Prod.ext rfl equal
  cases registered_reply.mp eq
  obtain ⟨num, flag, reply, submitted⟩ :=
    Hydra.Web.Http.Observation.accepted_submission start decoded taken
  have eq : Http.Trigger.reply (.registered id replayed) = Http.Trigger.reply (.registered num flag) :=
    Prod.ext rfl reply
  cases registered_reply.mp eq
  obtain ⟨_, _, parsedPost, dispatched⟩ := Hydra.Web.Http.Observation.submit_registered_iff.mp submitted
  rw [decoded] at parsedPost
  cases parsedPost
  obtain ⟨valid, call⟩ := Hydra.Web.Http.Observation.registration_iff.mp dispatched
  rw [start] at call
  obtain ⟨⟨run, _⟩, x, registration, number, woke⟩ := (registered_iff valid).mp call
  obtain ⟨raw, stored, matched⟩ := register_recorded uses registration
  obtain ⟨done, unbound⟩ := coordinator _ _ registration
  obtain ⟨attached, d, callback, marker, w, connected, action⟩ := coordinated done
  obtain ⟨v₀, first⟩ := unbound _ _ connected
  have linked := connected
  rw [configured] at connected
  have hit := protected_page serving (covered raw x stored)
  rw [← matched.attempt, number] at hit
  have latePage := later
  rw [hit] at latePage
  have exactPage := singleton uses matched latePage
  obtain ⟨_, _, _, scope, key, force, decodedRun, _, _, _,
      evaluator, operation, endpoint, m, y, z, result, unique, auth, op, resolved, permitted, called⟩ :=
    accepted covered serving uses later exactPage (by simp : run ∈ #[run]) connected first action
  obtain ⟨detail, t, actual, r, receipt, requests, u, v, answer, data, seen, head, epoch, id,
      ⟨all, l, k, store, observed, ordered⟩, selected, positive⟩ :=
    reserved_get direct installed route opened uri read segments parsed returned
  rw [exactPage] at seen
  cases seen
  cases head
  rw [← decodedRun.attempt] at called
  refine ⟨run, x, raw, attached, callback, marker, v₀, w, evaluator, operation, endpoint, m, d, y, z, result,
    registration, done, linked, first, action, permitted, stored, scope, key, force,
    matched, woke, id, epoch, unique, auth, op, resolved, called, exactPage,
    detail, t, requests, u, v, all, l, k, store, answer, data, observed, ordered, selected, ?_⟩
  exact fun build mem path shown => (positive build mem path shown).1

end Hydra.Web.Jobsets.Publication
