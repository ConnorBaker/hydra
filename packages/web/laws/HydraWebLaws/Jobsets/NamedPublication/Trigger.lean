import Batteries.Tactic.OpenPrivate
import HydraWeb.Jobsets.Remote
import HydraWebLaws.Jobsets.NativeAttribution.Browser
import HydraWebLaws.Jobsets.NamedPublication.Enrollment
import HydraWebLaws.Jobsets.NamedPublication.History

namespace Hydra.Web.Jobsets.NamedPublication

open Hydra.Controller Hydra.Completion Hydra.Jobset
open Hydra.Web.Http.Observation Hydra.Web.Http.ReadRecovery
open Hydra.Protocol.JobsetRegistryRead (observe)
open DurableService NativeAttribution
open Std.Http (URI)
open Std.Async (ContextAsync EAsync)
open private RemoteService RemoteService.readRun RemoteService.scheduled RemoteService.stores
  RemoteService.durable RemoteService.targets RemoteService.namedPublication Stores.reservedPublication
  from HydraWeb.Jobsets.Remote
open private Std.Http.Body.Full.data from Std.Http.Data.Body.Full
open private Hydra.Web.Http.Observation.accepted_submission from HydraWebLaws.Jobsets.NativeAttribution.Browser
open private registered_reply from HydraWebLaws.Http.Endpoint
open private Hydra.Web.Http.ReadRecovery.lookup_saved from HydraWebLaws.Http.ReadRecovery
open private origin from HydraWebLaws.Jobsets.NamedPublication.History
open private assigned from HydraWebLaws.Jobsets.NamedPublication.Enrollment

local notation "World" => ST.Internal.Void IO.RealWorld
local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Evaluator.Journal.Attempt → Prop

/-- Pair the ordinary POST continuation from `browser_start` with the
historical response for its returned invocation. A published row fixes
both the assigned enrollment and the receiving observation at that index.
The lookup premise is local to the actual scheduler input state. -/
theorem trigger_publication {first front : Jobset.Service} {initial : DurableService}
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
    (ordinary : Stores.reservedPublication (RemoteService.stores service) = none)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service)
      (RemoteService.readRun service))
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (ok : ∃ response u, handleRequest front req get g = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Std.Http.Body.Full.data response.body = bytes) :
    ∃ (run : Matched (p, n) token false), ∃ raw x detail t u, ∃ shown : Displayed run.val,
      initial.register (p, n) token false s = .ok (.accepted run.val replayed) x ∧
      initial.Recorded old (p, n) token false replayed raw s x ∧
      Decodes (p, n) token raw run.val ∧
      (wake run.val x).state = ((liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s).state ∧
      run.val.attempt.invocation.toNat = id ∧ run.val.binding.producer.historyEpoch = some epoch ∧
      (RemoteService.durable service).inventoryPage (p, n) (id - 1).toUInt64 1 g = .ok #[run.val] h ∧
      front.run p n epoch id g = .ok (some detail) t ∧
      RemoteService.readRun service run.val h = .ok shown t ∧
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
  have eq : Http.Trigger.reply (.registered id replayed) = Http.Trigger.reply (.registered num reused) :=
    Prod.ext rfl reply
  cases registered_reply.mp eq
  obtain ⟨_, _, parsedPost, triggered⟩ := submit_registered_iff.mp submitted
  rw [decoded] at parsedPost
  cases parsedPost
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
  refine ⟨grant, selected, entry, w, evaluated, found, witness, ?_⟩
  intro view v faithful lookup
  rw [Hydra.Web.Http.ReadRecovery.lookup_saved faithful (covered _ _ recorded)] at lookup
  rw [assignment] at evaluated
  exact ⟨lookup, assigned (by rwa [run.property.1, run.property.2.1]) evaluated⟩

end Hydra.Web.Jobsets.NamedPublication
