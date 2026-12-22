module

public import HydraWebGatewayLaws.Jobsets.NativeAttribution
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination.Core
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
public import HydraSystemLaws.Delivery.NativePublication
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraWeb.Jobsets.Remote
public import HydraWeb.Jobsets.NativeWorker
public import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.Remote
public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraEvaluationLaws.Execution.JobPublication
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerServer.Grpc
public import HydraWorkerServerLaws.Grpc
public import HydraWebGatewayLaws.Http.Endpoint
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.RequestResolution
import HydraDeliveryNixLaws.NamedDelivery.Listener
import HydraWebLocalLaws.Jobsets
import all HydraWeb.Jobsets.Remote.Destination
import all HydraWeb.Jobsets.Remote.Journal
import all HydraWeb.Jobsets.Remote.Scheduled
import all HydraWeb.Jobsets.NativeWorker
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.NativeAdmission
import all HydraAdmission.LiveAdmission
import all HydraWebGatewayLaws.Jobsets.NativeAttribution
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWebGatewayLaws.Http.AsyncBridge
import all HydraSystemLaws.Delivery.NativePublication
import all HydraSystemLaws.Store.PublicationRefinement.Joint
import all HydraCompletionApi.Completion
import all HydraJobsetLaws.Protocol.JobsetGateway.Handler
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorkerServerLaws.Grpc
import all HydraWorkerServer.Grpc
import all Lean.Data.Json.FromToJson.Basic

/-! Trace an advertised native path through the actual worker, publication,
destination verification, joint family reads, checked historical caller reads,
recovery replay, and historical reuse policy. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller Hydra.Completion Hydra.Agent NativeWorker NativePublication Hydra.WP Std.WP
open Hydra.Web.Jobsets (Stores RemoteService RunObservation)
open RealizationHandoff (SelectedIntent)
open Hydra.Jobset (Build)

section Caller
open DurableService Hydra.Web.Http.ReadRecovery Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Store.PublicationEvidence Hydra.Store.PublicationRefinement
open Hydra.Controller.RealizationInventory (Reflects Registered)
open Hydra.Web.Http.StdHttpBridge (bodyData)
open Hydra.Web.Http.Observation (callerTraces_eq submit_registered_iff historical_ok_iff
  handleRequest dispatched historical_body_iff)
open Hydra.Protocol.JobsetGateway (callerTraces replies endpointLts exchange_trace)
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.Grpc (InterpretedCompletion interpreted_completion interpret completeEvidenced)
open Lean (Json toJson)
open Hydra.JobPublication (DestinationObservation)
open Std.Async (ContextAsync EAsync MaybeTask)
local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Evaluator.Journal.Attempt → Prop
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle (Evidenced.Decision ByteArray)
local notation "Reader" => Key → IO (Evidenced.Observation ByteArray)
local notation "LedgerRead" => GrantRecovery.State UInt64 UInt64 String
variable {service : RemoteService} {pool : NativeWorker.Pool} {scope : DynamicScope}
  {build : Build} {i : Nat} {info : Jobset.Publication} {path : String} {s : World}
/-- Shared trigger registration and durable history read observation. -/
public abbrev TriggerHistory (initial : DurableService) (old : Port)
    (wake : DurableReceipt → BaseIO Bool) (p n token epoch : String)
    (force replayed : Bool) (id : Nat) (s b c : World)
    (reader : (r : DurableReceipt) → IO (Displayed r))
    (r : Matched (p, n) token force) (detail : Jobset.RunDetail)
    (post : World → Prop) : Prop :=
  ∃ (run : Raw) (u : World) (shown : Displayed r.val),
    initial.Recorded old (p, n) token force replayed run s u ∧
    Decodes (p, n) token run r.val ∧ post (wake r.val u).state ∧
    r.val.attempt.invocation.toNat = id ∧ r.val.binding.producer.historyEpoch = some epoch ∧
    reader r.val b = .ok shown c ∧
    detail = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩
/-- Shared gateway store, capture and receipt agreement for a committed native completion. -/
public abbrev CommitDisplay (pool : Pool) (intent : SelectedIntent) (build : Build) (path : String)
    (h : NativeResult.Dispatch) (echo : Control.Evidence) (bytes : ByteArray)
    (receipt : NativeResult.Receipt h) (pub : Publication) (result : Completed)
    (current : Current (Publication.destination pub) result) (s t : World) : Prop :=
  ∃ store evidence q v w z,
    receipt.result.evidence = echo ∧
    WorkEvidence.decode intent s = .ok evidence q ∧
    Pool.store pool = .inr store ∧
    store.authority h.key q = .ok (.terminal h.dispatch.assignment .succeeded) v ∧
    store.read h.key v = .ok (.terminal (.succeeded bytes)) w ∧
    store.lookupGrantReceipt h.key h.dispatch.operation
      ⟨h.dispatch.claimant, none, h.dispatch.descriptor⟩ w =
        .ok (some (.recorded (.granted h.dispatch.assignment))) z ∧
    NativeResult.read result.handle bytes = some result.receipt ∧
    Pool.publication pool = some pub ∧
    NativePublication.observe (Publication.journal pub) (Publication.destination pub) result z =
      .ok (some current) t ∧
    current.captured (Publication.journal pub) z t ∧
    result.handle = h ∧ result.receipt.result = receipt.result ∧
    current.retained.observation.roots = #[receipt.result.artifact] ∧
    path = receipt.result.path ∧ path = echo.outputPath ∧ build.status = .succeeded
/-- Indexed inventory row matching the invocation attempt and faithful to committed registrations. -/
public abbrev AttributedRow (service : RemoteService) (observed : Option RunObservation)
    (all : Array (SelectedIntent × Key)) (r : DurableReceipt) (i : Nat) (build : Build)
    (row : SelectedIntent × Key) : Prop :=
  (all.filter (·.1.origin.attempt == r.attempt))[i]? = some row ∧
  ReadRow service observed all r row build ∧
  ∀ base calls prior, Registered base calls prior →
    Reflects (ReportMaterialization.Runtime.history base calls) all →
    prior.1.origin = ⟨r.attempt, build.selection.name, build.selection.output⟩ → row = prior
private theorem TriggerHistory.weaken {initial : DurableService} {old : Port}
    {wake : DurableReceipt → BaseIO Bool} {p n token epoch : String}
    {force replayed : Bool} {id : Nat} {s b c : World}
    {reader : (r : DurableReceipt) → IO (Displayed r)}
    {r : Matched (p, n) token force} {detail : Jobset.RunDetail} {P Q : World → Prop}
    (h : TriggerHistory initial old wake p n token epoch force replayed id s b c reader r detail P)
    (imp : ∀ w, P w → Q w) :
    TriggerHistory initial old wake p n token epoch force replayed id s b c reader r detail Q := by
  obtain ⟨run, u, shown, rec, dec, post, num, era, rd, det⟩ := h
  exact ⟨run, u, shown, rec, dec, imp _ post, num, era, rd, det⟩
private theorem prior_eq {observed : Option RunObservation} {all : Array (SelectedIntent × Key)}
    {receipt : DurableReceipt} {row prior : SelectedIntent × Key} {start calls}
    (queried : ReadRow service observed all receipt row build)
    (committed : Registered start calls prior)
    (sound : Reflects (ReportMaterialization.Runtime.history start calls) all)
    (origin : prior.1.origin = ⟨receipt.attempt, build.selection.name, build.selection.output⟩) :
    row = prior := by
  have equal : prior.1.origin = row.1.origin := by rw [origin, queried.selection, ← queried.attempt]
  have historical := committed.retained; rw [equal, sound _ queried.member] at historical
  rcases row with ⟨⟨_, _, _⟩, _⟩; rcases prior with ⟨⟨_, _, _⟩, _⟩; cases historical; cases equal; rfl
private theorem attributed_at {observed : Option RunObservation}
    {all : Array (SelectedIntent × Key)} {r : DurableReceipt} {builds : Array Build}
    (pairs : List.Forall₂ (ReadRow service observed all r) (all.filter (·.1.origin.attempt == r.attempt)).toList builds.toList)
    (atIndex : builds[i]? = some build) :
    ∃ row, AttributedRow service observed all r i build row ∧ ReadRow service observed all r row build := by
  obtain ⟨right, rfl⟩ := Array.getElem?_eq_some_iff.mp atIndex
  have left := lt_of_lt_of_eq right (by simpa only [Array.length_toList] using pairs.length_eq.symm)
  have queried : ReadRow service observed all r (all.filter (·.1.origin.attempt == r.attempt))[i] builds[i] := by
    simpa only [List.get_eq_getElem, Array.getElem_toList] using
      pairs.get (i := i) (by simpa only [Array.length_toList] using left) (by simpa using right)
  exact ⟨_, ⟨Array.getElem?_eq_some_iff.mpr ⟨left, rfl⟩, queried, fun _ _ _ => prior_eq queried⟩, queried⟩
/-- Locate the worker's guard in a history that issued the entire dispatch,
including its operation and descriptor. The common cut may follow more
ledger transitions. No gateway read enters this premise. -/
public def WriterProjection (cut : Ledger) (writer : Native) (reader : Reader)
    (nix : System.FilePath) (h : NativeResult.Dispatch) (echo : Control.Evidence)
    (a b : World) : Prop :=
  ∀ receipt history u phase bundle v w,
    reader h.key a = .ok history u →
    (history = .unknown ∨ history = .pending ∨ history = .terminal .cancelled) →
    writer.observe h u = .ok (some ⟨phase, some (.ok bundle)⟩) v →
    NativeResult.capture nix h echo bundle v = .ok (some receipt) w →
    writer.Guard h (.succeeded receipt.encode) .committed w b →
    ∃ first prior : Ledger,
      let step := prior.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded receipt.encode)
      first.authority.pendingDispatch h.key = some h.dispatch ∧
      Relation.ReflTransGen Step first prior ∧ step.1 = .committed ∧
      Relation.ReflTransGen Step step.2 cut
/-- Locate the terminal read on the gateway's own store at or after the
cut. This premise receives only the key, without a worker receipt. -/
public def GatewayProjection (cut : Ledger) (pool : Pool) (intent : SelectedIntent)
    (key : Key) (s : World) : Prop :=
  ∀ store bytes evidence q assignment v w,
    WorkEvidence.decode intent s = .ok evidence q →
    Pool.store pool = .inr store →
    store.authority key q = .ok (.terminal assignment .succeeded) v →
    store.read key v = .ok (.terminal (.succeeded bytes)) w →
    ∃ after : Ledger, Relation.ReflTransGen Step cut after ∧
      after.read key = .terminal (.succeeded bytes)
/-- Worker completion and gateway projections determine the committed receipt and capture. -/
public abbrev CommitClaim (pool : Pool) (prior : SelectedIntent) (build : Build) (path : String)
    (h : NativeResult.Dispatch) (x y : World)
    (extra : ∀ {pub result}, NativeResult.Receipt h →
      Current (Publication.destination pub) result → Prop := fun {_ _} _ _ => True) : Prop :=
  ∀ (writer : Native) (reader : Reader) (cut : Ledger) (nix : System.FilePath)
    (echo : Control.Evidence) (j k : World),
    InterpretedCompletion writer reader nix h echo .committed j k →
    (∀ receipt history m, reader h.key j = .ok history m →
      Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed m k →
      NativeResult.read h receipt.encode = some receipt) →
    WriterProjection cut writer reader nix h echo j k → GatewayProjection cut pool prior h.key x →
    ∃ (receipt : NativeResult.Receipt h), ∃ history m pub result current,
      reader h.key j = .ok history m ∧
      Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed m k ∧
      completed cut h.key = some (.completed h (.succeeded receipt.encode)) ∧
      CommitDisplay pool prior build path h echo receipt.encode receipt pub result current x y ∧ extra receipt current
private theorem commit_display_of_published
    {observed : Option RunObservation} {intent : SelectedIntent}
    {cut : Ledger} {h : NativeResult.Dispatch} {echo : Control.Evidence} {t : World}
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (read : RemoteService.readUnreserved service observed intent h.key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (reads : GatewayProjection cut pool intent h.key s)
    {receipt : NativeResult.Receipt h} {bytes : ByteArray} (same : receipt.result.evidence = echo)
    (atCut : cut.read h.key = .terminal (.succeeded bytes))
    (decoded : NativeResult.read h bytes = some receipt) :
    ∃ pub result current,
      CommitDisplay pool intent build path h echo bytes receipt pub result current s t := by
  obtain ⟨store, pub, result, current, _, evidence, assignment, _, q, v, w, z, checked, stores,
    pubs, authority, seen, lookup, now, captured, root, dispatch, decodedRec, _, status, _, _, _, shown, _⟩ :=
    published worker dynamic read publication advertised
  obtain ⟨_, steps, later⟩ := reads store _ evidence q assignment v w checked stores authority seen
  cases (retained steps atCut).symm.trans later
  obtain ⟨handle, contents⟩ := Agent.Grpc.Completion.read_unique decodedRec decoded
  refine ⟨pub, result, current, store, evidence, q, v, w, z, same, checked, stores,
    (by rw [← handle, dispatch]; exact authority), seen, (by rw [← handle, dispatch]; exact lookup),
    decodedRec, pubs, now, captured, handle, contents, by rw [root, contents], by rw [shown, contents],
    by rw [shown, contents, ← same]; rfl, status⟩
/-- A committed interpreter call and a path advertised for the same key
agree on the full dispatch and native result. The round trip concerns
only the receipt made by this call. The adapter still has to justify the
projections and the origin of the supplied intent and key. -/
private theorem advertised_commit
    {observed : Option RunObservation} {intent : SelectedIntent}
    {writer : Native} {reader : Reader} {cut : Ledger}
    {nix : System.FilePath} {h : NativeResult.Dispatch} {echo : Control.Evidence} {a b t : World}
    (called : InterpretedCompletion writer reader nix h echo .committed a b)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (read : RemoteService.readUnreserved service observed intent h.key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (roundtrip : ∀ receipt history u, reader h.key a = .ok history u →
      Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed u b →
      NativeResult.read h receipt.encode = some receipt)
    (writes : WriterProjection cut writer reader nix h echo a b)
    (reads : GatewayProjection cut pool intent h.key s) :
    ∃ (receipt : NativeResult.Receipt h), ∃ history u pub result current,
      reader h.key a = .ok history u ∧
      Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed u b ∧
      completed cut h.key = some (.completed h (.succeeded receipt.encode)) ∧
      CommitDisplay pool intent build path h echo receipt.encode receipt pub result current s t := by
  obtain ⟨receipt, same, branch⟩ := interpreted_completion called (.inl rfl)
  rcases branch with ⟨bad, _⟩ | ⟨history, u, first, eligible, fresh⟩; · cases bad
  have checkedWrite := fresh; obtain ⟨phase, bundle, o, p, obs, _, _, capture, guard⟩ := checkedWrite
  obtain ⟨_, _, pending, prefixSteps, accepted, future⟩ := writes receipt history u phase bundle o p first eligible obs capture guard
  obtain ⟨confirmedAt, atCut, _⟩ := confirmed pending prefixSteps (.inl accepted) future
  obtain ⟨pub, result, current, cd⟩ := commit_display_of_published worker dynamic read publication
    advertised reads same atCut (roundtrip receipt history u first fresh)
  exact ⟨receipt, history, u, pub, result, current, first, fresh, confirmedAt, cd⟩
/-- Project just the handler's initial read. A concurrent positive guard
with an earlier pending read need not satisfy this premise. -/
public def RetryProjection (cut : Ledger) (reader : Reader) (key : Key) (a : World) : Prop :=
  ∀ answer u, reader key a = .ok answer u →
    ∃ after : Ledger, Relation.ReflTransGen Step cut after ∧ after.read key = answer
private theorem session_read {h : NativeResult.Dispatch} {cut : Ledger} {bytes : ByteArray}
    (session : completed cut h.key = some (.completed h (.succeeded bytes))) :
    cut.read h.key = .terminal (.succeeded bytes) := by
  unfold ExecutionAuthority.CompletionHistory.completed at session; split at session
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at session; obtain ⟨_, _, _, _, session⟩ := session
    split at session
    · simp only [Option.bind_eq_some_iff] at session; obtain ⟨_, _, eq⟩ := session
      injection Option.some.inj eq with _ same; rwa [← same]
    · cases session
  · cases session
/-- A positive handler answer obtained after the completed session can
only replay the stored receipt. Its final world is the read's final world.
The handler itself supplies the successful decoding. -/
public theorem recovered_completion
    {writer : Native} {reader : Reader} {cut : Ledger} {bytes : ByteArray}
    {nix : System.FilePath} {h : NativeResult.Dispatch} {echo : Control.Evidence} {a b : World}
    {status : Authorized.ResolveResult}
    (session : completed cut h.key = some (.completed h (.succeeded bytes)))
    (called : InterpretedCompletion writer reader nix h echo status a b)
    (positive : status = .committed ∨ status = .alreadyCommitted)
    (retry : RetryProjection cut reader h.key a) :
    status = .alreadyCommitted ∧ ∃ receipt : NativeResult.Receipt h,
      bytes = receipt.encode ∧ receipt.result.evidence = echo ∧
      reader h.key a = .ok (.terminal (.succeeded bytes)) b ∧
      NativeResult.read h bytes = some receipt := by
  obtain ⟨receipt, same, branch⟩ := interpreted_completion called positive
  have terminal : ∀ answer u, reader h.key a = .ok answer u → answer = .terminal (.succeeded bytes) := fun answer u read =>
    let ⟨_, steps, seen⟩ := retry answer u read; seen.symm.trans (retained steps (session_read session))
  rcases branch with ⟨already, read, decoded⟩ | ⟨_, _, read, eligible, _⟩
  · cases terminal _ _ read; exact ⟨already, receipt, rfl, same, read, decoded⟩
  · rw [terminal _ _ read] at eligible; rcases eligible with bad | bad | bad <;> cases bad
/-- Both views of one success. The gateway's own grant lookup, destination
capture and retained root remain explicit. -/
public def ReplayDisplay (pool : Pool) (intent : SelectedIntent) (build : Build) (path : String)
    (h : NativeResult.Dispatch) (echo : Control.Evidence) (bytes : ByteArray)
    (reader : Reader) (a b s t : World) : Prop :=
  ∃ (receipt : NativeResult.Receipt h), ∃ pub result current,
    bytes = receipt.encode ∧
    reader h.key a = .ok (.terminal (.succeeded bytes)) b ∧
    NativeResult.read h bytes = some receipt ∧
    CommitDisplay pool intent build path h echo bytes receipt pub result current s t
/-- The retry and gateway may read different suffixes of the protected
decision. Neither view supplies the other's receipt as a premise. -/
private theorem advertised_replay
    {observed : Option RunObservation} {intent : SelectedIntent}
    {writer : Native} {reader : Reader} {cut : Ledger} {bytes : ByteArray}
    {nix : System.FilePath} {h : NativeResult.Dispatch} {echo : Control.Evidence} {a b t : World}
    {status : Authorized.ResolveResult}
    (session : completed cut h.key = some (.completed h (.succeeded bytes)))
    (called : InterpretedCompletion writer reader nix h echo status a b)
    (positive : status = .committed ∨ status = .alreadyCommitted)
    (retry : RetryProjection cut reader h.key a)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (read : RemoteService.readUnreserved service observed intent h.key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (reads : GatewayProjection cut pool intent h.key s) :
    status = .alreadyCommitted ∧ ReplayDisplay pool intent build path h echo bytes reader a b s t := by
  obtain ⟨already, receipt, rfl, same, terminal, checkedReceipt⟩ := recovered_completion session called positive retry
  obtain ⟨pub, result, current, cd⟩ :=
    commit_display_of_published worker dynamic read publication advertised reads same (session_read session) checkedReceipt
  exact ⟨already, receipt, pub, result, current, rfl, terminal, checkedReceipt, cd⟩

section CallerSection
variable {first front : Jobset.Service} {old current : Port} {initial : DurableService}
  {wake : DurableReceipt → BaseIO Bool} {p n token epoch : String} {force replayed : Bool}
  {id : Nat} {issued : Issued} {before : Log} {view : View}
private theorem history_inventory {t a b c : World} {answer logs}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (accepted : Http.dispatch first (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none)
    (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (reply : Http.dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, logs))) c) :
    ∃ (r : Matched (p, n) token force), ∃ all observed v w,
      TriggerHistory initial old wake p n token epoch force replayed id s b c
        (RemoteService.readRun service) r answer.val (· = t) ∧
      (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
      List.Forall₂ (ReadRow service observed all r.val)
        (all.filter (·.1.origin.attempt == r.val.attempt)).toList answer.val.run.builds.toList := by
  obtain ⟨r, run, u, shown, _, saved, matched, wakeState, invocation, _, singleton, era, frontRun, reading, detail⟩ :=
    trigger_history start uses accepted covered serving opened page route reply
  obtain ⟨_, _, _, _, all, observed, v, w, raw, found, _, _, _, _, inventory, pairs⟩ :=
    history direct unreserved worker frontRun
  rw [singleton] at raw; cases raw; cases found
  exact ⟨r, all, observed, v, w, ⟨run, u, shown, saved, matched, wakeState, invocation, era, reading, detail⟩, inventory, pairs⟩
/-- Starting from a checked trigger, follow the returned invocation on a
direct worker gateway. An advertised path at a given position requires
a receiving capture for that position's terminal receipt. The
registration page must reflect a protected history in the same scope. -/
private theorem trigger_retained {a b c t : World} {answer logs}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (triggered : Http.dispatch first (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none) (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer) (dynamic : (Pool.config pool).dynamicScope = some scope)
    (returned : Http.dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, logs))) c)
    (atIndex : answer.val.run.builds[i]? = some build)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    ∃ (r : Matched (p, n) token force),
      TriggerHistory initial old wake p n token epoch force replayed id s b c
        (RemoteService.readRun service) r answer.val (· = t) ∧
      ∃ all observed row v w x y,
        (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
        AttributedRow service observed all r.val i build row ∧
        RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
        ∃ store pub result live bytes,
          PublishedRead pool scope row.1 row.2 build info path x y store pub result live bytes := by
  obtain ⟨r, all, observed, v, w, th, inventory, pairs⟩ :=
    history_inventory start uses triggered covered serving opened page route direct unreserved worker returned
  obtain ⟨row, attr, queried⟩ := attributed_at pairs atIndex
  obtain ⟨x, y, called⟩ := queried.called advertised
  exact ⟨r, th, all, observed, row, v, w, x, y, inventory, attr, called,
    published worker dynamic called publication advertised⟩
/-- Follow the registered invocation into the caller's indexed build.
If the inventory reflects a registration of that origin, the worker
completion for its key determines the receipt and the receiving root.
Only the completion projections order ledger transitions. The two
caller observations can use different services and initial IO states. -/
private theorem caller_commit {a b : World} {answer logs} {firstReport nextReport : IO.Error → IO Unit}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (triggered : [.request, .response (.observed (.registered id replayed))] ∈
      callerTraces (replies first firstReport s) (.trigger p n force (some token)))
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none) (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer) (dynamic : (Pool.config pool).dynamicScope = some scope)
    (returned : [.request, .response (.observed (some (answer, logs)))] ∈
      callerTraces (replies front nextReport a) (.run p n epoch id))
    (atIndex : answer.val.run.builds[i]? = some build)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    ∃ (r : Matched (p, n) token force) (c : World),
      TriggerHistory initial old wake p n token epoch force replayed id s b c
        (RemoteService.readRun service) r answer.val (fun _ => True) ∧
      ∃ all observed row v w x y,
        (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
        AttributedRow service observed all r.val i build row ∧
        RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
        ∀ base calls (prior : SelectedIntent) (h : NativeResult.Dispatch),
          Registered base calls (prior, h.key) →
          Reflects (ReportMaterialization.Runtime.history base calls) all →
          prior.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ →
          row = (prior, h.key) ∧ CommitClaim pool prior build path h x y := by
  rw [callerTraces_eq] at triggered returned
  obtain ⟨t, accepted⟩ := triggered.2 (.observed (.registered id replayed)) (by simp)
  obtain ⟨c, reply⟩ := returned.2 (.observed (some (answer, logs))) (by simp)
  obtain ⟨r, th, all, observed, row, v, w, x, y, inventory, attr, read, _⟩ :=
    trigger_retained start uses accepted covered serving opened page route direct unreserved worker
      dynamic reply atIndex publication advertised
  refine ⟨r, c, th.weaken (fun _ _ => trivial), all, observed, row, v, w, x, y, inventory, attr, read,
    fun base calls prior h registered reflected origin => ?_⟩
  have exactRow := attr.2.2 base calls _ registered reflected origin; rw [exactRow] at read
  exact ⟨exactRow, fun writer reader cut nix echo j k called roundtrip writes reads =>
    let ⟨receipt, history, m, pub, result, current, rd, fresh, comp, cd⟩ :=
      advertised_commit called worker dynamic read publication advertised roundtrip writes reads
    ⟨receipt, history, m, pub, result, current, rd, fresh, comp, cd, trivial⟩⟩
private theorem http_historical_ok {front : Jobset.Service} {p n token epoch segment : String}
    {force replayed : Bool} {id : Nat} {t a c : World} {body : ByteArray} {payload : Json}
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit first p n body s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t)
    (sameId : segment.toNat? = some id)
    (returned : Http.Historical.read front p n epoch segment a = .ok (.ok, payload) c) :
    Http.dispatch first (.trigger p n force (some token)) s = .ok (.observed (.registered id replayed)) t ∧
    toString id = segment ∧ ∃ answer : { d : Jobset.RunDetail // d.project = p ∧ d.name = n ∧
        d.epoch = epoch ∧ d.run.id = id ∧ ¬epoch.trimAscii.isEmpty = true ∧ d.validParent = true },
      Http.dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, front.logsEnabled))) c ∧
      payload = (if front.logsEnabled then (toJson answer.val).setObjVal! "logsEnabled" true else toJson answer.val) := by
  obtain ⟨_, _, parsed, accepted⟩ := submit_registered_iff.mp submitted; rw [decoded] at parsed; cases parsed
  obtain ⟨canonical, _, answer, logs, reply, rendered⟩ := (historical_ok_iff sameId).mp returned
  have flag := ((Http.Observation.run_iff _).mp reply).2; simp only [Option.all_some, beq_iff_eq] at flag; subst logs
  exact ⟨accepted, canonical, answer, reply, rendered⟩
/-- Correlate the two HTTP handler results by jobset and invocation.
The POST need only have produced its durable reply, even if delivery
failed. Every published path in the historical payload has a receiving
observation for the selected row of that original attempt. Interpret
the final query at one receiver with faithful registrations and acceptance
of the verified paths there. Decoding the exact dispatch separately
links the receipt to the displayed output name. This gives usability for that artifact at
that observation. It gives neither a lease nor a joint cut for other rows. -/
public theorem historical_publication {segment : String} {t a b c : World} {body : ByteArray} {payload : Json}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit first p n body s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t)
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none) (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer) (dynamic : (Pool.config pool).dynamicScope = some scope)
    (sameId : segment.toNat? = some id)
    (returned : Http.Historical.read front p n epoch segment a = .ok (.ok, payload) c) :
    toString id = segment ∧ ∃ detail : Jobset.RunDetail,
      detail.project = p ∧ detail.name = n ∧ detail.epoch = epoch ∧ detail.run.id = id ∧
      payload = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true else toJson detail) ∧
      ∃ (r : Matched (p, n) token force),
        TriggerHistory initial old wake p n token epoch force replayed id s b c
          (RemoteService.readRun service) r detail (· = t) ∧
        ∃ all observed v w,
          (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
          (all.filter (·.1.origin.attempt == r.val.attempt)).size = detail.run.builds.size ∧
          ∀ (i : Nat) (build : Build), detail.run.builds[i]? = some build →
            ∃ row, AttributedRow service observed all r.val i build row ∧
              ∀ info path, build.publication = some info → build.outputPath = some path →
                ∃ x y store pub result live bytes,
                  RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
                  PublishedRead pool scope row.1 row.2 build info path x y store pub result live bytes ∧
                  ∃ registry tag u v z stdout after,
                    (Publication.destination pub).targets result registry live.retained.handle.key ∧
                    result.receipt.result.storeDir = registry.storeDir.toString ∧
                    Store.PublicationEvidence.Command registry.nix registry.client #["store", "verify", "--stdin"]
                      (some (String.intercalate "\n"
                        (live.retained.observation.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
                    Store.PublicationEvidence.Query registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
                      #[result.receipt.result.artifact] after v z ∧
                    sameObservation live.retained.observation.table after = true ∧
                    ∀ receiver : DestinationObservation Artifact String,
                      (∀ address entry, after[address]? = some entry →
                        receiver.resolve address = some (entry.artifact address) ∧
                        receiver.references (entry.artifact address) = {a | a ∈ entry.references}) →
                      (∀ address ∈ live.retained.observation.table.toList.map Prod.fst, ∀ artifact,
                        receiver.resolve address = some artifact → artifact ∈ receiver.accepted) →
                      AddressedClosure.usable receiver.references receiver.resolve receiver.accepted
                        {result.receipt.result.artifact} := by
  obtain ⟨accepted, canonical, answer, reply, rendered⟩ := http_historical_ok decoded submitted sameId returned
  obtain ⟨project, name, era, number, _⟩ := answer.property
  obtain ⟨r, all, observed, v, w, th, inventory, pairs⟩ :=
    history_inventory start uses accepted covered serving opened page route direct unreserved worker reply
  refine ⟨canonical, answer.val, project, name, era, number, rendered, r, th, all, observed, v, w,
    inventory, (by simpa only [Array.length_toList] using pairs.length_eq), fun i build index => ?_⟩
  obtain ⟨row, attr, queried⟩ := attributed_at pairs index; refine ⟨row, attr, fun info path publication advertised => ?_⟩
  obtain ⟨x, y, called⟩ := queried.called advertised
  obtain ⟨store, pub, result, live, bytes, hp⟩ := published worker dynamic called publication advertised
  have hp' := hp; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, obs, _, roots, _⟩ := hp'
  obtain ⟨registry, tag, _, _, targets, dir, _, _, _, _, captured⟩ := observe_exact obs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verified, final, same⟩ := capture_calls captured
  refine ⟨x, y, store, pub, result, live, bytes, called, hp, registry, tag, _, _, _, _, _,
    targets, dir, verified, final, same, fun receiver registered trusted => ?_⟩
  simpa only [roots, Array.mem_singleton, Set.ofPred_eq_eq_singleton] using
    live.retained.usable (Store.PublicationRefinement.Joint.verified_rows (receiver := receiver) same registered trusted)
/-- Locate a protected success at the indexed position of the caller's
historical response. The worker may have been replaced since the commit.
The trigger's replay flag and the worker's completion status are independent. -/
public theorem caller_replay {a b : World} {answer logs} {firstReport nextReport : IO.Error → IO Unit}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (triggered : [.request, .response (.observed (.registered id replayed))] ∈
      callerTraces (replies first firstReport s) (.trigger p n force (some token)))
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none) (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer) (dynamic : (Pool.config pool).dynamicScope = some scope)
    (returned : [.request, .response (.observed (some (answer, logs)))] ∈
      callerTraces (replies front nextReport a) (.run p n epoch id))
    (atIndex : answer.val.run.builds[i]? = some build)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    ∃ (r : Matched (p, n) token force) (c : World),
      TriggerHistory initial old wake p n token epoch force replayed id s b c
        (RemoteService.readRun service) r answer.val (fun _ => True) ∧
      ∃ all observed row v w x y,
        (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
        AttributedRow service observed all r.val i build row ∧
        RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
        ∀ base calls (prior : SelectedIntent) (h : NativeResult.Dispatch),
          Registered base calls (prior, h.key) →
          Reflects (ReportMaterialization.Runtime.history base calls) all →
          prior.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ →
          row = (prior, h.key) ∧
          ∀ (writer : Native) (reader : Reader) (cut : Ledger) (nix : System.FilePath)
            (echo : Control.Evidence) (j k : World) (status : Authorized.ResolveResult) (bytes : ByteArray),
            completed cut h.key = some (.completed h (.succeeded bytes)) →
            InterpretedCompletion writer reader nix h echo status j k →
            (status = .committed ∨ status = .alreadyCommitted) →
            RetryProjection cut reader h.key j →
            GatewayProjection cut pool prior h.key x →
            status = .alreadyCommitted ∧
              ReplayDisplay pool prior build path h echo bytes reader j k x y := by
  obtain ⟨r, c, th, all, observed, row, v, w, x, y, inventory, attr, read, agreed⟩ :=
    caller_commit start uses triggered covered serving opened page route direct unreserved worker
      dynamic returned atIndex publication advertised
  refine ⟨r, c, th, all, observed, row, v, w, x, y, inventory, attr, read, fun base calls prior h registered reflected origin => ?_⟩
  have exactRow := (agreed base calls prior h registered reflected origin).1; rw [exactRow] at read
  exact ⟨exactRow, fun writer reader cut nix echo j k status bytes session called positive retry reads =>
    advertised_replay session called positive retry worker dynamic read publication advertised reads⟩
end CallerSection
end Caller
end Hydra.Web.Jobsets.NativeAttribution
/-! Invert the native family check on historical reads. -/
namespace Hydra.Web.Jobsets.NativeFamily
open Hydra.Controller Hydra.Jobset NativePublication Hydra.WP Std.WP
open Hydra.Store Hydra.Store.PublicationEvidence Hydra.Store.PublicationRefinement
open Hydra.Store.PublicationRefinement.Joint Hydra.JobPublication Hydra.Availability
open Hydra.Web.Jobsets (Stores RemoteService)
open Hydra.Realization (Interpretation)
open Hydra.JobPublication (DestinationObservation)
variable {target : Destination} {result : Completed} {s t : World}
local notation "Names" => Std.HashSet (List String)
private theorem grouped (name : α → List String) (xs : Array α) (job : List String) :
    (groups name xs).getD job #[] = xs.filter (fun x => name x == job) := by
  have inv : ∀ i m, m = groups name xs → i = xs.size →
      m.getD job #[] = (xs.extract 0 i).filter (fun x => name x == job) := by
    rintro _ _ rfl rfl; unfold groups
    apply Array.foldl_induction (fun i (m : Std.HashMap (List String) (Array α)) => m.getD job #[] = (xs.extract 0 i).filter (fun x => name x == job))
    · simp
    intro i m ih; rw [Std.HashMap.getD_insert, Array.extract_succ_right (by omega) i.isLt, Array.filter_push]
    split <;> rename_i h
    · erw [ite_eq_left h]; rw [beq_iff_eq.mp h, ih]; rfl
    · erw [ite_eq_right h]; exact ih
  simpa using inv _ _ rfl rfl
private theorem checked {target : Destination} {inventory : Std.HashMap (List String) (Array Row)}
    {job : List String} {selections : Array Selection} {s t : World} {initial withheld : Names}
    {requests : List (List String × Array Selection)}
    (many : 1 < selections.size)
    (h : (requests.foldlM (fun blocked (name, chosen) => do
      if chosen.size ≤ 1 then return blocked
      if ← observe target chosen (inventory.getD name #[]) then return blocked
      return blocked.insert name) initial : IO Names) s = .ok withheld t)
    (shown : job ∉ withheld) :
    job ∉ initial ∧ ((job, selections) ∈ requests →
      ∃ a b, observe target selections (inventory.getD job #[]) a = .ok true b) := by
  induction requests generalizing initial s with
  | nil => obtain ⟨rfl, rfl⟩ := EIO.pure_ok h; exact ⟨shown, by simp⟩
  | cons pair tail ih =>
    rcases pair with ⟨name, chosen⟩; rw [List.foldlM_cons] at h
    obtain ⟨next, _, step, rest⟩ := EIO.bind_ok h; obtain ⟨clear, later⟩ := ih rest
    have hstep : (next = initial ∧ (chosen.size ≤ 1 ∨
        ∃ a b, observe target chosen (inventory.getD name #[]) a = .ok true b)) ∨ next = initial.insert name := by
      apply Triple.of_ok step; set_option experimental.vcgen true in vcgen <;> grind
    rcases hstep with ⟨rfl, h1⟩ | rfl
    · exact ⟨clear, fun mem => (List.mem_cons.mp mem).elim (fun eq => by cases eq; exact h1.resolve_left (by omega)) later⟩
    · simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at clear
      exact ⟨clear.2, fun mem => (List.mem_cons.mp mem).elim (fun eq => by cases eq; exact (clear.1 rfl).elim) later⟩
variable {target : Destination} {s t : World} {rows : Array Row} {requested : Array Selection}
/-- A retained path for a job with several requested outputs requires
one successful check of exactly that job's rows, in inventory order. -/
public theorem displayed {withheld : Names} {build : Build} {info : Jobset.Publication} {path : String}
    (h : unavailable (some target) requested rows s = .ok withheld t)
    (many : 1 < (requested.filter (·.name == build.selection.name)).size)
    (retained : (display withheld build).publication = some info) (live : info.retained = true)
    (shown : (display withheld build).outputPath = some path) :
    ∃ a b, observe target (requested.filter (·.name == build.selection.name))
      (rows.filter (·.build.selection.name == build.selection.name)) a = .ok true b := by
  have clear : build.selection.name ∉ withheld := by
    intro blocked; unfold display at retained shown; split at retained
    · rename_i prior was; rw [was] at shown; cases present : prior.retained <;> simp [present, blocked] at retained shown
      cases Option.some.inj (was.symm.trans retained); exact Bool.false_ne_true (present.symm.trans live)
    · rename_i was; change build.publication = some info at retained; rw [was] at retained; cases retained
  unfold unavailable at h; dsimp only at h
  rw [← grouped (·.name) requested] at many
  rw [← grouped (·.name) requested, ← grouped (·.build.selection.name) rows]
  apply (checked many h clear).2; rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, Std.HashMap.getD_eq_getD_getElem?] at *
  cases eq : (groups Selection.name requested)[build.selection.name]? <;> simp_all
/-- Each row keeps its original dispatch key, output name and path. The
selected family permits a permutation of the caller's output order. -/
public theorem observe_exact (h : observe target requested rows s = .ok true t) :
    (rows.toList.map (fun row => row.build.selection)).Perm requested.toList ∧
    (∀ row ∈ rows, ∃ member, row.member = some member ∧ row.key = member.result.handle.key ∧
      row.build.selection.output = member.result.receipt.result.outputName ∧
      row.build.outputPath = some member.result.receipt.result.path) ∧
    ∃ receipt, target.observeFamily (rows.filterMap (·.member)) s = .ok (some receipt) t := by
  apply Triple.of_ok h; unfold observe; set_option experimental.vcgen true in vcgen <;> simp_all [Except.toOption]
  · rename_i hvalid _ _ _; simpa [Function.comp_def] using (exactSelections_iff ..).mp hvalid.1.1.1
  · rename_i hvalid _ _ _ _
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ‹_ ∈ rows›; have ok := hvalid.2 i hi; unfold aligned at ok
    cases eq : rows[i].member <;> simp [eq] at ok
    exact ⟨_, rfl, ok.1.1.1.1.1.1.2, ok.1.1.1.2, ok.1.2⟩
  · cases ‹Option Receipt› <;> simp_all
end Hydra.Web.Jobsets.NativeFamily
/-! Interpret a published historical row under a policy allowing reuse.
The accepted request comes from the realization registry. The recipient's
current observation and the worker's terminal reference remain separate. -/
namespace Hydra.Web.Jobsets.NativeAttribution.Reuse
open Hydra.Controller Hydra.Completion Hydra.Agent Hydra.RequestResolution NativeWorker NativePublication
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.RealizationInventory (Reflects Registered)
open Hydra.Jobset (Build)
open Hydra.Web.Jobsets (Stores RemoteService)
/-- One original decision together with a receiving observation for it. -/
public structure Evidence where
  selected : SelectedIntent
  result : Completed
  destination : Destination
  current : Current destination result
/-- The read supplies no start time. The input time parameter is irrelevant
because this interpretation refuses all input cutoffs. -/
public def Evidence.attempt (seen : Evidence) (input : Nat) : Attempt UInt64 Evidence Nat :=
  let h := seen.result.handle
  ⟨h.key, h.dispatch.claimant, h.dispatch.assignment, seen, input, none⟩
/-- Require the original selected output, configured dynamic route, canonical
worker receipt and receiving root. This positive policy authorizes no failure
and interprets no ownership or withdrawal rights. -/
public def policy (scope : DynamicScope) (storeDir : String) (destination : Destination) :
    Policy Unit SelectedIntent UInt64 Evidence Nat ByteArray Empty where
  acceptsOutput request attempt bytes :=
    let seen := attempt.provenance
    let h := seen.result.handle
    let result := seen.result.receipt.result
    request.inputNotBefore = none ∧ request.intent = seen.selected ∧
    h.key = attempt.key ∧ h.dispatch.claimant = attempt.claimant ∧
    h.dispatch.assignment = attempt.assignment ∧
    NativeResult.read h bytes = some seen.result.receipt ∧
    seen.destination = destination ∧
    seen.current.retained.observation.roots = #[result.artifact] ∧
    ∃ evidence expected a b,
      WorkEvidence.decode request.intent a = .ok evidence b ∧
      LaunchDescriptor.decode h.dispatch.descriptor = .ok expected ∧
      expected.profile = scope.key ∧ expected.storeDir = some storeDir ∧
      expected.originStore = some scope.originStore ∧ expected.targetStore = some scope.targetStore ∧
      result.derivationPath = evidence.derivationPath ∧
      result.outputName = request.intent.origin.selection ∧
      Evaluator.Outputs.agrees evidence.outputs request.intent.origin.selection result.path = true
  establishesFailure _ _ _ := False
end Hydra.Web.Jobsets.NativeAttribution.Reuse
