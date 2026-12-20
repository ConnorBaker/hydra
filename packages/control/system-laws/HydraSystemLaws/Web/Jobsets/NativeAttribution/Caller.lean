module

public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.History
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Inventory
public import HydraSystemLaws.Delivery.NativePublication
public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.Remote
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerServer.Grpc
public import HydraWorkerServerLaws.Grpc
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
public import HydraWebGatewayLaws.Http.Endpoint
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraFoundationProof.WP
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.RequestResolution
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.NativeWorker
import all HydraNixExecution.NativeResult
import all HydraJobsetLaws.Protocol.JobsetGateway.Handler
import all HydraWeb.Jobsets.NativeFamily
import all HydraWeb.Jobsets.Remote.Gateway
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWebGatewayLaws.Http.AsyncBridge
import all Std.Http.Data.Body.Full
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorkerServerLaws.Grpc
import all HydraWorkerServer.Grpc

/-! Connect checked historical caller reads, native worker completion,
recovery replay, and historical reuse policy through the shared protected
registration and completion cuts. -/


namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller Hydra.Completion Hydra.Agent NativeWorker NativePublication DurableService
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.RealizationInventory (Reflects Registered)
open Hydra.Jobset (Build)
open Hydra.Web.Jobsets (Stores RemoteService)
open Hydra.Web.Http.StdHttpBridge (bodyData)
open Hydra.Web.Http.ReadRecovery
open Hydra.Web.Http.Observation (callerTraces_eq submit_registered_iff historical_ok_iff
  handleRequest dispatched historical_body_iff)
open Hydra.Protocol.JobsetGateway (callerTraces replies endpointLts exchange_trace)
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Agent.Grpc (InterpretedCompletion interpreted_completion interpret completeEvidenced)
open Hydra.WP Std.WP
open Lean (Json toJson)
open Hydra.Store.PublicationEvidence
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

private theorem position {receipt : DurableReceipt} {observed : Option RunObservation}
    {all : Array (SelectedIntent × Key)} {builds : Array Build}
    (pairs : List.Forall₂ (ReadRow service observed all receipt)
      (all.filter (·.1.origin.attempt == receipt.attempt)).toList builds.toList)
    (atIndex : builds[i]? = some build) :
    ∃ row, (all.filter (·.1.origin.attempt == receipt.attempt))[i]? = some row ∧
      ReadRow service observed all receipt row build := by
  obtain ⟨right, rfl⟩ := Array.getElem?_eq_some_iff.mp atIndex
  have len := pairs.length_eq
  simp only [Array.length_toList] at len
  have left := lt_of_lt_of_eq right len.symm
  refine ⟨_, Array.getElem?_eq_some_iff.mpr ⟨left, rfl⟩, ?_⟩
  simpa only [List.get_eq_getElem, Array.getElem_toList] using
    pairs.get (i := i) (by simpa only [Array.length_toList] using left) (by simpa using right)

private theorem prior_eq {observed : Option RunObservation} {all : Array (SelectedIntent × Key)}
    {receipt : DurableReceipt} {row prior : SelectedIntent × Key} {start calls}
    (queried : ReadRow service observed all receipt row build)
    (committed : Registered start calls prior)
    (sound : Reflects (ReportMaterialization.Runtime.history start calls) all)
    (origin : prior.1.origin = ⟨receipt.attempt, build.selection.name, build.selection.output⟩) :
    row = prior := by
  have equal : prior.1.origin = row.1.origin := by
    rw [origin, queried.selection, ← queried.attempt]
  have historical := committed.retained
  rw [equal, sound _ queried.member] at historical
  rcases row with ⟨⟨_, _, _⟩, _⟩
  rcases prior with ⟨⟨_, _, _⟩, _⟩
  cases historical
  cases equal
  rfl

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
      CommitDisplay pool prior build path h echo receipt.encode receipt pub result current x y ∧
      extra receipt current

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
public theorem advertised_commit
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
  rcases branch with ⟨bad, _⟩ | ⟨history, u, first, eligible, fresh⟩
  · cases bad
  have checkedWrite := fresh; obtain ⟨phase, bundle, o, p, obs, _, _, capture, guard⟩ := checkedWrite
  obtain ⟨_, _, pending, prefixSteps, accepted, future⟩ :=
    writes receipt history u phase bundle o p first eligible obs capture guard
  obtain ⟨confirmedAt, atCut, _⟩ := confirmed pending prefixSteps (.inl accepted) future
  obtain ⟨pub, result, current, cd⟩ := commit_display_of_published worker dynamic read publication
    advertised reads same atCut (roundtrip receipt history u first fresh)
  exact ⟨receipt, history, u, pub, result, current, first, fresh, confirmedAt, cd⟩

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
  obtain ⟨r, run, u, shown, _, saved, matched, wakeState, invocation, _, singleton, era,
    frontRun, reading, detail⟩ := trigger_history start uses accepted covered serving opened page route reply
  obtain ⟨_, _, _, _, all, observed, v, w, raw, found, _, _, _, _, inventory, pairs⟩ :=
    history direct unreserved worker frontRun
  rw [singleton] at raw; cases raw; cases found
  exact ⟨r, all, observed, v, w, ⟨run, u, shown, saved, matched, wakeState, invocation, era,
    reading, detail⟩, inventory, pairs⟩

/-- Starting from a checked trigger, follow the returned invocation on a
direct worker gateway. An advertised path at a given position requires
a receiving capture for that position's terminal receipt. The
registration page must reflect a protected history in the same scope. -/
public theorem trigger_retained {a b c t : World} {answer logs}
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
  obtain ⟨row, index, queried⟩ := position pairs atIndex
  obtain ⟨x, y, called⟩ := queried.called advertised
  exact ⟨r, th, all, observed, row, v, w, x, y, inventory,
    ⟨index, queried, fun _ _ _ => prior_eq queried⟩, called,
    published worker dynamic called publication advertised⟩

/-- Follow the registered invocation into the caller's indexed build.
If the inventory reflects a registration of that origin, the worker
completion for its key determines the receipt and the receiving root.
Only the completion projections order ledger transitions. The two
caller observations can use different services and initial IO states. -/
public theorem caller_commit {a b : World} {answer logs} {firstReport nextReport : IO.Error → IO Unit}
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
  refine ⟨r, c, th.weaken (fun _ _ => trivial), all, observed, row, v, w, x, y, inventory, attr, read, ?_⟩
  intro base calls prior h registered reflected origin
  have exactRow := attr.2.2 base calls _ registered reflected origin; rw [exactRow] at read
  refine ⟨exactRow, fun writer reader cut nix echo j k called roundtrip writes reads => ?_⟩
  obtain ⟨receipt, history, m, pub, result, current, rd, fresh, comp, cd⟩ :=
    advertised_commit called worker dynamic read publication advertised roundtrip writes reads
  exact ⟨receipt, history, m, pub, result, current, rd, fresh, comp, cd, trivial⟩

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
  obtain ⟨_, _, parsed, accepted⟩ := submit_registered_iff.mp submitted
  rw [decoded] at parsed; cases parsed
  obtain ⟨canonical, _, answer, logs, reply, rendered⟩ := (historical_ok_iff sameId).mp returned
  have flag := ((Http.Observation.run_iff _).mp reply).2
  simp only [Option.all_some, beq_iff_eq] at flag; subst logs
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
  obtain ⟨accepted, canonical, answer, reply, rendered⟩ :=
    http_historical_ok decoded submitted sameId returned
  obtain ⟨project, name, era, number, _⟩ := answer.property
  obtain ⟨r, all, observed, v, w, th, inventory, pairs⟩ :=
    history_inventory start uses accepted covered serving opened page route direct unreserved worker reply
  refine ⟨canonical, answer.val, project, name, era, number, rendered, r, th, all, observed, v, w,
    inventory, (by have sizes := pairs.length_eq; simp only [Array.length_toList] at sizes; exact sizes), ?_⟩
  intro i build index
  obtain ⟨row, slot, queried⟩ := position pairs index
  refine ⟨row, ⟨slot, queried, fun _ _ _ => prior_eq queried⟩, ?_⟩
  intro info path publication advertised
  obtain ⟨x, y, called⟩ := queried.called advertised
  obtain ⟨store, pub, result, live, bytes, hp⟩ := published worker dynamic called publication advertised
  have hp' := hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, obs, _, roots, _⟩ := hp'
  obtain ⟨registry, tag, _, _, targets, dir, _, _, _, _, captured⟩ := observe_exact obs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verified, final, same⟩ := capture_calls captured
  refine ⟨x, y, store, pub, result, live, bytes, called, hp, registry, tag, _, _, _, _, _,
    targets, dir, verified, final, same, ?_⟩
  intro receiver registered trusted
  have coherent := Store.PublicationRefinement.Joint.verified_rows (receiver := receiver) same registered trusted
  simpa only [roots, Array.mem_singleton, Set.ofPred_eq_eq_singleton] using live.retained.usable coherent

/-- Fixed-profile counterpart to a receiving observation. The historical
GET can report a configured path using the terminal assignment and its
exact grant receipt. Interpreting those reads at one cut excludes a
pending dispatch there and preserves replay across every extension. -/
public theorem historical_fixed {store : ReservedStore} {segment : String} {t a b c : World}
    {body : ByteArray} {payload : Json}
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
    (direct : RemoteService.scheduled service = none)
    (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (statusOnly : Pool.store pool = .inl store) (fixed : (Pool.config pool).dynamicScope = none)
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
              build.publication = none ∧
              (build.status ≠ .succeeded → build.outputPath = none ∧ build.worker = none) ∧
              ∀ path, build.outputPath = some path →
                ∃ assignment descriptor x d e y,
                  RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
                  FixedDisplay pool store row.1 row.2 build path x y assignment descriptor d e ∧
                  ∀ cut later : LedgerRead,
                    (∀ entry, store.authority row.2 d = .ok entry e → cut.authority row.2 = entry) →
                    (∀ reply, store.lookupGrantReceipt row.2 0 ⟨0, none, descriptor⟩ e = .ok reply y →
                      cut.lookupGrantReceipt row.2 0 ⟨0, none, descriptor⟩ = reply) →
                    Relation.ReflTransGen GrantRecovery.State.Step cut later →
                    cut.pendingDispatch row.2 = none ∧
                    later.grant row.2 0 ⟨0, none, descriptor⟩ = (.recorded (.granted assignment), later) := by
  obtain ⟨accepted, canonical, answer, reply, rendered⟩ :=
    http_historical_ok decoded submitted sameId returned
  obtain ⟨project, name, era, number, _⟩ := answer.property
  obtain ⟨r, all, observed, v, w, th, inventory, pairs⟩ :=
    history_inventory start uses accepted covered serving opened page route direct unreserved worker reply
  refine ⟨canonical, answer.val, project, name, era, number, rendered, r, th, all, observed, v, w,
    inventory, (by have sizes := pairs.length_eq; simp only [Array.length_toList] at sizes; exact sizes), ?_⟩
  intro i build index
  obtain ⟨row, slot, queried⟩ := position pairs index
  obtain ⟨x, y, raw, withheld, called, same⟩ := queried.inspected
  obtain ⟨absent, unlabelled, pathResult⟩ := fixed_path worker statusOnly fixed called
  simp only [NativeFamily.display, absent] at same; subst raw
  refine ⟨row, ⟨slot, queried, fun _ _ _ => prior_eq queried⟩, absent, ?_, ?_⟩
  · intro other
    cases found : build.outputPath with
    | none => exact ⟨rfl, unlabelled found⟩
    | some path => obtain ⟨_, _, _, _, status, _⟩ := pathResult path found; exact (other status).elim
  intro path shownPath
  obtain ⟨assignment, descriptor, d, e, fd⟩ := pathResult path shownPath
  refine ⟨assignment, descriptor, x, d, e, y, called, fd, ?_⟩
  intro cut later authority receipt steps
  obtain ⟨_, _, _, _, _, _, terminal, comparison, _⟩ := fd
  have closed := authority _ terminal
  have kept := GrantRecovery.State.lookupGrantReceipt_survives_steps steps _ _ _ (receipt _ comparison)
  refine ⟨?_, later.lookupGrantReceipt_agrees_with_replay _ _ _ kept⟩
  cases current : cut.pendingDispatch row.2 with
  | none => rfl
  | some dispatch => have pending := cut.pending_dispatch_authority _ current; rw [closed] at pending; contradiction

/-- Both handlers come from the same configured service. A separate
listener suppresses reconciliation, but uses the same registration path. -/
public theorem opened_routes {config : Config} {remote : RemoteConfig} {o : World}
    (opened : openRemoteService config remote o = .ok front s) :
    ∃ service z wake, Hydra.Web.Jobsets.openDirect config remote o = .ok service z ∧
      @Jobset.Service.trigger front = (RemoteService.durable service).trigger wake ∧
      front.run = (RemoteService.durable service).readHistory
        (RemoteService.targets service) (RemoteService.readRun service) := by
  apply Triple.of_ok opened
  unfold openRemoteService RemoteService.withGateway RemoteConfig.withGateway
  set_option experimental.vcgen true in vcgen <;> simp_all [EIO.pure_ok_iff]
  · subst_vars; exact ⟨⟨fun _ => pure false, rfl⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := ‹_ = _ ∧ _ = _›
    exact ⟨⟨fun run => RemoteService.reconcile service run, rfl⟩, rfl⟩
  · subst_vars; exact ⟨⟨fun _ => pure false, rfl⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := ‹_ = _ ∧ _ = _›
    exact ⟨⟨fun run => RemoteService.reconcile service run, rfl⟩, rfl⟩

/-- On one open gateway, sequence a decoded trigger, any successful intervening
work and the historical GET callback. A successful response encodes the checked
session reply. At each advertised position, a protected page and the dynamic
worker route identify a capture for that row of the original attempt.
The session trace describes the protocol. Physical delivery remains separate. -/
public theorem opened_publication {config : Config} {remote : RemoteConfig}
    {o a : World} {between : IO Unit} {segment : String} {body bytes : ByteArray}
    {req : Std.Http.Request Std.Http.Body.Stream} {uri : Std.Http.URI.Path}
    {query : Option Std.Http.URI.Query} {ctx : Std.CancellationContext}
    (opened : openRemoteService config remote o = .ok front s)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : (do let reply ← Http.Trigger.submit front p n body; between; pure reply : IO _) s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) a)
    (target : req.line.uri = .originForm uri query) (method : req.line.method = .get)
    (parts : uri.segments.mapM Std.Http.URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (response : ∃ response u, handleRequest front req ctx a = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ bodyData response.body = bytes) :
    toString id = segment ∧ ∃ service z answer c,
      Hydra.Web.Jobsets.openDirect config remote o = .ok service z ∧
      Http.dispatch front (.run p n epoch id) a =
        .ok (.observed (some (answer, front.logsEnabled))) c ∧
      bytes = (if front.logsEnabled then (toJson answer.val).setObjVal! "logsEnabled" true
        else toJson answer.val).compress.toUTF8 ∧
      (∀ old, ∃ final,
        let cmd := Jobset.Command.run p n epoch id
        (endpointLts (dispatched front a)).MTr (Hydra.Protocol.JobsetGateway.initial cmd old)
          [.com .caller .gateway (Hydra.Protocol.JobsetGateway.Value.command cmd),
           .com .gateway .caller (Hydra.Protocol.JobsetGateway.Value.result cmd (.observed (some (answer, front.logsEnabled))))] final) ∧
      ∀ (reg : Port) (issued : Issued) (before : Log) (view : View) (b : World)
        (pool : NativeWorker.Pool) (scope : DynamicScope),
        (RemoteService.durable service).Uses reg →
        Protects before (RemoteService.durable service) reg p n token force replayed s →
        Serves issued before (scopeBytes (p, n)) view →
        reg.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
          .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b →
        RemoteService.scheduled service = none →
        Stores.reservedPublication (RemoteService.stores service) = none →
        Stores.worker (RemoteService.stores service) = some pool.observer →
        (Pool.config pool).dynamicScope = some scope →
        ∀ (i : Nat) (build : Build) (info : Jobset.Publication) (path : String),
          answer.val.run.builds[i]? = some build →
          build.publication = some info → build.outputPath = some path →
          ∃ (r : Matched (p, n) token force),
            TriggerHistory (RemoteService.durable service) reg (fun _ => pure false) p n token
              epoch force replayed id s b c (RemoteService.readRun service) r answer.val (fun _ => True) ∧
            ∃ all observed v w row x y,
              (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
              AttributedRow service observed all r.val i build row ∧
              RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
              ∃ store pub result live bytes,
                PublishedRead pool scope row.1 row.2 build info path x y store pub result live bytes := by
  obtain ⟨service, z, wake, configured, start, route⟩ := opened_routes opened
  obtain ⟨_, _, posted, rest⟩ := EIO.bind_ok submitted
  obtain ⟨_, _, _, done⟩ := EIO.bind_ok rest
  obtain ⟨hEq, _⟩ := EIO.pure_ok done; cases hEq
  obtain ⟨_, _, parsedBody, accepted⟩ := submit_registered_iff.mp posted
  rw [decoded] at parsedBody; cases parsedBody
  obtain ⟨canonical, _, answer, c, returned, _, rendered⟩ :=
    (historical_body_iff front ctx a target method parts parsed bytes).mp response
  refine ⟨canonical, service, z, answer, c, configured, returned, rendered, ?_, ?_⟩
  · intro old
    exact (exchange_trace (dispatched front a) (.run p n epoch id) old _ ⟨c, returned⟩).imp fun _ h => h.1
  intro reg issued before view b pool scope uses covered serving page direct unreserved worker dynamic
    i build info path index publication advertised
  obtain ⟨r, th, all, observed, row, v, w, x, y, inventory, attr, read, pubRead⟩ :=
    trigger_retained start uses accepted covered serving uses page route direct unreserved worker
      dynamic returned index publication advertised
  exact ⟨r, th.weaken (fun _ _ => trivial), all, observed, v, w, row, x, y, inventory, attr, read, pubRead⟩

private theorem easync_lift_eq {α : Type} (x : IO α) (ctx : Std.CancellationContext) (s : World) :
    ((liftM (EAsync.lift x) : ContextAsync α) ctx s).val.get = (x.toBaseIO s).val ∧
    ((liftM (EAsync.lift x) : ContextAsync α) ctx s).state = (x.toBaseIO s).state := by
  have hdef : (liftM (EAsync.lift x) : ContextAsync α) ctx s = EAsync.lift x s := rfl
  rw [hdef, Hydra.Web.Http.AsyncBridge.lift_easync_eq, Hydra.Web.Http.AsyncBridge.maybeTask_pure_get]
  exact ⟨rfl, rfl⟩

/-- Follow the ordinary POST continuation across intervening work to a
historical GET, possibly served by a replacement. A protected page fixes
the original registration. For each advertised row, inventory reflection
and the worker and gateway projections identify the committed artifact
in the receiving capture. The response bytes are those of the handler.
Stream scheduling, delivery and later retention remain separate. -/
public theorem browser_commit {segment : String} {a b : World} {body bytes : ByteArray}
    {between : IO Unit} {req : Std.Http.Request Std.Http.Body.Stream} {uri : Std.Http.URI.Path}
    {query : Option Std.Http.URI.Query} {post get : Std.CancellationContext}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s).val.get =
      .ok (Http.Trigger.reply (.registered id replayed)))
    (continued : between ((liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s).state =
      .ok () a)
    (covered : Protects before initial old p n token false replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none) (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer) (dynamic : (Pool.config pool).dynamicScope = some scope)
    (target : req.line.uri = .originForm uri query) (method : req.line.method = .get)
    (parts : uri.segments.mapM Std.Http.URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (response : ∃ response u, handleRequest front req get a = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ bodyData response.body = bytes) :
    toString id = segment ∧ ∃ (r : Matched (p, n) token false) (detail : Jobset.RunDetail), ∃ c all observed v w,
      TriggerHistory initial old wake p n token epoch false replayed id s b c
        (RemoteService.readRun service) r detail (fun state => between state = .ok () a) ∧
      front.run p n epoch id a = .ok (some detail) c ∧
      bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
        else toJson detail).compress.toUTF8 ∧
      (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
      ∀ (i : Nat) (build : Build) (info : Jobset.Publication) (path : String),
        detail.run.builds[i]? = some build → build.publication = some info →
        build.outputPath = some path →
        ∃ row x y, AttributedRow service observed all r.val i build row ∧
          RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
          ∀ base calls (prior : SelectedIntent) (h : NativeResult.Dispatch),
            Registered base calls (prior, h.key) →
            Reflects (ReportMaterialization.Runtime.history base calls) all →
            prior.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ →
            row = (prior, h.key) ∧
            CommitClaim pool prior build path h x y (fun {_ _} receipt live =>
              ∀ receiver : DestinationObservation Artifact String,
                Coherent live.retained.observation.table receiver.references receiver.resolve receiver.accepted →
                AddressedClosure.usable receiver.references receiver.resolve receiver.accepted
                  {receipt.result.artifact}) := by
  have ⟨hVal, hState⟩ := easync_lift_eq (Http.Trigger.submit first p n body) post s
  rw [hVal] at taken; rw [hState] at continued
  have ⟨aSub, submitted⟩ : ∃ aSub, Http.Trigger.submit first p n body s =
      .ok (Http.Trigger.reply (.registered id replayed)) aSub := by
    cases h : Http.Trigger.submit first p n body s with
    | error => rw [EIO.toBaseIO_eq_error.mpr h] at taken; cases taken
    | ok val aSub => rw [EIO.toBaseIO_eq_ok.mpr h] at taken; cases taken; exact ⟨aSub, rfl⟩
  rw [EIO.toBaseIO_eq_ok.mpr submitted] at continued; dsimp only at continued
  obtain ⟨_, _, parsedPost, accepted⟩ := submit_registered_iff.mp submitted
  rw [decoded] at parsedPost; cases parsedPost
  obtain ⟨canonical, _, answer, c, reply, served, rendered⟩ :=
    (historical_body_iff front get a target method parts parsed bytes).mp response
  obtain ⟨r, all, observed, v, w, th, inventory, pairs⟩ :=
    history_inventory start uses accepted covered serving opened page route direct unreserved worker reply
  refine ⟨canonical, r, answer.val, c, all, observed, v, w,
    th.weaken (fun state h => h ▸ continued), served, rendered, inventory, ?_⟩
  intro i build info path index publication advertised
  obtain ⟨row, slot, queried⟩ := position pairs index
  obtain ⟨x, y, called⟩ := queried.called advertised
  refine ⟨row, x, y, ⟨slot, queried, fun _ _ _ => prior_eq queried⟩, called, ?_⟩
  intro base calls prior h registered reflected origin
  have exactRow := prior_eq queried registered reflected origin
  rw [exactRow] at called
  refine ⟨exactRow, fun writer reader cut nix echo j k committed roundtrip writes reads => ?_⟩
  obtain ⟨receipt, history, m, pub, result, live, rd, fresh, closed, cd⟩ :=
    advertised_commit committed worker dynamic called publication advertised roundtrip writes reads
  refine ⟨receipt, history, m, pub, result, live, rd, fresh, closed, cd, fun receiver coherent => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, roots, _⟩ := cd
  simpa only [roots, Array.mem_singleton, Set.ofPred_eq_eq_singleton] using live.retained.usable coherent

/-- From a protected registration (including a replay) to the UTF-8 body
prepared for an HTTP/1 history head. A replacement can use another provider.
The serving cut and observed registry call are required independently of the
successful HTTP status and the run number in the trigger result. -/
public theorem protected_history_body {replacement : DurableService} {jobs reader}
    {t a b : World} {body bytes : ByteArray} {chunks : List ByteArray}
    {req : Std.Http.Request Std.Http.Body.Stream} {ctx : Std.CancellationContext}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit first p n body s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t)
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : replacement.Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = replacement.readHistory jobs reader)
    (checked : Http.Observation.Ingress.historyHead chunks p n epoch id = some req.line)
    (returned : ∃ response u, handleRequest front req ctx a =
      ⟨.pure (.ok response), u⟩ ∧ response.line.status = .ok ∧ bodyData response.body = bytes) :
    ∃ (detail : Jobset.RunDetail) (r : Matched (p, n) token force) (c : World),
      TriggerHistory initial old wake p n token epoch force replayed id s b c reader r detail (· = t) ∧
      replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok #[r.val] b ∧
      front.run p n epoch id a = .ok (some detail) c ∧ detail.run.id = id ∧
      bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
        else toJson detail).compress.toUTF8 := by
  obtain ⟨_, _, parsed, accepted⟩ := submit_registered_iff.mp submitted
  rw [decoded] at parsed; cases parsed
  obtain ⟨answer, c, reply, read, rendered, _⟩ :=
    (Http.Observation.Ingress.history_body checked front ctx a bytes).2.mp returned
  obtain ⟨r, run, u, shown, _, saved, matched, wakeState, invocation, _, singleton, era,
    _, reading, detail⟩ := trigger_history start uses accepted covered serving opened page route reply
  exact ⟨answer.val, r, c, ⟨run, u, shown, saved, matched, wakeState, invocation, era,
    reading, detail⟩, singleton, read, answer.property.2.2.2.1, rendered⟩

end CallerSection

/-- Project just the handler's initial read. A concurrent positive guard
with an earlier pending read need not satisfy this premise. -/
public def RetryProjection (cut : Ledger) (reader : Reader) (key : Key) (a : World) : Prop :=
  ∀ answer u, reader key a = .ok answer u →
    ∃ after : Ledger, Relation.ReflTransGen Step cut after ∧ after.read key = answer

private theorem session_read {h : NativeResult.Dispatch} {cut : Ledger} {bytes : ByteArray}
    (session : completed cut h.key = some (.completed h (.succeeded bytes))) :
    cut.read h.key = .terminal (.succeeded bytes) := by
  unfold ExecutionAuthority.CompletionHistory.completed at session
  split at session
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at session
    obtain ⟨op, _, record, _, session⟩ := session
    split at session
    · simp only [Option.bind_eq_some_iff] at session
      obtain ⟨_, _, eq⟩ := session
      injection Option.some.inj eq with _ same
      rwa [← same]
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
  have terminal : ∀ answer u, reader h.key a = .ok answer u →
      answer = .terminal (.succeeded bytes) := by
    intro answer u read
    obtain ⟨_, steps, seen⟩ := retry answer u read
    exact seen.symm.trans (retained steps (session_read session))
  rcases branch with ⟨already, read, decoded⟩ | ⟨_, _, read, eligible, _⟩
  · cases terminal _ _ read; exact ⟨already, receipt, rfl, same, read, decoded⟩
  · rw [terminal _ _ read] at eligible
    rcases eligible with bad | bad | bad <;> cases bad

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
public theorem advertised_replay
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
  obtain ⟨already, receipt, rfl, same, terminal, checkedReceipt⟩ :=
    recovered_completion session called positive retry
  obtain ⟨pub, result, current, cd⟩ := commit_display_of_published worker dynamic read publication
    advertised reads same (session_read session) checkedReceipt
  exact ⟨already, receipt, pub, result, current, rfl, terminal, checkedReceipt, cd⟩

section CallerSection

variable {first front : Jobset.Service} {old current : Port} {initial : DurableService}
  {wake : DurableReceipt → BaseIO Bool} {p n token epoch : String} {force replayed : Bool}
  {id : Nat} {issued : Issued} {before : Log} {view : View}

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
  refine ⟨r, c, th, all, observed, row, v, w, x, y, inventory, attr, read, ?_⟩
  intro base calls prior h registered reflected origin
  have exactRow := (agreed base calls prior h registered reflected origin).1; rw [exactRow] at read
  exact ⟨exactRow, fun writer reader cut nix echo j k status bytes session called positive retry reads =>
    advertised_replay session called positive retry worker dynamic read publication advertised reads⟩

end CallerSection

private theorem terminal_replay {ledger : Ledger} {h : NativeResult.Dispatch}
    {receipt : NativeResult.Receipt h} (writer : Native) (nix : System.FilePath) (a : World)
    (stored : ledger.read h.key = .terminal (.succeeded receipt.encode))
    (decoded : NativeResult.read h receipt.encode = some receipt) :
    InterpretedCompletion writer (fun k => pure (ledger.read k)) nix h receipt.result.evidence
      .alreadyCommitted a a := by
  simp only [InterpretedCompletion, interpret]; rw [map_eq_pure_bind]; refine Triple.ok_of ?_
  unfold completeEvidenced; dsimp only; rw [stored]
  set_option experimental.vcgen true in vcgen <;> simp_all

/-- With unconstrained decision bytes, the successor can record the
original handle's very receipt. The terminal reader replays it even
though the original guard is now stale. The two authority assignments
differ, so this does not give a successful gateway check. -/
public theorem stale_replay (writer : Native) (nix : System.FilePath) (a : World) (descriptor : String) :
    let key : Key := ⟨5, 1⟩
    let h : NativeResult.Dispatch := ⟨key, ⟨13, 2, 0, descriptor⟩⟩
    ∀ receipt : NativeResult.Receipt h, NativeResult.read h receipt.encode = some receipt →
    let request : GrantRecovery.Request UInt64 String := ⟨2, none, descriptor⟩
    let initial := (((Evidenced.State.empty : Ledger).reserve key).grant key 13 request).2
    let decision := Evidenced.Decision.succeeded receipt.encode
    let original := (initial.resolve key 2 0 decision).2
    let successor := (initial.grant key 14 ⟨2, some 0, descriptor⟩).2
    let later := (successor.resolve key 2 1 decision).2
    let replays := fun state : Ledger =>
      InterpretedCompletion writer (fun k => pure (state.read k)) nix h receipt.result.evidence
        .alreadyCommitted a a
    replays original ∧ replays later ∧
      original.authority.lookupGrantReceipt key 13 request =
        later.authority.lookupGrantReceipt key 13 request ∧
      (original.resolve key 2 0 decision).1 = .alreadyCommitted ∧
      (later.resolve key 2 0 decision).1 = .stale ∧
      completed original key = some (.completed h decision) ∧
      completed later key = some (.completed ⟨key, ⟨14, 2, 1, descriptor⟩⟩ decision) := by
  intro key h receipt decoded request initial decision original successor later replays
  refine ⟨terminal_replay writer nix a rfl decoded, terminal_replay writer nix a rfl decoded, rfl, ?_, rfl, rfl, rfl⟩
  rw [original.resolve_replay key 2 0 decision rfl rfl]

end Hydra.Web.Jobsets.NativeAttribution


/-! Interpret a published historical row under a policy allowing reuse.
The accepted request comes from the realization registry. The recipient's
current observation and the worker's terminal reference remain separate. -/

namespace Hydra.Web.Jobsets.NativeAttribution.Reuse

open Hydra.Controller Hydra.Completion Hydra.Agent Hydra.RequestResolution
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.RealizationInventory (Reflects Registered)
open Hydra.Jobset (Build)
open Hydra.Web.Jobsets (Stores RemoteService)
open NativeWorker NativePublication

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
      LaunchDescriptor.decode h.dispatch.descriptor = .ok (.exact expected) ∧
      expected.profile = scope.key ∧ expected.storeDir = some storeDir ∧
      expected.originStore = some scope.originStore ∧ expected.targetStore = some scope.targetStore ∧
      result.derivationPath = evidence.derivationPath ∧
      result.outputName = request.intent.origin.selection ∧
      Evaluator.Outputs.agrees evidence.outputs request.intent.origin.selection result.path = true
  establishesFailure _ _ _ := False

/-- For the same evidence, a proposal fixes the whole key and reference.
Neither an identical output nor the input timestamp supplies a start. -/
public theorem necessary {scope dir target} {req : Request Unit SelectedIntent Nat}
    {seen : Evidence} {input : Nat} {bytes : ByteArray} {decision}
    (accepted : req.propose (policy scope dir target) (seen.attempt input) (.success bytes) =
      some decision) :
    req.key = seen.result.handle.key ∧ bytes = seen.result.receipt.encode ∧
    req.intent = seen.selected ∧ req.inputNotBefore = none ∧ req.startNotBefore = none := by
  obtain ⟨⟨key, fresh, checks⟩, _⟩ := (Request.propose_eq_some_iff _ _ _ _ _).mp accepted
  obtain ⟨noInput, selected, _, _, _, decoded, _⟩ := checks
  refine ⟨key.symm, (Grpc.Completion.read_encode decoded).symm, selected, noInput, ?_⟩
  cases h : req.startNotBefore with
  | none => rfl
  | some cutoff => obtain ⟨_, impossible, _⟩ := fresh.2 cutoff h; cases impossible

/-- Apply the policy at a position supplied by `historical_publication`.
Inventory reflection identifies the registered request. Assume only that
exact descriptors used on this route round trip. The policy can propose
precisely the observed terminal reference for that key, without either
freshness bound. It does not establish when a worker started. -/
public theorem historical_proposal {service : RemoteService} {pool : Pool} {scope : DynamicScope}
    {observed : Option RunObservation} {all : Array (SelectedIntent × Key)}
    {receipt : DurableReceipt} {row prior : SelectedIntent × Key} {base calls}
    {build : Build} {info : Jobset.Publication} {path : String}
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (queried : ReadRow service observed all receipt row build)
    (registered : Registered base calls prior)
    (reflected : Reflects (ReportMaterialization.Runtime.history base calls) all)
    (origin : prior.1.origin = ⟨receipt.attempt, build.selection.name, build.selection.output⟩)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (codec : ∀ (expected : LaunchDescriptor.Expected) descriptor,
      expected.profile = scope.key → expected.storeDir = some (Pool.tools pool).storeDir.toString →
      expected.originStore = some scope.originStore → expected.targetStore = some scope.targetStore →
      LaunchDescriptor.encode expected = .ok descriptor →
      LaunchDescriptor.decode descriptor = .ok (.exact expected)) :
    row = prior ∧ ∃ store pub result live bytes s t u v,
      Pool.store pool = .inr store ∧ Pool.publication pool = some pub ∧
      store.read prior.2 s = .ok (.terminal (.succeeded bytes)) t ∧
      NativePublication.observe (Publication.journal pub) (Publication.destination pub) result u =
        .ok (some live) v ∧
      live.captured (Publication.journal pub) u v ∧
      result.handle.key = prior.2 ∧ result.receipt.encode = bytes ∧
      result.receipt.result.path = path ∧
      live.retained.observation.roots = #[result.receipt.result.artifact] ∧
      ∀ input key selected reference inputCut startCut,
        let request : Request Unit SelectedIntent Nat := ⟨key, (), selected, inputCut, startCut⟩
        let seen : Evidence := ⟨prior.1, result, Publication.destination pub, live⟩
        request.propose (policy scope (Pool.tools pool).storeDir.toString (Publication.destination pub))
            (seen.attempt input) (.success reference) = some (.succeeded reference) ↔
          key = prior.2 ∧ selected = prior.1 ∧ reference = bytes ∧ inputCut = none ∧ startCut = none := by
  have same := prior_eq queried registered reflected origin; subst row
  obtain ⟨a, b, read⟩ := queried.called advertised
  obtain ⟨store, pub, result, live, bytes, evidence, assignment, expected, _, s, t, u,
    decoded, owner, configured, _, terminal, _, captured, _, roots, handle, valid, _, _, _, drv, _,
    pathEq, encoded, _, _, profile, dir, source, target, _, agrees⟩ :=
    published worker dynamic read publication advertised
  have descriptor := codec _ _ profile dir source target encoded
  obtain ⟨sameDrv, output, agreesPath⟩ := agrees descriptor
  have keyEq : result.handle.key = prior.2 := congrArg (·.key) handle
  have canonical := Grpc.Completion.read_encode valid
  refine ⟨rfl, store, pub, result, live, bytes, s, t, u, b, owner, configured, terminal,
    captured, observe_exact captured, keyEq, canonical, pathEq.symm, roots, ?_⟩
  intro input key selected reference inputCut startCut request seen
  constructor
  · intro ok
    obtain ⟨key', ref, intent, cut, start⟩ := necessary ok
    exact ⟨key'.trans keyEq, intent, ref.trans canonical, cut, start⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    apply (Request.propose_eq_some_iff _ _ _ _ _).mpr
    refine ⟨⟨keyEq, ⟨by simp [request], by simp [request]⟩, rfl, rfl, rfl, rfl, rfl, valid, rfl, roots,
      evidence, expected, a, _, decoded, descriptor, profile, dir, source, target, sameDrv.trans drv,
      output, by rw [pathEq] at agreesPath; exact agreesPath⟩, rfl⟩

end Hydra.Web.Jobsets.NativeAttribution.Reuse
