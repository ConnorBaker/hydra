module

public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
public import HydraWebGatewayLaws.Http.Endpoint
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Completion
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Retained
import all HydraJobsetLaws.Protocol.JobsetGateway.Handler
import all HydraWeb.Jobsets.NativeFamily
import all HydraWeb.Jobsets.Remote.Gateway
import all HydraWeb.Jobsets.NativeWorker
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraSystemLaws.Web.Jobsets.NativeAttribution.Retained
import all Std.Async.Basic
import all Std.Http.Data.Body.Full
public import HydraFoundationProof.WP

/-! A registered trigger and one historical caller observation, after
request decoding and before rendering. The registration history and the
completion history each need their own adapter correspondence. -/


namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller Hydra.Completion
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.RealizationInventory (Reflects Registered)
open Hydra.Agent
open Hydra.Jobset (Build)
open NativeWorker NativePublication
open DurableService
open Hydra.Web.Http.ReadRecovery
open Hydra.Web.Http.Observation (callerTraces_eq)
open Hydra.Protocol.JobsetGateway (callerTraces replies)
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Agent.Grpc (InterpretedCompletion)
open Hydra.WP Std.WP

local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Evaluator.Journal.Attempt → Prop

variable {service : RemoteService} {pool : NativeWorker.Pool} {scope : DynamicScope}
  {build : Build} {i : Nat} {info : Jobset.Publication} {path : String} {s : World}

local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle (Evidenced.Decision ByteArray)
local notation "Reader" => Key → IO (Evidenced.Observation ByteArray)

private structure RetainedWitness (first front : Jobset.Service) (old : Port)
    (initial : DurableService) (p n token epoch : String) (force replayed : Bool) (id : Nat)
    (s b c : World) (answer : Jobset.RunDetail) (service : RemoteService)
    (pool : NativeWorker.Pool) (i : Nat) (build : Build) (info : Jobset.Publication)
    (path : String) where
  r : Matched (p, n) token force
  run : Raw
  u : World
  shown : Displayed r.val
  saved : initial.Recorded old (p, n) token force replayed run s u
  decoded : Decodes (p, n) token run r.val
  number : r.val.attempt.invocation.toNat = id
  era : r.val.binding.producer.historyEpoch = some epoch
  reading : Hydra.Web.Jobsets.RemoteService.readRun service r.val b = .ok shown c
  detail : answer = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩
  all : Array (SelectedIntent × Key)
  observed : Option RunObservation
  row : SelectedIntent × Key
  v : World
  w : World
  x : World
  y : World
  inventory : (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe v = .ok all w
  index : (all.filter (·.1.origin.attempt == r.val.attempt))[i]? = some row
  queried : ReadRow service observed all r.val row build
  agreed : ∀ start calls prior, Registered start calls prior →
    Reflects (ReportMaterialization.Runtime.history start calls) all →
    prior.1.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ → row = prior
  read : RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y
  pub : NativeWorker.Publication
  result : Completed
  live : Current (NativeWorker.Publication.destination pub) result
  g : World
  openedPub : NativeWorker.Pool.publication pool = some pub
  handleKey : result.handle.key = row.2
  active : NativePublication.observe (NativeWorker.Publication.journal pub)
    (NativeWorker.Publication.destination pub) result g = .ok (some live) y
  captured : live.captured (NativeWorker.Publication.journal pub) g y
  roots : live.retained.observation.roots = #[result.receipt.result.artifact]
  label : info = ⟨(NativeWorker.Publication.destination pub).name, true, none⟩
  status : build.status = .succeeded
  agree : path = result.receipt.result.path

private theorem retained_witness {first front : Jobset.Service} {old current : Port}
    {initial : DurableService} {wake} {p n token epoch : String}
    {force replayed : Bool} {id : Nat} {a b c : World} {answer logs}
    {issued : Issued} {before : Log} {view : View} {t : World}
    (start : @Jobset.Service.trigger first = initial.trigger wake)
    (uses : initial.Uses old)
    (triggered : Http.dispatch first (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory
      (RemoteService.targets service) (Hydra.Web.Jobsets.RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none)
    (unreserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = some scope)
    (returned : Http.dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, logs))) c)
    (atIndex : answer.val.run.builds[i]? = some build)
    (publication : build.publication = some info)
    (advertised : build.outputPath = some path) :
    Nonempty (RetainedWitness first front old initial p n token epoch force replayed id
      s b c answer.val service pool i build info path) := by
  obtain ⟨r, run, u, shown, saved, decoded, _, number, era, reading, detail, all, observed, row,
    v, w, x, y, inventory, index, queried, agreed, read, _, _, pub, result, live, _, _, _, _, _, _,
    g, _, _, destination, _, _, _, handle, _, active, captured, roots, label, status, _, _, agree, _⟩ :=
    trigger_retained start uses triggered covered serving opened page route direct unreserved worker
      dynamic returned atIndex publication advertised
  exact ⟨⟨r, run, u, shown, saved, decoded, number, era, reading, detail, all, observed, row,
    v, w, x, y, inventory, index, queried, agreed, read, pub, result, live, g, destination,
    congrArg (·.key) handle, active, captured, roots, label, status, agree⟩⟩

private structure HistoryWitness (initial replacement : DurableService) (old : Port)
    (wake : DurableReceipt → BaseIO Bool) (jobs : Array Jobset)
    (p n token epoch : String) (force replayed : Bool) (id : Nat)
    (s t a b c : World) (answer : Jobset.RunDetail)
    (reader : (r : DurableReceipt) → IO (Displayed r)) where
  r : Matched (p, n) token force
  run : Raw
  u : World
  shown : Displayed r.val
  saved : initial.Recorded old (p, n) token force replayed run s u
  matched : Decodes (p, n) token run r.val
  wakeState : (wake r.val u).state = t
  invocation : r.val.attempt.invocation.toNat = id
  era : r.val.binding.producer.historyEpoch = some epoch
  singleton : replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok #[r.val] b
  frontRun : replacement.readHistory jobs reader p n epoch id a = .ok (some answer) c
  read : reader r.val b = .ok shown c
  detail : answer = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩

private theorem history_witness {first front : Jobset.Service} {old current : Port}
    {initial replacement : DurableService} {wake jobs reader} {p n token epoch : String}
    {force replayed : Bool} {id : Nat} {t a b c : World} {answer logs}
    {issued : Issued} {before : Log} {view : View}
    (start : @Jobset.Service.trigger first = initial.trigger wake)
    (uses : initial.Uses old)
    (accepted : Http.dispatch first (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : replacement.Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = replacement.readHistory jobs reader)
    (reply : Http.dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, logs))) c) :
    Nonempty (HistoryWitness initial replacement old wake jobs p n token epoch force replayed id s t a b c answer.val reader) := by
  obtain ⟨r, run, u, shown, _, saved, matched, wakeState, invocation, _, singleton, original,
    frontRun, reading, detail⟩ := trigger_history start uses accepted covered serving opened page route reply
  exact ⟨⟨r, run, u, shown, saved, matched, wakeState, invocation, original, singleton,
    frontRun, reading, detail⟩⟩

/-- Follow the registered invocation into the caller's indexed build.
If the inventory reflects a registration of that origin, the worker
completion for its key determines the receipt and the receiving root.
Only the completion projections order ledger transitions. The two
caller observations can use different services and initial IO states. -/
public theorem caller_commit {first front : Jobset.Service} {old current : Port}
    {initial : DurableService} {wake} {p n token epoch : String}
    {force replayed : Bool} {id : Nat} {a b : World} {answer logs}
    {issued : Issued} {before : Log} {view : View}
    {firstReport nextReport : IO.Error → IO Unit}
    (start : @Jobset.Service.trigger first = initial.trigger wake)
    (uses : initial.Uses old)
    (triggered : [.request, .response (.observed (.registered id replayed))] ∈
      callerTraces (replies first firstReport s) (.trigger p n force (some token)))
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory
      (RemoteService.targets service) (Hydra.Web.Jobsets.RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none)
    (unreserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = some scope)
    (returned : [.request, .response (.observed (some (answer, logs)))] ∈
      callerTraces (replies front nextReport a) (.run p n epoch id))
    (atIndex : answer.val.run.builds[i]? = some build)
    (publication : build.publication = some info)
    (advertised : build.outputPath = some path) :
    ∃ (r : Matched (p, n) token force) (run : Raw) (u c : World) (shown : Displayed r.val),
      initial.Recorded old (p, n) token force replayed run s u ∧
      Decodes (p, n) token run r.val ∧
      r.val.attempt.invocation.toNat = id ∧ r.val.binding.producer.historyEpoch = some epoch ∧
      Hydra.Web.Jobsets.RemoteService.readRun service r.val b = .ok shown c ∧
      answer.val = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩ ∧
      ∃ all observed row v w x y,
        (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
        (all.filter (·.1.origin.attempt == r.val.attempt))[i]? = some row ∧
        ReadRow service observed all r.val row build ∧
        RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
        ∀ base calls (prior : SelectedIntent) (h : NativeResult.Dispatch),
          Registered base calls (prior, h.key) →
          Reflects (ReportMaterialization.Runtime.history base calls) all →
          prior.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ →
          row = (prior, h.key) ∧
          ∀ (writer : Native) (reader : Reader) (cut : Ledger) (nix : System.FilePath)
            (echo : Control.Evidence) (j k : World),
            InterpretedCompletion writer reader nix h echo .committed j k →
            (∀ receipt history m, reader h.key j = .ok history m →
              Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed m k →
              NativeResult.read h receipt.encode = some receipt) →
            WriterProjection cut writer reader nix h echo j k →
            GatewayProjection cut pool prior h.key x →
            ∃ (receipt : NativeResult.Receipt h), ∃ history m store pub result current evidence q u' w' z,
              reader h.key j = .ok history m ∧
              Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed m k ∧
              receipt.result.evidence = echo ∧
              completed cut h.key = some (.completed h (.succeeded receipt.encode)) ∧
              WorkEvidence.decode prior x = .ok evidence q ∧
              Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store ∧
              store.authority h.key q = .ok (.terminal h.dispatch.assignment .succeeded) u' ∧
              store.read h.key u' = .ok (.terminal (.succeeded receipt.encode)) w' ∧
              store.lookupGrantReceipt h.key h.dispatch.operation
                ⟨h.dispatch.claimant, none, h.dispatch.descriptor⟩ w' =
                  .ok (some (.recorded (.granted h.dispatch.assignment))) z ∧
              NativeResult.read result.handle receipt.encode = some result.receipt ∧
              Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some pub ∧
              NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result z =
                .ok (some current) y ∧
              current.captured (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) z y ∧
              result.handle = h ∧ result.receipt.result = receipt.result ∧
              current.retained.observation.roots = #[receipt.result.artifact] ∧
              path = receipt.result.path ∧ path = echo.outputPath ∧ build.status = .succeeded := by
  rw [callerTraces_eq] at triggered returned
  obtain ⟨_, accepted⟩ := triggered.2 (.observed (.registered id replayed)) (by simp)
  obtain ⟨_, reply⟩ := returned.2 (.observed (some (answer, logs))) (by simp)
  obtain ⟨rw⟩ := retained_witness start uses accepted covered serving opened page route direct
    unreserved worker dynamic reply atIndex publication advertised
  refine ⟨rw.r, rw.run, rw.u, _, rw.shown, rw.saved, rw.decoded, rw.number, rw.era, rw.reading,
    rw.detail, rw.all, rw.observed, rw.row, rw.v, rw.w, rw.x, rw.y, rw.inventory, rw.index,
    rw.queried, rw.read, ?_⟩
  intro base calls prior h registered reflected origin
  have exactRow := rw.agreed base calls _ registered reflected origin
  have hread := rw.read
  rw [exactRow] at hread
  refine ⟨exactRow, ?_⟩
  intro writer reader cut nix echo j k called roundtrip writes reads
  exact advertised_commit called worker dynamic hread publication advertised roundtrip writes reads

open Lean (Json toJson)
open Hydra.Store.PublicationEvidence
open Hydra.Web.Http.Observation (submit_registered_iff historical_ok_iff)

private structure PublishedWitness (service : RemoteService) (pool : NativeWorker.Pool)
    (scope : DynamicScope) (observed : Option RunObservation) (intent : SelectedIntent)
    (key : Key) (build : Build) (info : Jobset.Publication) (path : String) (x y : World) where
  evidence : WorkEvidence
  store : NativeWorker.EvidenceStore
  pub : NativeWorker.Publication
  result : Completed
  live : Current (NativeWorker.Publication.destination pub) result
  assignment : Authorized.Assignment
  bytes : ByteArray
  expected : LaunchDescriptor.Expected
  d : World
  e : World
  f : World
  g : World
  decodedRow : WorkEvidence.decode intent x = .ok evidence d
  owner : Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store
  openedPub : Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some pub
  terminal : store.authority key d = .ok (.terminal assignment .succeeded) e
  decision : store.read key e = .ok (.terminal (.succeeded bytes)) f
  grant : store.lookupGrantReceipt key 0 ⟨0, none, result.handle.dispatch.descriptor⟩ f =
    .ok (some (.recorded (.granted assignment))) g
  active : NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub)
    (NativeWorker.Publication.destination pub) result g = .ok (some live) y
  roots : live.retained.observation.roots = #[result.receipt.result.artifact]
  handle : result.handle = ⟨key, ⟨0, 0, assignment, result.handle.dispatch.descriptor⟩⟩
  receipt : NativeResult.read result.handle bytes = some result.receipt
  status : build.status = .succeeded
  destination : info = ⟨(Hydra.Web.Jobsets.NativeWorker.Publication.destination pub).name, true, none⟩
  output : path = result.receipt.result.path
  encoded : LaunchDescriptor.encode expected = .ok result.handle.dispatch.descriptor
  selected : expected.outputName = intent.origin.selection
  agrees : LaunchDescriptor.decode result.handle.dispatch.descriptor = .ok (.exact expected) →
    result.receipt.result.derivationPath = build.derivationPath ∧
    result.receipt.result.outputName = intent.origin.selection ∧
    Evaluator.Outputs.agrees evidence.outputs intent.origin.selection path = true

private theorem published_witness {service : RemoteService} {pool : NativeWorker.Pool}
    {scope : DynamicScope} {observed : Option RunObservation} {intent : SelectedIntent}
    {key : Key} {build : Build} {info : Jobset.Publication} {path : String} {x y : World}
    (worker : Hydra.Web.Jobsets.Stores.worker (Hydra.Web.Jobsets.RemoteService.stores service) = some pool.observer)
    (dynamic : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = some scope)
    (called : RemoteService.readUnreserved service observed intent key x = .ok build y)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    Nonempty (PublishedWitness service pool scope observed intent key build info path x y) := by
  obtain ⟨evidence, store, pub, result, live, assignment, bytes, expected, d, e, f, g, decodedRow, owner, openedPub,
    terminal, decision, grant, active, roots, handle, receipt, _, status, _, _, destination, output,
    encoded, _, selected, _, _, _, _, _, agrees⟩ :=
    published worker dynamic called publication advertised
  exact ⟨⟨evidence, store, pub, result, live, assignment, bytes, expected, d, e, f, g, decodedRow,
    owner, openedPub, terminal, decision, grant, active, roots, handle, receipt, status, destination,
    output, encoded, selected, agrees⟩⟩

/-- Correlate the two HTTP handler results by jobset and invocation.
The POST need only have produced its durable reply, even if delivery
failed. Every published path in the historical payload has a receiving
observation for the selected row of that original attempt. Interpret
the final query at one receiver with faithful registrations and acceptance
of the verified paths there. Decoding the exact dispatch separately
links the receipt to the displayed output name. This gives usability for that artifact at
that observation. It gives neither a lease nor a joint cut for other rows. -/
public theorem historical_publication {first front : Jobset.Service} {old current : Port}
    {initial : DurableService} {wake} {p n token epoch segment : String}
    {force replayed : Bool} {id : Nat} {t a b c : World} {body : ByteArray} {payload : Json}
    {issued : Issued} {before : Log} {view : View}
    (start : @Jobset.Service.trigger first = initial.trigger wake)
    (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit first p n body s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory
      (RemoteService.targets service) (Hydra.Web.Jobsets.RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none)
    (unreserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = some scope)
    (sameId : segment.toNat? = some id)
    (returned : Http.Historical.read front p n epoch segment a = .ok (.ok, payload) c) :
    toString id = segment ∧ ∃ detail : Jobset.RunDetail,
      detail.project = p ∧ detail.name = n ∧ detail.epoch = epoch ∧ detail.run.id = id ∧
      payload = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true else toJson detail) ∧
      ∃ (r : Matched (p, n) token force) (run : Raw) (u : World) (shown : Displayed r.val),
        initial.Recorded old (p, n) token force replayed run s u ∧
        Decodes (p, n) token run r.val ∧ (wake r.val u).state = t ∧
        r.val.attempt.invocation.toNat = id ∧ r.val.binding.producer.historyEpoch = some epoch ∧
        Hydra.Web.Jobsets.RemoteService.readRun service r.val b = .ok shown c ∧
        detail = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩ ∧
        ∃ all observed v w,
          (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
          (all.filter (·.1.origin.attempt == r.val.attempt)).size = detail.run.builds.size ∧
          ∀ (i : Nat) (build : Build), detail.run.builds[i]? = some build →
            ∃ row, (all.filter (·.1.origin.attempt == r.val.attempt))[i]? = some row ∧
              ReadRow service observed all r.val row build ∧
              (∀ base calls prior, Registered base calls prior →
                Reflects (ReportMaterialization.Runtime.history base calls) all →
                prior.1.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ → row = prior) ∧
              ∀ info path, build.publication = some info → build.outputPath = some path →
                ∃ evidence store pub result live assignment bytes x d e f g y,
                  RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
                  WorkEvidence.decode row.1 x = .ok evidence d ∧
                  Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store ∧ Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some pub ∧
                  store.authority row.2 d = .ok (.terminal assignment .succeeded) e ∧
                  store.read row.2 e = .ok (.terminal (.succeeded bytes)) f ∧
                  store.lookupGrantReceipt row.2 0 ⟨0, none, result.handle.dispatch.descriptor⟩ f =
                    .ok (some (.recorded (.granted assignment))) g ∧
                  result.handle = ⟨row.2, ⟨0, 0, assignment, result.handle.dispatch.descriptor⟩⟩ ∧
                  NativeResult.read result.handle bytes = some result.receipt ∧
                  NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result g =
                    .ok (some live) y ∧
                  live.captured (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) g y ∧
                  live.retained.observation.roots = #[result.receipt.result.artifact] ∧
                  info = ⟨(Hydra.Web.Jobsets.NativeWorker.Publication.destination pub).name, true, none⟩ ∧
                  build.status = .succeeded ∧ path = result.receipt.result.path ∧
                  (∃ expected, LaunchDescriptor.encode expected = .ok result.handle.dispatch.descriptor ∧
                    expected.outputName = build.selection.output ∧
                    (LaunchDescriptor.decode result.handle.dispatch.descriptor = .ok (.exact expected) →
                      result.receipt.result.derivationPath = build.derivationPath ∧
                      result.receipt.result.outputName = build.selection.output ∧
                      Evaluator.Outputs.agrees evidence.outputs build.selection.output path = true)) ∧
                  ∃ registry tag u v z stdout after,
                    (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub).targets result registry live.retained.handle.key ∧
                    result.receipt.result.storeDir = registry.storeDir.toString ∧
                    Store.PublicationEvidence.Command registry.nix registry.client #["store", "verify", "--stdin"]
                      (some (String.intercalate "\n"
                        (live.retained.observation.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
                    Store.PublicationEvidence.Query registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
                      #[result.receipt.result.artifact] after v z ∧
                    sameObservation live.retained.observation.table after = true ∧
                    ∀ receiver : JobPublication.DestinationObservation Artifact String,
                      (∀ address entry, after[address]? = some entry →
                        receiver.resolve address = some (entry.artifact address) ∧
                        receiver.references (entry.artifact address) = {a | a ∈ entry.references}) →
                      (∀ address ∈ live.retained.observation.table.toList.map Prod.fst, ∀ artifact,
                        receiver.resolve address = some artifact → artifact ∈ receiver.accepted) →
                      AddressedClosure.usable receiver.references receiver.resolve receiver.accepted
                        {result.receipt.result.artifact} := by
  obtain ⟨_, _, parsed, accepted⟩ := submit_registered_iff.mp submitted
  rw [decoded] at parsed
  cases parsed
  obtain ⟨canonical, _, answer, logs, reply, rendered⟩ := (historical_ok_iff sameId).mp returned
  have flag := ((Http.Observation.run_iff _).mp reply).2
  simp only [Option.all_some, beq_iff_eq] at flag
  subst logs
  obtain ⟨project, name, era, number, _⟩ := answer.property
  obtain ⟨hw⟩ := history_witness start uses accepted covered serving opened page route reply
  obtain ⟨_, _, _, _, all, observed, v, w, raw, found, _, _, _, _, inventory, pairs⟩ :=
    history direct unreserved worker hw.frontRun
  rw [hw.singleton] at raw
  cases raw
  cases found
  refine ⟨canonical, answer.val, project, name, era, number, rendered, hw.r, hw.run, hw.u, hw.shown,
    hw.saved, hw.matched, hw.wakeState, hw.invocation, hw.era, hw.read, hw.detail, all, observed, v, w, inventory, ?_, ?_⟩
  · have sizes := pairs.length_eq
    simp only [Array.length_toList] at sizes
    exact sizes
  intro i build index
  obtain ⟨row, slot, queried⟩ := position pairs index
  refine ⟨row, slot, queried, fun _ _ _ => prior_eq queried, ?_⟩
  intro info path publication advertised
  obtain ⟨x, y, called⟩ := queried.called advertised
  obtain ⟨pw⟩ := published_witness worker dynamic called publication advertised
  refine ⟨pw.evidence, pw.store, pw.pub, pw.result, pw.live, pw.assignment, pw.bytes, x,
    pw.d, pw.e, pw.f, pw.g, y, called, pw.decodedRow, pw.owner, pw.openedPub, pw.terminal,
    pw.decision, pw.grant, pw.handle, pw.receipt, pw.active, observe_exact pw.active, pw.roots,
    pw.destination, pw.status, pw.output, ⟨pw.expected, pw.encoded, ?_⟩, ?_⟩
  · rw [queried.selection]
    exact ⟨pw.selected, pw.agrees⟩
  obtain ⟨registry, tag, _, _, targets, dir, _, _, _, _, captured⟩ := observe_exact pw.active
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verified, final, same⟩ := capture_calls captured
  refine ⟨registry, tag, _, _, _, _, _, targets, dir, verified, final, same, ?_⟩
  intro receiver registered trusted
  have coherent := Store.PublicationRefinement.Joint.verified_rows
    (receiver := receiver) same registered trusted
  simpa only [pw.roots, Array.mem_singleton, Set.ofPred_eq_eq_singleton] using
    pw.live.retained.usable coherent


local notation "LedgerRead" => GrantRecovery.State UInt64 UInt64 String

/-- Fixed-profile counterpart to a receiving observation. The historical
GET can report a configured path using the terminal assignment and its
exact grant receipt. Interpreting those reads at one cut excludes a
pending dispatch there and preserves replay across every extension. -/
public theorem historical_fixed {store : ReservedStore} {first front : Jobset.Service} {old current : Port}
    {initial : DurableService} {wake} {p n token epoch segment : String}
    {force replayed : Bool} {id : Nat} {t a b c : World} {body : ByteArray} {payload : Json}
    {issued : Issued} {before : Log} {view : View}
    (start : @Jobset.Service.trigger first = initial.trigger wake)
    (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit first p n body s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory
      (RemoteService.targets service) (Hydra.Web.Jobsets.RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none)
    (unreserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (statusOnly : Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inl store)
    (fixed : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = none)
    (sameId : segment.toNat? = some id)
    (returned : Http.Historical.read front p n epoch segment a = .ok (.ok, payload) c) :
    toString id = segment ∧ ∃ detail : Jobset.RunDetail,
      detail.project = p ∧ detail.name = n ∧ detail.epoch = epoch ∧ detail.run.id = id ∧
      payload = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true else toJson detail) ∧
      ∃ (r : Matched (p, n) token force) (run : Raw) (u : World) (shown : Displayed r.val),
        initial.Recorded old (p, n) token force replayed run s u ∧
        Decodes (p, n) token run r.val ∧ (wake r.val u).state = t ∧
        r.val.attempt.invocation.toNat = id ∧ r.val.binding.producer.historyEpoch = some epoch ∧
        Hydra.Web.Jobsets.RemoteService.readRun service r.val b = .ok shown c ∧
        detail = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩ ∧
        ∃ all observed v w,
          (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
          (all.filter (·.1.origin.attempt == r.val.attempt)).size = detail.run.builds.size ∧
          ∀ (i : Nat) (build : Build), detail.run.builds[i]? = some build →
            ∃ row, (all.filter (·.1.origin.attempt == r.val.attempt))[i]? = some row ∧
              ReadRow service observed all r.val row build ∧
              (∀ base calls prior, Registered base calls prior →
                Reflects (ReportMaterialization.Runtime.history base calls) all →
                prior.1.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ → row = prior) ∧
              build.publication = none ∧
              (build.status ≠ .succeeded → build.outputPath = none ∧ build.worker = none) ∧
              ∀ path, build.outputPath = some path →
                build.status = .succeeded ∧ build.worker = some (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).name ∧
                ∃ profile ∈ (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).profiles, ∃ evidence assignment descriptor x d e y,
                  RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
                  WorkEvidence.decode row.1 x = .ok evidence d ∧
                  store.authority row.2 d = .ok (.terminal assignment .succeeded) e ∧
                  store.lookupGrantReceipt row.2 0 ⟨0, none, descriptor⟩ e =
                    .ok (some (.recorded (.granted assignment))) y ∧
                  LaunchDescriptor.encode (Profile.expected profile (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool)) = .ok descriptor ∧
                  build.derivationPath = evidence.derivationPath ∧ profile.derivationPath = build.derivationPath ∧
                  profile.outputName = build.selection.output ∧ profile.outputPath = path ∧
                  OutputPath.agrees evidence.outputs build.selection.output path = true ∧
                  ∀ cut later : LedgerRead,
                    (∀ entry, store.authority row.2 d = .ok entry e → cut.authority row.2 = entry) →
                    (∀ reply, store.lookupGrantReceipt row.2 0 ⟨0, none, descriptor⟩ e = .ok reply y →
                      cut.lookupGrantReceipt row.2 0 ⟨0, none, descriptor⟩ = reply) →
                    Relation.ReflTransGen GrantRecovery.State.Step cut later →
                    cut.pendingDispatch row.2 = none ∧
                    later.grant row.2 0 ⟨0, none, descriptor⟩ = (.recorded (.granted assignment), later) := by
  obtain ⟨_, _, parsed, accepted⟩ := submit_registered_iff.mp submitted
  rw [decoded] at parsed
  cases parsed
  obtain ⟨canonical, _, answer, logs, reply, rendered⟩ := (historical_ok_iff sameId).mp returned
  have flag := ((Http.Observation.run_iff _).mp reply).2
  simp only [Option.all_some, beq_iff_eq] at flag
  subst logs
  obtain ⟨project, name, era, number, _⟩ := answer.property
  obtain ⟨hw⟩ := history_witness start uses accepted covered serving opened page route reply
  obtain ⟨_, _, _, _, all, observed, v, w, raw, found, _, _, _, _, inventory, pairs⟩ :=
    history direct unreserved worker hw.frontRun
  rw [hw.singleton] at raw
  cases raw
  cases found
  refine ⟨canonical, answer.val, project, name, era, number, rendered, hw.r, hw.run, hw.u, hw.shown,
    hw.saved, hw.matched, hw.wakeState, hw.invocation, hw.era, hw.read, hw.detail, all, observed, v, w, inventory, ?_, ?_⟩
  · have sizes := pairs.length_eq
    simp only [Array.length_toList] at sizes
    exact sizes
  intro i build index
  obtain ⟨row, slot, queried⟩ := position pairs index
  obtain ⟨x, y, raw, withheld, called, same⟩ := queried.inspected
  obtain ⟨absent, unlabelled, pathResult⟩ := fixed_path worker statusOnly fixed called
  simp only [NativeFamily.display, absent] at same
  subst raw
  refine ⟨row, slot, queried, fun _ _ _ => prior_eq queried, absent, ?_, ?_⟩
  · intro other
    cases found : build.outputPath with
    | none => exact ⟨rfl, unlabelled found⟩
    | some path => exact (other (pathResult path found).1).elim
  intro path shownPath
  obtain ⟨status, label, profile, member, evidence, assignment, descriptor, d, e,
      decode, terminal, comparison, encoded, _, derivation, drv, output, location, agrees⟩ :=
    pathResult path shownPath
  refine ⟨status, label, profile, member, evidence, assignment, descriptor, x, d, e, y, called,
    decode, terminal, comparison, encoded, derivation, drv, output, location, agrees, ?_⟩
  intro cut later authority receipt steps
  have closed := authority _ terminal
  have kept := GrantRecovery.State.lookupGrantReceipt_survives_steps steps _ _ _ (receipt _ comparison)
  refine ⟨?_, later.lookupGrantReceipt_agrees_with_replay _ _ _ kept⟩
  cases current : cut.pendingDispatch row.2 with
  | none => rfl
  | some dispatch =>
    have pending := cut.pending_dispatch_authority _ current
    rw [closed] at pending
    contradiction


/-- Both handlers come from the same configured service. A separate
listener suppresses reconciliation, but uses the same registration path. -/
public theorem opened_routes {config : Config} {remote : RemoteConfig}
    {front : Jobset.Service} {o : World}
    (opened : openRemoteService config remote o = .ok front s) :
    ∃ service z wake, Hydra.Web.Jobsets.openDirect config remote o = .ok service z ∧
      @Jobset.Service.trigger front = (RemoteService.durable service).trigger wake ∧
      front.run = (RemoteService.durable service).readHistory
        (RemoteService.targets service) (Hydra.Web.Jobsets.RemoteService.readRun service) := by
  unfold openRemoteService at opened
  split at opened
  · obtain ⟨_, _, hthrow, _⟩ := EIO.bind_ok opened
    exact (EIO.throw_ok_absurd hthrow).elim
  obtain ⟨service, z, configured, ready⟩ := EIO.bind_ok opened
  unfold RemoteService.withGateway at ready
  cases cat : Hydra.Web.Jobsets.Stores.catalog (RemoteService.stores service) <;> rw [cat] at ready
  · obtain ⟨_, _, _, ready⟩ := EIO.bind_ok ready
    unfold RemoteConfig.withGateway at ready
    split at ready
    · obtain ⟨hEq, rfl⟩ := EIO.pure_ok ready
      cases hEq
      exact ⟨service, z, fun _ => pure false, configured, rfl, rfl⟩
    · obtain ⟨hEq, rfl⟩ := EIO.pure_ok ready
      cases hEq
      exact ⟨service, z, fun run => Hydra.Web.Jobsets.RemoteService.reconcile service run, configured, rfl, rfl⟩
  · obtain ⟨_, _, _, ready⟩ := EIO.bind_ok ready
    obtain ⟨_, _, _, ready⟩ := EIO.bind_ok ready
    unfold RemoteConfig.withGateway at ready
    split at ready
    · obtain ⟨hEq, rfl⟩ := EIO.pure_ok ready
      cases hEq
      exact ⟨service, z, fun _ => pure false, configured, rfl, rfl⟩
    · obtain ⟨hEq, rfl⟩ := EIO.pure_ok ready
      cases hEq
      exact ⟨service, z, fun run => Hydra.Web.Jobsets.RemoteService.reconcile service run, configured, rfl, rfl⟩

open Hydra.Protocol.JobsetGateway (endpointLts initial exchange_trace)
open Hydra.Web.Http.Observation (handleRequest dispatched historical_body_iff)

/-- On one open gateway, sequence a decoded trigger, any successful intervening
work and the historical GET callback. A successful response encodes the checked
session reply. At each advertised position, a protected page and the dynamic
worker route identify a capture for that row of the original attempt.
The session trace describes the protocol. Physical delivery remains separate. -/
public theorem opened_publication {config : Config} {remote : RemoteConfig}
    {front : Jobset.Service} {o a : World} {between : IO Unit}
    {p n token epoch segment : String} {body bytes : ByteArray}
    {force replayed : Bool} {id : Nat}
    {req : Std.Http.Request Std.Http.Body.Stream} {uri : Std.Http.URI.Path}
    {query : Option Std.Http.URI.Query} {ctx : Std.CancellationContext}
    (opened : openRemoteService config remote o = .ok front s)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : (do
      let reply ← Http.Trigger.submit front p n body
      between
      pure reply : IO _) s =
        .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
          ("durable", toJson true), ("replayed", toJson replayed)]) a)
    (target : req.line.uri = .originForm uri query) (method : req.line.method = .get)
    (parts : uri.segments.mapM Std.Http.URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (response : ∃ response u, handleRequest front req ctx a = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes) :
    toString id = segment ∧ ∃ service z answer c,
      Hydra.Web.Jobsets.openDirect config remote o = .ok service z ∧
      Http.dispatch front (.run p n epoch id) a =
        .ok (.observed (some (answer, front.logsEnabled))) c ∧
      bytes = (if front.logsEnabled then (toJson answer.val).setObjVal! "logsEnabled" true
        else toJson answer.val).compress.toUTF8 ∧
      (∀ old, ∃ final,
        let cmd := Jobset.Command.run p n epoch id
        (endpointLts (dispatched front a)).MTr (initial cmd old)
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
        Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none →
        Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer →
        (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = some scope →
        ∀ (i : Nat) (build : Build) (info : Jobset.Publication) (path : String),
          answer.val.run.builds[i]? = some build →
          build.publication = some info → build.outputPath = some path →
          ∃ (r : Matched (p, n) token force) (run : Raw) (u : World) (shown : Displayed r.val),
            (RemoteService.durable service).Recorded reg (p, n) token force replayed run s u ∧
            Decodes (p, n) token run r.val ∧ r.val.attempt.invocation.toNat = id ∧
            r.val.binding.producer.historyEpoch = some epoch ∧
            Hydra.Web.Jobsets.RemoteService.readRun service r.val b = .ok shown c ∧
            answer.val = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩ ∧
            ∃ all v w row pub result live g y,
              (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
              (all.filter (·.1.origin.attempt == r.val.attempt))[i]? = some row ∧
              (∀ base calls prior, Registered base calls prior →
                Reflects (ReportMaterialization.Runtime.history base calls) all →
                prior.1.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ → row = prior) ∧
              Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some pub ∧ (result : Completed).handle.key = row.2 ∧
              NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result g =
                .ok (some live) y ∧
              live.captured (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) g y ∧
              live.retained.observation.roots = #[result.receipt.result.artifact] ∧
              info = ⟨(Hydra.Web.Jobsets.NativeWorker.Publication.destination pub).name, true, none⟩ ∧
              build.status = .succeeded ∧ path = result.receipt.result.path := by
  obtain ⟨service, z, wake, configured, start, route⟩ := opened_routes opened
  obtain ⟨_, _, posted, rest⟩ := EIO.bind_ok submitted
  obtain ⟨_, _, _, done⟩ := EIO.bind_ok rest
  obtain ⟨hEq, _⟩ := EIO.pure_ok done
  cases hEq
  obtain ⟨_, _, parsedBody, accepted⟩ := submit_registered_iff.mp posted
  rw [decoded] at parsedBody
  cases parsedBody
  obtain ⟨canonical, _, answer, c, returned, _, rendered⟩ :=
    (historical_body_iff front ctx a target method parts parsed bytes).mp response
  refine ⟨canonical, service, z, answer, c, configured, returned, rendered, ?_, ?_⟩
  · intro old
    exact (exchange_trace (dispatched front a) (.run p n epoch id) old _ ⟨c, returned⟩).imp fun _ h => h.1
  intro reg issued before view b pool scope uses covered serving page direct unreserved worker dynamic
    i build info path index publication advertised
  obtain ⟨rw⟩ := retained_witness start uses accepted covered serving uses page route direct
    unreserved worker dynamic returned index publication advertised
  exact ⟨rw.r, rw.run, rw.u, rw.shown, rw.saved, rw.decoded, rw.number, rw.era, rw.reading,
    rw.detail, rw.all, rw.v, rw.w, rw.row, rw.pub, rw.result, rw.live, rw.g, rw.y, rw.inventory,
    rw.index, rw.agreed, rw.openedPub, rw.handleKey, rw.active, rw.captured, rw.roots, rw.label,
    rw.status, rw.agree⟩

open Std.Async (ContextAsync EAsync MaybeTask)

private theorem easync_lift_eq {α : Type} (x : IO α) (ctx : Std.CancellationContext) (s : World) :
    ((liftM (EAsync.lift x) : ContextAsync α) ctx s).val.get = (x.toBaseIO s).val ∧
    ((liftM (EAsync.lift x) : ContextAsync α) ctx s).state = (x.toBaseIO s).state := by
  have hdef : (liftM (EAsync.lift x) : ContextAsync α) ctx s =
      ((x.toBaseIO >>= fun a => pure (MaybeTask.pure a)) : BaseIO (MaybeTask (Except IO.Error α))) s := rfl
  rw [hdef]
  cases h : ((x.toBaseIO >>= fun a => pure (MaybeTask.pure a)) : BaseIO (MaybeTask (Except IO.Error α))) s with
  | mk mt u =>
    apply Triple.of_BaseIO h
    set_option experimental.vcgen true in vcgen
    · subst_vars; rename_i hx; rw [EIO.toBaseIO_eq_ok.mpr hx]; rfl
    · subst_vars; rename_i hx; rw [EIO.toBaseIO_eq_ok.mpr hx]
    · subst_vars; rename_i hx; rw [EIO.toBaseIO_eq_error.mpr hx]; rfl
    · subst_vars; rename_i hx; rw [EIO.toBaseIO_eq_error.mpr hx]

/-- Follow the ordinary POST continuation across intervening work to a
historical GET, possibly served by a replacement. A protected page fixes
the original registration. For each advertised row, inventory reflection
and the worker and gateway projections identify the committed artifact
in the receiving capture. The response bytes are those of the handler.
Stream scheduling, delivery and later retention remain separate. -/
public theorem browser_commit {first front : Jobset.Service} {old current : Port}
    {initial : DurableService} {wake} {p n token epoch segment : String}
    {replayed : Bool} {id : Nat} {a b : World} {body bytes : ByteArray}
    {issued : Issued} {before : Log} {view : View} {between : IO Unit}
    {req : Std.Http.Request Std.Http.Body.Stream} {uri : Std.Http.URI.Path}
    {query : Option Std.Http.URI.Query} {post get : Std.CancellationContext}
    (start : @Jobset.Service.trigger first = initial.trigger wake)
    (uses : initial.Uses old)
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
    (route : front.run = (RemoteService.durable service).readHistory
      (RemoteService.targets service) (Hydra.Web.Jobsets.RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none)
    (unreserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = some scope)
    (target : req.line.uri = .originForm uri query) (method : req.line.method = .get)
    (parts : uri.segments.mapM Std.Http.URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (response : ∃ response u, handleRequest front req get a = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes) :
    toString id = segment ∧ ∃ (r : Matched (p, n) token false) (run : Raw) (u : World),
      initial.Recorded old (p, n) token false replayed run s u ∧
      Decodes (p, n) token run r.val ∧ between (wake r.val u).state = .ok () a ∧
      r.val.attempt.invocation.toNat = id ∧ r.val.binding.producer.historyEpoch = some epoch ∧
      ∃ (detail : Jobset.RunDetail) (shown : Displayed r.val), ∃ c all observed v w,
        front.run p n epoch id a = .ok (some detail) c ∧
        Hydra.Web.Jobsets.RemoteService.readRun service r.val b = .ok shown c ∧
        detail = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩ ∧
        bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
          else toJson detail).compress.toUTF8 ∧
        (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
        ∀ (i : Nat) (build : Build) (info : Jobset.Publication) (path : String),
          detail.run.builds[i]? = some build → build.publication = some info →
          build.outputPath = some path →
          ∃ row x y, (all.filter (·.1.origin.attempt == r.val.attempt))[i]? = some row ∧
            ReadRow service observed all r.val row build ∧
            RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
            ∀ base calls (prior : SelectedIntent) (h : NativeResult.Dispatch),
              Registered base calls (prior, h.key) →
              Reflects (ReportMaterialization.Runtime.history base calls) all →
              prior.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ →
              row = (prior, h.key) ∧
              ∀ (writer : Native) (reader : Reader) (cut : Ledger) (nix : System.FilePath)
                (echo : Control.Evidence) (j k : World),
                InterpretedCompletion writer reader nix h echo .committed j k →
                (∀ receipt history m, reader h.key j = .ok history m →
                  Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed m k →
                  NativeResult.read h receipt.encode = some receipt) →
                WriterProjection cut writer reader nix h echo j k →
                GatewayProjection cut pool prior h.key x →
                ∃ (receipt : NativeResult.Receipt h), ∃ pub result live z,
                  completed cut h.key = some (.completed h (.succeeded receipt.encode)) ∧
                  receipt.result.evidence = echo ∧ path = receipt.result.path ∧
                  path = echo.outputPath ∧ build.status = .succeeded ∧
                  Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some pub ∧
                  NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result z =
                    .ok (some live) y ∧
                  live.captured (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) z y ∧
                  result.handle = h ∧ result.receipt.result = receipt.result ∧
                  live.retained.observation.roots = #[receipt.result.artifact] ∧
                  ∀ receiver : JobPublication.DestinationObservation Artifact String,
                    Coherent live.retained.observation.table receiver.references receiver.resolve receiver.accepted →
                    AddressedClosure.usable receiver.references receiver.resolve receiver.accepted
                      {receipt.result.artifact} := by
  have ⟨hVal, hState⟩ := easync_lift_eq (Http.Trigger.submit first p n body) post s
  rw [hVal] at taken
  rw [hState] at continued
  have ⟨aSub, submitted⟩ : ∃ aSub, Http.Trigger.submit first p n body s =
      .ok (Http.Trigger.reply (.registered id replayed)) aSub := by
    cases h : Http.Trigger.submit first p n body s with
    | error => rw [EIO.toBaseIO_eq_error.mpr h] at taken; cases taken
    | ok val aSub =>
      rw [EIO.toBaseIO_eq_ok.mpr h] at taken
      cases taken
      exact ⟨aSub, rfl⟩
  rw [EIO.toBaseIO_eq_ok.mpr submitted] at continued
  dsimp only at continued
  obtain ⟨_, _, parsedPost, accepted⟩ := submit_registered_iff.mp submitted
  rw [decoded] at parsedPost
  cases parsedPost
  obtain ⟨canonical, _, answer, c, reply, served, rendered⟩ :=
    (historical_body_iff front get a target method parts parsed bytes).mp response
  obtain ⟨hw⟩ := history_witness start uses accepted covered serving opened page route reply
  obtain ⟨_, _, _, _, all, observed, v, w, raw, found, _, _, _, _, inventory, pairs⟩ :=
    history direct unreserved worker hw.frontRun
  rw [hw.singleton] at raw
  cases raw
  cases found
  rw [← hw.wakeState] at continued
  refine ⟨canonical, hw.r, hw.run, hw.u, hw.saved, hw.matched, continued, hw.invocation, hw.era,
    answer.val, hw.shown, c, all, observed, v, w, served, hw.read, hw.detail, rendered, inventory, ?_⟩
  intro i build info path index publication advertised
  obtain ⟨row, slot, queried⟩ := position pairs index
  obtain ⟨x, y, called⟩ := queried.called advertised
  refine ⟨row, x, y, slot, queried, called, ?_⟩
  intro base calls prior h registered reflected origin
  have exactRow := prior_eq queried registered reflected origin
  rw [exactRow] at called
  refine ⟨exactRow, ?_⟩
  intro writer reader cut nix echo j k committed roundtrip writes reads
  obtain ⟨receipt, _, _, _, pub, result, live, _, _, _, _, z, _, _, evidence, closed, _, _, _, _, _, _,
    installed, active, captured, handle, same, roots, output, echoed, status⟩ :=
    advertised_commit committed worker dynamic called publication advertised roundtrip writes reads
  refine ⟨receipt, pub, result, live, z, closed, evidence, output, echoed, status, installed,
    active, captured, handle, same, roots, ?_⟩
  intro receiver coherent
  simpa only [roots, Array.mem_singleton, Set.ofPred_eq_eq_singleton] using
    live.retained.usable coherent


/-- From a protected registration (including a replay) to the UTF-8 body
prepared for an HTTP/1 history head. A replacement can use another provider.
The serving cut and observed registry call are required independently of the
successful HTTP status and the run number in the trigger result. -/
public theorem protected_history_body {first front : Jobset.Service} {old current : Port}
    {initial replacement : DurableService} {wake jobs reader} {p n token epoch : String}
    {force replayed : Bool} {id : Nat} {t a b : World} {body bytes : ByteArray}
    {issued : Issued} {before : Log} {view : View}
    {chunks : List ByteArray} {req : Std.Http.Request Std.Http.Body.Stream}
    {ctx : Std.CancellationContext}
    (start : @Jobset.Service.trigger first = initial.trigger wake)
    (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit first p n body s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : replacement.Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = replacement.readHistory jobs reader)
    (checked : Http.Observation.Ingress.historyHead chunks p n epoch id = some req.line)
    (returned : ∃ response u, Http.Observation.handleRequest front req ctx a =
      ⟨.pure (.ok response), u⟩ ∧ response.line.status = .ok ∧
      Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes) :
    ∃ (detail : Jobset.RunDetail) (r : Matched (p, n) token force) (run : Raw)
      (u c : World) (shown : Displayed r.val),
      initial.Recorded old (p, n) token force replayed run s u ∧
      Decodes (p, n) token run r.val ∧ (wake r.val u).state = t ∧
      r.val.attempt.invocation.toNat = id ∧ r.val.binding.producer.historyEpoch = some epoch ∧
      replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok #[r.val] b ∧
      reader r.val b = .ok shown c ∧ front.run p n epoch id a = .ok (some detail) c ∧
      detail.run.id = id ∧
      detail = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩ ∧
      bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
        else toJson detail).compress.toUTF8 := by
  obtain ⟨_, _, parsed, accepted⟩ := submit_registered_iff.mp submitted
  rw [decoded] at parsed
  cases parsed
  obtain ⟨answer, c, reply, read, rendered, _⟩ :=
    (Http.Observation.Ingress.history_body checked front ctx a bytes).2.mp returned
  obtain ⟨hw⟩ := history_witness start uses accepted covered serving opened page route reply
  exact ⟨answer.val, hw.r, hw.run, hw.u, c, hw.shown, hw.saved, hw.matched, hw.wakeState,
    hw.invocation, hw.era, hw.singleton, hw.read, read, answer.property.2.2.2.1, hw.detail, rendered⟩

end Hydra.Web.Jobsets.NativeAttribution
