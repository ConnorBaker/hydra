import Batteries.Tactic.OpenPrivate
import HydraWebLaws.Http.Endpoint
import HydraWebLaws.Jobsets.NativeAttribution.Completion
import HydraWebLaws.Jobsets.NativeAttribution.Retained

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

open private RemoteService RemoteService.readUnreserved RemoteService.readRun
  RemoteService.scheduled RemoteService.stores RemoteService.durable RemoteService.targets
  in Hydra.Web.Jobsets.openScheduledService
open private Stores.reservedPublication Stores.intents RunObservation in RemoteService.readRun
open private Stores.worker in RemoteService.readUnreserved
open private Pool.store Pool.publication Publication.destination Publication.journal
  in NativeWorker.Pool.observePublication
open private Pool.config from HydraWeb.Jobsets.NativeWorker

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Evaluator.Journal.Attempt → Prop

variable {service : RemoteService} {pool : NativeWorker.Pool} {scope : DynamicScope}
  {build : Build} {i : Nat} {info : Jobset.Publication} {path : String} {s : Token}

local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle (Evidenced.Decision ByteArray)
local notation "Reader" => Key → IO (Evidenced.Observation ByteArray)

/-- Follow the registered invocation into the caller's indexed build.
If the inventory reflects a registration of that origin, the worker
completion for its key determines the receipt and the receiving root.
Only the completion projections order ledger transitions. The two
caller observations can use different services and initial IO states. -/
theorem caller_commit {first front : Jobset.Service} {old current : Port}
    {initial : DurableService} {wake} {p n token epoch : String}
    {force replayed : Bool} {id : Nat} {a b : Token} {answer logs}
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
      (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none)
    (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (returned : [.request, .response (.observed (some (answer, logs)))] ∈
      callerTraces (replies front nextReport a) (.run p n epoch id))
    (atIndex : answer.val.run.builds[i]? = some build)
    (publication : build.publication = some info)
    (advertised : build.outputPath = some path) :
    ∃ (r : Matched (p, n) token force) (run : Raw) (u c : Token) (shown : Displayed r.val),
      initial.Recorded old (p, n) token force replayed run s u ∧
      Decodes (p, n) token run r.val ∧
      r.val.attempt.invocation.toNat = id ∧ r.val.binding.producer.historyEpoch = some epoch ∧
      RemoteService.readRun service r.val b = .ok shown c ∧
      answer.val = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩ ∧
      ∃ all observed row v w x y,
        (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
        (all.filter (·.1.origin.attempt == r.val.attempt))[i]? = some row ∧
        ReadRow service observed all r.val row build ∧
        RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
        ∀ base calls (prior : SelectedIntent) (h : NativeResult.Dispatch),
          Registered base calls (prior, h.key) →
          Reflects (ReportMaterialization.Runtime.history base calls) all →
          prior.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ →
          row = (prior, h.key) ∧
          ∀ (writer : Native) (reader : Reader) (cut : Ledger) (nix : System.FilePath)
            (echo : Control.Evidence) (j k : Token),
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
              Pool.store pool = .inr store ∧
              store.authority h.key q = .ok (.terminal h.dispatch.assignment .succeeded) u' ∧
              store.read h.key u' = .ok (.terminal (.succeeded receipt.encode)) w' ∧
              store.lookupGrantReceipt h.key h.dispatch.operation
                ⟨h.dispatch.claimant, none, h.dispatch.descriptor⟩ w' =
                  .ok (some (.recorded (.granted h.dispatch.assignment))) z ∧
              NativeResult.read result.handle receipt.encode = some result.receipt ∧
              Pool.publication pool = some pub ∧
              NativePublication.observe (Publication.journal pub) (Publication.destination pub) result z =
                .ok (some current) y ∧
              current.captured (Publication.journal pub) z y ∧
              result.handle = h ∧ result.receipt.result = receipt.result ∧
              current.retained.observation.roots = #[receipt.result.artifact] ∧
              path = receipt.result.path ∧ path = echo.outputPath ∧ build.status = .succeeded := by
  rw [callerTraces_eq] at triggered returned
  obtain ⟨_, accepted⟩ := triggered.2 (.observed (.registered id replayed)) (by simp)
  obtain ⟨_, reply⟩ := returned.2 (.observed (some (answer, logs))) (by simp)
  obtain ⟨r, run, u, shown, saved, decoded, _, number, era, reading, detail, all, observed, row,
    v, w, x, y, inventory, index, queried, agreed, read, _⟩ :=
    trigger_retained start uses accepted covered serving opened page route direct unreserved worker dynamic
      reply atIndex publication advertised
  refine ⟨r, run, u, _, shown, saved, decoded, number, era, reading, detail, all, observed, row, v, w,
    x, y, inventory, index, queried, read, ?_⟩
  intro base calls prior h registered reflected origin
  have exactRow := agreed base calls _ registered reflected origin
  rw [exactRow] at read
  refine ⟨exactRow, ?_⟩
  intro writer reader cut nix echo j k called roundtrip writes reads
  exact advertised_commit called worker dynamic read publication advertised roundtrip writes reads

end Hydra.Web.Jobsets.NativeAttribution
