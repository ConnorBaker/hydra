import Batteries.Tactic.OpenPrivate
import HydraWebLaws.Jobsets.NativeAttribution.Caller
import HydraWorkerServer.Grpc
import HydraFoundation.EST

/-! Compare a positive retry with a path already advertised to the caller.
The two observations require a common protected decision, without an
order between them or another physical execution. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller Hydra.Completion
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.RealizationInventory (Reflects Registered)
open Hydra.Agent
open Hydra.Jobset (Build)
open NativeWorker NativePublication
open DurableService
open Hydra.Web.Http.ReadRecovery
open Hydra.Protocol.JobsetGateway (callerTraces replies)
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Agent.Grpc (InterpretedCompletion interpreted_completion)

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

/-- Project just the handler's initial read. A concurrent positive guard
with an earlier pending read need not satisfy this premise. -/
def RetryProjection (cut : Ledger) (reader : Reader) (key : Key) (a : Token) : Prop :=
  ∀ answer u, reader key a = .ok answer u →
    ∃ after : Ledger, Relation.ReflTransGen Step cut after ∧ after.read key = answer

private theorem session_read {h : NativeResult.Dispatch} {cut : Ledger} {bytes : ByteArray}
    (session : completed cut h.key = some (.completed h (.succeeded bytes))) :
    cut.read h.key = .terminal (.succeeded bytes) := by
  unfold completed at session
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
theorem recovered_completion
    {writer : Native} {reader : Reader} {cut : Ledger} {bytes : ByteArray}
    {nix : System.FilePath} {h : NativeResult.Dispatch} {echo : Control.Evidence} {a b : Token}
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
  · have eq := terminal _ _ read
    cases eq
    exact ⟨already, receipt, rfl, same, read, decoded⟩
  · rw [terminal _ _ read] at eligible
    rcases eligible with bad | bad | bad <;> cases bad

/-- Both views of one success. The gateway's own grant lookup, destination
capture and retained root remain explicit. -/
def ReplayDisplay (pool : Pool) (intent : SelectedIntent) (build : Build) (path : String)
    (h : NativeResult.Dispatch) (echo : Control.Evidence) (bytes : ByteArray)
    (reader : Reader) (a b s t : Token) : Prop :=
  ∃ (receipt : NativeResult.Receipt h), ∃ store pub result current evidence q v w z,
    bytes = receipt.encode ∧ receipt.result.evidence = echo ∧
    reader h.key a = .ok (.terminal (.succeeded bytes)) b ∧
    NativeResult.read h bytes = some receipt ∧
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

/-- The retry and gateway may read different suffixes of the protected
decision. Neither view supplies the other's receipt as a premise. -/
theorem advertised_replay
    {observed : Option RunObservation} {intent : SelectedIntent}
    {writer : Native} {reader : Reader} {cut : Ledger} {bytes : ByteArray}
    {nix : System.FilePath} {h : NativeResult.Dispatch} {echo : Control.Evidence} {a b t : Token}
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
  obtain ⟨evidence, store, pub, result, current, assignment, _, _, q, v, w, z, checked, stores,
    pubs, authority, seen, lookup, now, root, dispatch, decoded, _, status, _, _, _, shown, _⟩ :=
    published worker dynamic read publication advertised
  obtain ⟨_, steps, later⟩ := reads store _ evidence q assignment v w checked stores authority seen
  cases (retained steps (session_read session)).symm.trans later
  obtain ⟨handle, contents⟩ := Agent.Grpc.Completion.read_unique decoded checkedReceipt
  refine ⟨already, receipt, store, pub, result, current, evidence, q, v, w, z,
    rfl, same, terminal, checkedReceipt, checked, stores, ?_, seen, ?_, decoded, pubs, now,
    observe_exact now, handle, contents, by rw [root, contents], by rw [shown, contents],
    by rw [shown, contents, ← same]; rfl, status⟩
  · rw [← handle, dispatch]
    exact authority
  · rw [← handle, dispatch]
    exact lookup

/-- Locate a protected success at the indexed position of the caller's
historical response. The worker may have been replaced since the commit.
The trigger's replay flag and the worker's completion status are independent. -/
theorem caller_replay {first front : Jobset.Service} {old current : Port}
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
            (echo : Control.Evidence) (j k : Token) (status : Authorized.ResolveResult) (bytes : ByteArray),
            completed cut h.key = some (.completed h (.succeeded bytes)) →
            InterpretedCompletion writer reader nix h echo status j k →
            (status = .committed ∨ status = .alreadyCommitted) →
            RetryProjection cut reader h.key j →
            GatewayProjection cut pool prior h.key x →
            status = .alreadyCommitted ∧
              ReplayDisplay pool prior build path h echo bytes reader j k x y := by
  obtain ⟨r, run, u, c, shown, saved, decoded, number, era, reading, detail, all, observed, row,
    v, w, x, y, inventory, index, queried, read, agreed⟩ :=
    caller_commit start uses triggered covered serving opened page route direct unreserved worker
      dynamic returned atIndex publication advertised
  refine ⟨r, run, u, c, shown, saved, decoded, number, era, reading, detail, all, observed, row,
    v, w, x, y, inventory, index, queried, read, ?_⟩
  intro base calls prior h registered reflected origin
  have exactRow := (agreed base calls prior h registered reflected origin).1
  rw [exactRow] at read
  refine ⟨exactRow, ?_⟩
  intro writer reader cut nix echo j k status bytes session called positive retry reads
  exact advertised_replay session called positive retry worker dynamic read publication advertised reads

open private Hydra.Agent.Grpc.interpret Hydra.Agent.Grpc.completeEvidenced from HydraWorkerServer.Grpc

private theorem terminal_replay {ledger : Ledger} {h : NativeResult.Dispatch}
    {receipt : NativeResult.Receipt h}
    (writer : Native) (nix : System.FilePath) (a : Token)
    (stored : ledger.read h.key = .terminal (.succeeded receipt.encode))
    (decoded : NativeResult.read h receipt.encode = some receipt) :
    InterpretedCompletion writer (fun k => pure (ledger.read k)) nix h receipt.result.evidence
      .alreadyCommitted a a := by
  simp only [InterpretedCompletion, Hydra.Agent.Grpc.interpret]
  change (Hydra.Agent.Grpc.completeEvidenced writer _ nix h receipt.result.evidence >>=
    fun x => pure (.completion x : Control.Reply)) a = _
  refine Hydra.EST.bind_ok.mpr ⟨.decided .alreadyCommitted, a, ?_, rfl⟩
  unfold Hydra.Agent.Grpc.completeEvidenced
  refine Hydra.EST.bind_ok.mpr ⟨_, a, (rfl : (pure _ : IO _) a = _), ?_⟩
  simp only [stored, decoded, ↓reduceIte]
  rfl

/-- With unconstrained decision bytes, the successor can record the
original handle's very receipt. The terminal reader replays it even
though the original guard is now stale. The two authority assignments
differ, so this does not give a successful gateway check. -/
theorem stale_replay (writer : Native) (nix : System.FilePath) (a : Token) (descriptor : String) :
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
  refine ⟨terminal_replay writer nix a rfl decoded, terminal_replay writer nix a rfl decoded,
    rfl, ?_, rfl, rfl, rfl⟩
  rw [original.resolve_replay key 2 0 decision rfl rfl]

end Hydra.Web.Jobsets.NativeAttribution
