module

public import HydraSystemLaws.Web.Jobsets.NamedPublication.History
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination
public import HydraSystemLaws.Web.Jobsets.PublicationReads
public import HydraSystemLaws.Web.Jobsets.InvocationAllocation
public import HydraSystemLaws.Execution.BackendSubstitution
public import HydraSystemLaws.Store.PublicationRefinement.Joint

/-!
# Web jobset publication and replication refinement

Composes:
- `web_jobset_publication` and `web_reserved_and_eligible_publication`
  for Blueprint claim `web-jobset-publication`;
- `replicated_web_jobset_publication` and
  `replicated_trigger_and_allocation_recovery` for Blueprint claim
  `replicated-web-jobset-publication`.
-/

namespace Hydra.Web.Jobsets.WorkflowRefinement

open Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Agent.Grpc (InterpretedCompletion)
open Hydra.Completion
open Hydra.Completion.Promotion (VerifiedPromotion Position)
open Hydra.ConcurrentGrants (Invocation)
open Hydra.Controller
open Hydra.Controller.JobsetRunRegistry (Allocation Assignment)
open Hydra.Jobset
open Hydra.Persistence
open Hydra.Persistence.Failover
open Hydra.Persistence.Sql (Cuts)
open Hydra.Protocol.JobsetGateway (callerTraces replies)
open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory
open Hydra.Protocol.JobsetRegistryRead (observe)
open Hydra.Store.PublicationEvidence (Artifact Coherent)
open Hydra.Web.Http.Observation
open Hydra.Web.Http.ReadRecovery
open Hydra.Web.Jobsets.DurableService (Matched Displayed)
open Hydra.WP
open Lean (Json toJson)
open Std.Async (ContextAsync EAsync)
open Std.Http (URI)

local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × JobsetRunRegistry.Run ByteArray ByteArray)
local notation "PageView" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "IssuedCmd" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray →
  Hydra.Evaluator.Journal.Attempt → Prop
local notation "AllocCmd" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray
local notation "Native" => Hydra.Agent.ExecutionAuthority.Worker UInt64 UInt64 String Hydra.Store.Realization.Bundle
  (Hydra.Completion.Evidenced.Decision ByteArray)
local notation "NativeReader" => Key → IO (Hydra.Completion.Evidenced.Observation ByteArray)

/-- Links the configured jobset's durable trigger continuation to:
1. Scheduled named-queue historical GET publication (`NamedPublication.trigger_publication`),
   binding every published row to its original enrollment, worker result,
   receiving observation, and scheduler lookup against the protected registration.
2. Gateway replacement / independent reopen recovery
   (`InvocationAllocation.independent_reopen_preserves_allocation`), preserving
   the pinned authority, replayed durable receipt, exact grant call, and
   recorded grant receipt across writer substitution. -/
public theorem web_jobset_publication
    -- (1) Durable trigger + scheduled named-queue historical GET
    {first front : Jobset.Service} {initial : DurableService}
    {wake : DurableReceipt → BaseIO Bool}
    {old current registry : Port} {issued : IssuedCmd}
    {before : Log} {pageView : PageView}
    {p n token epoch segment : String} {body bytes : ByteArray}
    {id : Nat} {replayed : Bool}
    {post get : Std.CancellationContext} {s g h : World}
    {service : RemoteService} {gateway : NamedQueue.Gateway}
    {observer : NamedPublication.Observer}
    {cfg : NamedQueue.Config} {store : Hydra.Completion.ReservedStore} {reports}
    {req : Std.Http.Request Std.Http.Body.Stream} {path : URI.Path} {query : Option URI.Query}
    (start : @Jobset.Service.trigger first = initial.trigger wake)
    (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s).val.get =
      .ok (Http.Trigger.reply (.registered id replayed)))
    (covered : Protects before initial old p n token false replayed s)
    (pages : Serves issued before (DurableService.scopeBytes (p, n)) pageView)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (DurableService.scopeBytes (p, n)) (id - 1).toUInt64 1 g =
      .ok (observe pageView (.page (DurableService.scopeBytes (p, n)) (id - 1).toUInt64 1)) h)
    (assignment : gateway.evaluation = NamedQueue.readAssignment registry cfg store reports)
    (queue : RemoteService.scheduled service = some gateway)
    (installed : RemoteService.namedPublication service = some observer)
    (ordinary : Stores.reservedPublication (RemoteService.stores service) = none)
    (route : front.run = (RemoteService.durable service).readHistory
      (RemoteService.targets service) (RemoteService.readRun service))
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (ok : ∃ response u, handleRequest front req get g = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes)
    -- (2) Independent reopen across gateway/writer replacement
    {alloc : Allocation} {history : List AllocCmd} {scope : Scope}
    {allocToken : String} {receipt : DurableReceipt}
    {pool other : EvaluationAdmission.Pool}
    {authority endpoint budget authority' endpoint' budget' startResult}
    {prod prod' : EvaluationAdmission.Producer}
    {regSvc replacement : DurableService} {regPort nextPort : Port}
    {rs rt ru rv i j k l x y z w : World} {allocForce allocReplayed : Bool}
    {beforeProm afterProm : Hydra.AuthorityPromotion.State AllocCmd}
    {promEpoch : Nat} {promView : List AllocCmd}
    {origPin gatewayPin listenerPin activePin : ByteArray}
    {firstGrant laterGrant : GrantRecovery.State UInt64 UInt64 String}
    (validToken : ¬ allocToken.trimAscii.isEmpty = true) (regUses : regSvc.Uses regPort)
    (accepted : regSvc.register scope allocToken allocForce rs =
      .ok (.accepted receipt allocReplayed) rt)
    (storedRun : ∀ run, DurableService.Recorded regSvc regPort scope allocToken allocForce allocReplayed run rs rt →
      (recover alloc history).history (DurableService.scopeBytes scope, allocToken.toUTF8) = some run)
    (protectedCalls : history <+: beforeProm.protectedLog)
    (promSteps : Relation.ReflTransGen (Provision alloc)
      (some ((Assignment.mk alloc (some origPin)).binding, beforeProm)) (some (activePin, afterProm)))
    (authorized : Authorized alloc gatewayPin listenerPin activePin)
    (served : afterProm.CanServe promEpoch promView)
    (attached : replacement.Uses nextPort)
    (lookup : nextPort.lookup (DurableService.scopeBytes scope) allocToken.toUTF8 ru =
      .ok ((recover alloc promView).history (DurableService.scopeBytes scope, allocToken.toUTF8)) rv)
    (prepared : pool.forRun authority endpoint receipt budget i = .ok prod j)
    (started : prod.start x = .ok startResult y)
    (recorded : ∀ assignment m n,
      (EvaluationAdmission.Producer.store prod).reserve prod.grant.key x = .ok () m →
      (EvaluationAdmission.Producer.store prod).grant prod.grant.key prod.grant.operation prod.grant.request m =
        .ok (.grant (.recorded (.granted assignment))) n →
      firstGrant.lookupGrantReceipt prod.grant.key prod.grant.operation prod.grant.request =
        some (.recorded (.granted assignment)))
    (advanced : Relation.ReflTransGen GrantRecovery.State.Step firstGrant laterGrant)
    (resumed : other.forRun authority' endpoint' receipt budget' k = .ok prod' l)
    (readGrant : (EvaluationAdmission.Producer.store prod').lookupGrantReceipt
        prod'.grant.key prod'.grant.operation prod'.grant.request z =
      .ok (laterGrant.lookupGrantReceipt prod'.grant.key prod'.grant.operation prod'.grant.request) w) :
    (∃ (run : Matched (p, n) token false), ∃ raw x₁ detail t u, ∃ shown : Displayed run.val,
      initial.register (p, n) token false s = .ok (.accepted run.val replayed) x₁ ∧
      initial.Recorded old (p, n) token false replayed raw s x₁ ∧
      DurableService.Decodes (p, n) token raw run.val ∧
      (wake run.val x₁).state =
        ((liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s).state ∧
      run.val.attempt.invocation.toNat = id ∧ run.val.binding.producer.historyEpoch = some epoch ∧
      (RemoteService.durable service).inventoryPage (p, n) (id - 1).toUInt64 1 g = .ok #[run.val] h ∧
      front.run p n epoch id g = .ok (some detail) t ∧
      RemoteService.readRun service run.val h = .ok shown t ∧
      detail = ⟨p, n, epoch, run.val.binding.selections, shown.val, DurableService.restartParent run.val⟩ ∧
      bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
        else toJson detail).compress.toUTF8 ∧
      ∀ (index : Nat) (build : Build) (pub : Jobset.Publication), detail.run.builds[index]? = some build →
        build.publication = some pub →
        ∃ grant selected entry w₁, gateway.evaluation run.val u = .ok (some (grant, selected)) w₁ ∧
          selected[index]? = some entry ∧
          NamedPublication.Witness gateway observer run.val grant entry build pub ∧
          ∀ (v₁ : PageView) v₂, Serves issued before (DurableService.scopeBytes (p, n)) v₁ →
            registry.lookup (DurableService.scopeBytes (p, n)) token.toUTF8 u =
              .ok (observe v₁ (.lookup (DurableService.scopeBytes (p, n)) token.toUTF8)) v₂ →
            registry.lookup (DurableService.scopeBytes (p, n)) token.toUTF8 u = .ok (some raw) v₂ ∧
            NamedPublication.Assigned cfg store reports run.val raw grant selected v₂ w₁) ∧
    (gatewayPin = origPin ∧ listenerPin = origPin ∧
      replacement.register scope allocToken allocForce ru = .ok (.accepted receipt true) rv ∧
      authority = authority' ∧ prod.grant = prod'.grant ∧ prod'.checkOpen z = .ok () w ∧
      ∃ assignment m n, (EvaluationAdmission.Producer.store prod).reserve prod.grant.key x = .ok () m ∧
        (EvaluationAdmission.Producer.store prod).grant prod.grant.key prod.grant.operation prod.grant.request m =
          .ok (.grant (.recorded (.granted assignment))) n ∧
        (EvaluationAdmission.Producer.store prod').lookupGrantReceipt
          prod.grant.key prod.grant.operation prod.grant.request z =
          .ok (some (.recorded (.granted assignment))) w) :=
  ⟨NamedPublication.trigger_publication start uses decoded taken covered pages opened page
     assignment queue installed ordinary route target method parts parsed ok,
   Hydra.SystemLaws.Web.Jobsets.InvocationAllocation.independent_reopen_preserves_allocation
     validToken regUses accepted storedRun protectedCalls promSteps authorized served attached
     lookup prepared started recorded advanced resumed readGrant⟩

/-- On the direct reserved SQLite route, a historical GET displaying any output
path establishes a joint capture for all displayed rows, while run-level
eligibility over registered jobs holds iff inventory matches, no fatal
diagnostic occurred, and one admitted interpretation supplies each job's rows. -/
public theorem web_reserved_and_eligible_publication
    {front : Jobset.Service} {service : RemoteService} {reserved : ReservedPublication}
    {req : Std.Http.Request Std.Http.Body.Stream} {p n epoch segment : String} {id : Nat}
    {path : URI.Path} {query : Option URI.Query} {ctx : Std.CancellationContext}
    {s a b : World} {tools : Hydra.Web.Jobsets.Tools}
    {cfg : Hydra.Web.Jobsets.Publication.Config} {bytes : ByteArray}
    (direct : RemoteService.scheduled service = none)
    (installed : Stores.reservedPublication (RemoteService.stores service) = some reserved)
    (route : front.run = (RemoteService.durable service).readHistory
      (RemoteService.targets service) (RemoteService.readRun service))
    (opened : Hydra.Web.Jobsets.Publication.openDestination tools cfg a =
      .ok (ReservedPublication.destination reserved) b)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (ok : ∃ response u, handleRequest front req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes)
    {Fact : Type*}
    {run : DurableReceipt} {evaluation : EvaluationStatus}
    {builds : Array Build} {accounting : DurableEvaluator.Accounting}
    {message : Option String}
    (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    {hist : Evaluation.MembershipHistory Hydra.Evaluator.Journal.Attempt Nat String (Array String)
      (List String) Hydra.Evaluator.Iets.Job Hydra.Evaluator.Iets.Diagnostic}
    {res} (recorded : hist run.attempt = some res)
    (srcEq : res.source = ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩)
    (job : List String → Hydra.Evaluator.Iets.Job)
    (regMember : ∀ nm : PublicationReads.registeredJobs run,
      res.discovery.lookup nm.val = .present (job nm.val))
    {transcript : PublicationReads.registeredJobs run → Hydra.Store.Realization.ChainObservation}
    {origin receiving : PublicationReads.registeredJobs run → Hydra.Store.PublicationEvidence.Receipt}
    (q : ∀ nm : PublicationReads.registeredJobs run,
      Hydra.Store.PublicationRefinement.Joint.Query
        (PublicationReads.request run nm.val (job nm.val)) (transcript nm) (origin nm))
    (checked : ∀ nm, PublicationReads.matchesBundle nm.val (job nm.val) (transcript nm).terminal.output? builds = true)
    (delivered : ∀ nm, Protocol.JointObservation.Delivered
      Hydra.Store.PublicationRefinement.Joint.check (q nm) (receiving nm))
    {destView : JobPublication.DestinationObservation Artifact String}
    (coherent : ∀ nm, Coherent (receiving nm).table destView.references destView.resolve destView.accepted) :
    (∃ (detail : RunDetail), ∃ t rows r receipt requests c d,
      front.run p n epoch id s = .ok (some detail) t ∧
      bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
        else toJson detail).compress.toUTF8 ∧
      (RemoteService.durable service).inventoryPage (p, n) (id - 1).toUInt64 1 s = .ok rows r ∧
      rows[0]? = some receipt ∧ receipt.binding.producer.historyEpoch = some epoch ∧
      receipt.attempt.invocation.toNat = id ∧
      (∃ all u v store, (Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
        List.Forall₂ (Publication.FromIntent store)
          (all.filter (·.1.origin.attempt == receipt.attempt)).toList requests.toList) ∧
      (ReservedPublication.destination reserved).readSelected (ReservedPublication.pool reserved)
        receipt.binding.selections requests c = .ok detail.run.builds d ∧
      ∀ build ∈ detail.run.builds, ∀ path, build.outputPath = some path →
        (∃ held tag expected start finish,
          Hydra.Store.PublicationEvidence.capture tools.nix ⟨tools.nixStore, cfg.store⟩
            ⟨cfg.destination, tag, tools.storeDir⟩ held.roots (some expected) start = .ok held finish ∧
          detail.run.builds.size = held.roots.size ∧
          ∀ (i : Nat) (h : i < detail.run.builds.size) (k : i < held.roots.size),
            detail.run.builds[i].outputPath = some held.roots[i].path ∧
            detail.run.builds[i].publication = some ⟨cfg.destination, true, none⟩) ∧
        ∀ q (r : Option (NamedResult.Result q)), q.build r ∉ detail.run.builds) ∧
    (let chosen := fun nm => (q nm).selected.result.output
     let names := fun nm => ((PublicationReads.request run nm (job nm)).names : Set String)
     let rows := fun nm => builds.toList.filter (·.selection.name == nm)
     let original : Evaluation.InputObservation Nat String (Array String) :=
       ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
     AddressedClosure.usable destView.references destView.resolve destView.accepted
       (⋃ nm, Set.range (chosen nm)) ∧
     (∀ (nm : PublicationReads.registeredJobs run) (k : names nm.val),
       destView.resolve (chosen nm k).path = some (chosen nm k) ∧
       ∀ drv path, (∃ b ∈ rows nm.val, b.selection.output = k.val ∧
         b.derivationPath = drv ∧ b.outputPath = path) ↔
         drv = (job nm.val).drvPath ∧ path = some (chosen nm k).path) ∧
     ∀ (inventory : Set (List String))
       (fatal : List String → Hydra.Evaluator.Iets.Diagnostic → Prop)
       (allowed : Evaluation.InputObservation Nat String (Array String) → Hydra.Evaluator.Iets.Job →
         Demand Fact (Hydra.Realization.Interpretation String String Artifact)) (facts : Set Fact),
       chosen ∈ (Release.published hist run.attempt res inventory fatal allowed
         Hydra.Evaluator.Iets.Job.drvPath (fun _ => none) (fun _ => []) names destView facts
         recorded).eligible (PublicationReads.registeredJobs run) ↔
         (↑(PublicationReads.registeredJobs run) : Set (List String)) = inventory ∧
         (∀ name d, res.discovery.report name = some (.error d) → ¬ fatal name d) ∧
         ∀ nm : PublicationReads.registeredJobs run, ∃ i ∈ allowed original (job nm.val) facts,
           ∀ b ∈ rows nm.val,
             i.output (job nm.val).drvPath b.selection.output = b.outputPath.bind destView.resolve) :=
  ⟨Publication.reserved_get direct installed route opened target method parts parsed ok,
   PublicationReads.run_eligible_iff success recorded srcEq job regMember q checked delivered coherent⟩

/-- Preserves published observations across gateway contention, worker
replacement, authority failover, and mutable destination renames:
1. A historical caller replay locates the protected success at its indexed
   position across worker replacement (`NativeAttribution.caller_replay`).
2. A checked full-copy failover binds the closed and restarted tables to one
   legal completion history extending the protected prefix, permanently
   fencing the former writer epoch (`failover_preserves_history_and_fences_old_writer`).
3. A mutable publication rename preserves usability and transfer of the
   retained roots iff the required closure stays accepted at the visible cut
   (`MutablePublication.Commit.at_rename`). -/
public theorem replicated_web_jobset_publication
    -- (1) Historical caller replay across worker replacement
    {first front : Jobset.Service} {old current : Port} {initial : DurableService}
    {wake : DurableReceipt → BaseIO Bool}
    {p n token epoch : String} {force replayed : Bool} {id i : Nat}
    {issued : IssuedCmd} {before : Log} {view : PageView}
    {service : RemoteService} {pool : NativeWorker.Pool} {scope : NativeWorker.DynamicScope}
    {s a b : World} {answer logs} {firstReport nextReport : IO.Error → IO Unit}
    {build : Build} {info : Jobset.Publication} {path : String}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (triggered : [.request, .response (.observed (.registered id replayed))] ∈
      callerTraces (replies first firstReport s) (.trigger p n force (some token)))
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (DurableService.scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (DurableService.scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (observe view (.page (DurableService.scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory
      (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none)
    (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (NativeWorker.Pool.config pool).dynamicScope = some scope)
    (returned : [.request, .response (.observed (some (answer, logs)))] ∈
      callerTraces (replies front nextReport a) (.run p n epoch id))
    (atIndex : answer.val.run.builds[i]? = some build)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    -- (2) Verified full-copy database failover
    {x : Transfer} {prom : VerifiedPromotion} {oldWriter freshWriter : Writer}
    {protectedAt : Position} {beforeAuth : AuthorityHandoff.State Hydra.Persistence.Call}
    {calls more : List (Hydra.ConcurrentGrants.Invocation Hydra.Persistence.Call Hydra.Persistence.Reply)}
    {boundary : Nat}
    (ok : x.check prom oldWriter freshWriter protectedAt)
    (firstCut : Cuts calls (x.earlier.map Transaction.invocation))
    (lastCut : Cuts more (x.later.map Transaction.invocation))
    (distinct : (calls.map Hydra.ConcurrentGrants.Invocation.start).Disjoint
      (more.map Hydra.ConcurrentGrants.Invocation.start))
    (started : ∀ c ∈ calls, max c.start (firstCut.point c.start) ≤ boundary)
    (later : ∀ c ∈ x.later.map Transaction.invocation, boundary ≤ lastCut.point c.start)
    (draining : beforeAuth.admission = .draining)
    (epochAtClose : oldWriter.route.epoch = beforeAuth.authority.writer.epoch)
    (complete : beforeAuth.authority.writer.observation = Transaction.calls x.earlier)
    -- (3) Mutable publication destination guard at rename
    {mutReg : Hydra.Store.Retention.Registry} {mutDest : Hydra.Fencing.Destination}
    {mutUpdate : Hydra.Fencing.Update Hydra.Store.MutablePublication.Release}
    {retained : Hydra.Store.Retention.Retained} {ms mt : World}
    (commit : Hydra.Store.MutablePublication.Commit mutReg mutDest mutUpdate retained ms mt) :
    (∃ (r : Matched (p, n) token force) (c : World),
      NativeAttribution.TriggerHistory initial old wake p n token epoch force replayed id s b c
        (RemoteService.readRun service) r answer.val (fun _ => True) ∧
      ∃ all observed row v w₁ x₁ y₁,
        (Stores.intents (RemoteService.stores service)).observe v = .ok all w₁ ∧
        NativeAttribution.AttributedRow service observed all r.val i build row ∧
        RemoteService.readUnreserved service observed row.1 row.2 x₁ = .ok build y₁ ∧
        ∀ base calls (prior : RealizationHandoff.SelectedIntent)
          (h : Hydra.Agent.NativeResult.Dispatch),
          RealizationInventory.Registered base calls (prior, h.key) →
          RealizationInventory.Reflects (ReportMaterialization.Runtime.history base calls) all →
          prior.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ →
          row = (prior, h.key) ∧
          ∀ (writer : Native) (reader : NativeReader)
            (cut : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger) (nix : System.FilePath)
            (echo : Hydra.Agent.Control.Evidence) (j k : World)
            (status : Authorized.ResolveResult) (bytes : ByteArray),
            completed cut h.key = some (.completed h (.succeeded bytes)) →
            InterpretedCompletion writer reader nix h echo status j k →
            (status = .committed ∨ status = .alreadyCommitted) →
            NativeAttribution.RetryProjection cut reader h.key j →
            NativeAttribution.GatewayProjection cut pool prior h.key x₁ →
            status = .alreadyCommitted ∧
              NativeAttribution.ReplayDisplay pool prior build path h echo bytes reader j k x₁ y₁) ∧
    (x.closed.decode = x.activated.decode ∧
      x.reopened.decode = replay (Transaction.calls x.earlier ++ Transaction.calls x.later) ∧
      InvocationHistory.Explains step History.empty (calls ++ more)
        (Transaction.calls x.earlier ++ Transaction.calls x.later) ∧
      Retains (calls ++ more) ∧
      ∃ after : AuthorityHandoff.State Hydra.Persistence.Call,
        Relation.ReflTransGen AuthorityHandoff.State.Step beforeAuth after ∧
        after.route = some freshWriter.route.epoch ∧
        after.authority.protectedLog = Transaction.calls x.earlier ++ Transaction.calls x.later ∧
        ∀ future, Relation.ReflTransGen AuthorityHandoff.State.Step after future →
          ¬ future.CanUse oldWriter.route.epoch ∧
          ∀ ep snapshot, future.CanAuthorize ep snapshot →
            Transaction.calls x.earlier ++ Transaction.calls x.later <+: snapshot) ∧
    (∃ (live : Hydra.Store.PublicationEvidence.Receipt) (rows : Hydra.Store.PublicationEvidence.Table),
      ∃ ma mb mc md stdout,
      live.roots = retained.observation.roots ∧ live.table.toList = retained.original.toList ∧
      Hydra.Store.PublicationEvidence.Command mutReg.nix mutReg.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (live.table.toList.map Prod.fst) ++ "\n"))
        stdout ma mb ∧
      Hydra.Store.PublicationEvidence.Query mutReg.nix mutReg.client
        ⟨mutReg.destination, mutDest.history, mutReg.storeDir⟩
        retained.observation.roots rows mb mc ∧
      IO.FS.writeFile ((Hydra.Store.MutablePublication.file mutReg mutDest.name).toString ++ ".new")
        (Hydra.Store.MutablePublication.encode mutReg mutDest ⟨mutUpdate.epoch, some mutUpdate.next⟩)
        mc = .ok () md ∧
      IO.FS.rename ((Hydra.Store.MutablePublication.file mutReg mutDest.name).toString ++ ".new")
        (Hydra.Store.MutablePublication.file mutReg mutDest.name) md = .ok () mt ∧
      ∀ (checked visible : JobPublication.DestinationObservation Artifact String) active,
        (∀ path row, rows[path]? = some row →
          checked.resolve path = some (row.artifact path) ∧
          checked.references (row.artifact path) = {p | p ∈ row.references}) →
        (∀ path ∈ live.table.toList.map Prod.fst, ∀ artifact,
          checked.resolve path = some artifact → artifact ∈ checked.accepted) →
        Hydra.Store.PublicationRefinement.Joint.Protected {a | a ∈ retained.observation.roots}
          active checked visible →
        Hydra.Store.PublicationRefinement.Joint.Present live visible ∧
        (AddressedClosure.usable visible.references visible.resolve visible.accepted
          {a | a ∈ retained.observation.roots} ↔
          Hydra.Store.PublicationRefinement.Joint.required live ⊆ visible.accepted) ∧
        (JobPublication.Transfer (Hydra.Store.PublicationRefinement.recordedView live.table) visible
          {a | a ∈ retained.observation.roots} ↔
          Hydra.Store.PublicationRefinement.Joint.required live ⊆ visible.accepted)) :=
  ⟨NativeAttribution.caller_replay start uses triggered covered serving opened page route
     direct unreserved worker dynamic returned atIndex publication advertised,
   Hydra.SystemLaws.Execution.BackendSubstitution.failover_preserves_history_and_fences_old_writer
     ok firstCut lastCut distinct started later draining epochAtClose complete,
   Hydra.Store.MutablePublication.Commit.at_rename commit⟩

/-- Across gateway/listener replacement, a policy-authorized promotion replays
the original durable trigger receipt, matches the exact grant call, and
preserves the recorded grant receipt on reopening. -/
public theorem replicated_trigger_and_allocation_recovery
    {a : Allocation} {history : List AllocCmd} {scope : Scope} {token : String}
    {receipt : DurableReceipt} {pool other : EvaluationAdmission.Pool}
    {authority endpoint budget authority' endpoint' budget' startResult}
    {p q : EvaluationAdmission.Producer} {i j k l x y z w : World}
    {service replacement : DurableService} {registry next : Port}
    {s t u v : World} {force replayed : Bool}
    {before after : Hydra.AuthorityPromotion.State AllocCmd} {epoch : Nat}
    {view : List AllocCmd} {original gateway listener pin : ByteArray}
    {first later : GrantRecovery.State UInt64 UInt64 String}
    (valid : ¬ token.trimAscii.isEmpty = true) (uses : service.Uses registry)
    (accepted : service.register scope token force s = .ok (.accepted receipt replayed) t)
    (stored : ∀ run, DurableService.Recorded service registry scope token force replayed run s t →
      (recover a history).history (DurableService.scopeBytes scope, token.toUTF8) = some run)
    (protectedCalls : history <+: before.protectedLog)
    (steps : Relation.ReflTransGen (Provision a)
      (some ((Assignment.mk a (some original)).binding, before)) (some (pin, after)))
    (authorized : Authorized a gateway listener pin) (served : after.CanServe epoch view)
    (attached : replacement.Uses next)
    (lookup : next.lookup (DurableService.scopeBytes scope) token.toUTF8 u =
      .ok ((recover a view).history (DurableService.scopeBytes scope, token.toUTF8)) v)
    (prepared : pool.forRun authority endpoint receipt budget i = .ok p j)
    (started : p.start x = .ok startResult y)
    (recorded : ∀ assignment m n,
      (EvaluationAdmission.Producer.store p).reserve p.grant.key x = .ok () m →
      (EvaluationAdmission.Producer.store p).grant p.grant.key p.grant.operation p.grant.request m =
        .ok (.grant (.recorded (.granted assignment))) n →
      first.lookupGrantReceipt p.grant.key p.grant.operation p.grant.request =
        some (.recorded (.granted assignment)))
    (advanced : Relation.ReflTransGen GrantRecovery.State.Step first later)
    (resumed : other.forRun authority' endpoint' receipt budget' k = .ok q l)
    (read : (EvaluationAdmission.Producer.store q).lookupGrantReceipt q.grant.key q.grant.operation q.grant.request z =
      .ok (later.lookupGrantReceipt q.grant.key q.grant.operation q.grant.request) w) :
    gateway = original ∧ listener = original ∧
      replacement.register scope token force u = .ok (.accepted receipt true) v ∧
      authority = authority' ∧ p.grant = q.grant ∧ q.checkOpen z = .ok () w ∧
      ∃ assignment m n, (EvaluationAdmission.Producer.store p).reserve p.grant.key x = .ok () m ∧
        (EvaluationAdmission.Producer.store p).grant p.grant.key p.grant.operation p.grant.request m =
          .ok (.grant (.recorded (.granted assignment))) n ∧
        (EvaluationAdmission.Producer.store q).lookupGrantReceipt p.grant.key p.grant.operation p.grant.request z =
          .ok (some (.recorded (.granted assignment))) w :=
  Hydra.SystemLaws.Web.Jobsets.InvocationAllocation.independent_reopen_preserves_allocation
    valid uses accepted stored protectedCalls steps authorized served attached lookup
    prepared started recorded advanced resumed read

end Hydra.Web.Jobsets.WorkflowRefinement
