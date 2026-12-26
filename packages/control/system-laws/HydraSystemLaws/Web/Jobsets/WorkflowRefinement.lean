module

public import HydraSystemLaws.Web.Jobsets.NamedPublication.History
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination
public import HydraSystemLaws.Web.Jobsets.PublicationReads
public import HydraWebGatewayLaws.Jobsets.InvocationAllocationRefinement
public import HydraSystemLaws.Execution.BackendSubstitution
public import HydraSystemLaws.Store.PublicationRefinement.Joint

/-!
# Web jobset publication and replication refinement

Composes:
- `web_jobset_publication` and `web_reserved_and_eligible_publication`
  for Blueprint claim `web-jobset-publication`.

(The former disjoint 3-way wrapper `replicated_web_jobset_publication` and its
duplicate alias `replicated_trigger_and_allocation_recovery` were removed
because `NativeAttribution.caller_replay`, `BackendSubstitution.failover_preserves_history_and_fences_old_writer`,
and `MutablePublication.Commit.at_rename` operate on incompatible state types;
Blueprint claim `replicated-web-jobset-publication` should pin those three
component theorems directly.)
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
   (`InvocationAllocation.independent_reopen_preserves_allocation`), unified on
   the exact same scope `(p, n)`, token `token`, triggered receipt `run.val`,
   initial service/port `(initial, old)`, and reopened port `current`. -/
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
    -- (2) Independent reopen across gateway/writer replacement on the same (p, n), token, run.val, initial, old, current
    {alloc : Allocation} {history : List AllocCmd}
    {pool other : EvaluationAdmission.Pool}
    {authority endpoint budget authority' endpoint' budget' startResult}
    {prod prod' : EvaluationAdmission.Producer}
    {ru rv i j k l x y z w : World}
    {beforeProm afterProm : Hydra.AuthorityPromotion.State AllocCmd}
    {promEpoch : Nat} {promView : List AllocCmd}
    {origPin gatewayPin listenerPin activePin : ByteArray}
    {firstGrant laterGrant : GrantRecovery.State UInt64 UInt64 String}
    (validToken : ¬ token.trimAscii.isEmpty = true)
    (storedRun : Matched (p, n) token false → ∀ (x₁ : World) rawRun,
      DurableService.Recorded initial old (p, n) token false replayed rawRun s x₁ →
      (recover alloc history).history (DurableService.scopeBytes (p, n), token.toUTF8) = some rawRun)
    (protectedCalls : history <+: beforeProm.protectedLog)
    (promSteps : Relation.ReflTransGen (Provision alloc)
      (some ((Assignment.mk alloc (some origPin)).binding, beforeProm)) (some (activePin, afterProm)))
    (authorized : Authorized alloc gatewayPin listenerPin activePin)
    (served : afterProm.CanServe promEpoch promView)
    (lookup : current.lookup (DurableService.scopeBytes (p, n)) token.toUTF8 ru =
      .ok ((recover alloc promView).history (DurableService.scopeBytes (p, n), token.toUTF8)) rv)
    (prepared : ∀ (r : Matched (p, n) token false),
      pool.forRun authority endpoint r.val budget i = .ok prod j)
    (started : prod.start x = .ok startResult y)
    (recorded : ∀ assignment m n,
      (EvaluationAdmission.Producer.store prod).reserve prod.grant.key x = .ok () m →
      (EvaluationAdmission.Producer.store prod).grant prod.grant.key prod.grant.operation prod.grant.request m =
        .ok (.grant (.recorded (.granted assignment))) n →
      firstGrant.lookupGrantReceipt prod.grant.key prod.grant.operation prod.grant.request =
        some (.recorded (.granted assignment)))
    (advanced : Relation.ReflTransGen GrantRecovery.State.Step firstGrant laterGrant)
    (resumed : ∀ (r : Matched (p, n) token false),
      other.forRun authority' endpoint' r.val budget' k = .ok prod' l)
    (readGrant : (EvaluationAdmission.Producer.store prod').lookupGrantReceipt
        prod'.grant.key prod'.grant.operation prod'.grant.request z =
      .ok (laterGrant.lookupGrantReceipt prod'.grant.key prod'.grant.operation prod'.grant.request) w) :
    ∃ (run : Matched (p, n) token false), ∃ raw x₁ detail t u, ∃ shown : Displayed run.val,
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
      (∀ (index : Nat) (build : Build) (pub : Jobset.Publication), detail.run.builds[index]? = some build →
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
        (RemoteService.durable service).register (p, n) token false ru = .ok (.accepted run.val true) rv ∧
        authority = authority' ∧ prod.grant = prod'.grant ∧ prod'.checkOpen z = .ok () w ∧
        ∃ assignment m n, (EvaluationAdmission.Producer.store prod).reserve prod.grant.key x = .ok () m ∧
          (EvaluationAdmission.Producer.store prod).grant prod.grant.key prod.grant.operation prod.grant.request m =
            .ok (.grant (.recorded (.granted assignment))) n ∧
          (EvaluationAdmission.Producer.store prod').lookupGrantReceipt
            prod.grant.key prod.grant.operation prod.grant.request z =
            .ok (some (.recorded (.granted assignment))) w) := by
  obtain ⟨run, raw, x₁, detail, t, u, shown, hreg, hrec, hdec, hwake, hid, hepoch,
    hinv, hrun, hread, hdetail, hbytes, hpub⟩ :=
    NamedPublication.trigger_publication start uses decoded taken covered pages opened page
      assignment queue installed ordinary route target method parts parsed ok
  have hreopen :=
    Hydra.SystemLaws.Web.Jobsets.InvocationAllocation.independent_reopen_preserves_allocation
      validToken uses hreg (storedRun run x₁) protectedCalls promSteps authorized served opened
      lookup (prepared run) started recorded advanced (resumed run) readGrant
  exact ⟨run, raw, x₁, detail, t, u, shown, hreg, hrec, hdec, hwake, hid, hepoch,
    hinv, hrun, hread, hdetail, hbytes, hpub, hreopen⟩

/-- On the direct reserved SQLite route, a historical GET displaying any output
path establishes a joint capture for all displayed rows, and for that exact
`receipt` and `detail.run.builds` run-level eligibility over registered jobs
holds iff inventory matches, no fatal diagnostic occurred, and one admitted
interpretation supplies each job's rows. -/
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
    {hist : Evaluation.MembershipHistory Hydra.Evaluator.Journal.Attempt Nat String (Array String)
      (List String) Hydra.Evaluator.Iets.Job Hydra.Evaluator.Iets.Diagnostic}
    (job : List String → Hydra.Evaluator.Iets.Job)
    {destView : JobPublication.DestinationObservation Artifact String}
    (eligibleEvidence : ∀ (detail : RunDetail) (receipt : DurableReceipt),
      detail.run.status = .succeeded →
      ∃ (evaluation : EvaluationStatus) (accounting : DurableEvaluator.Accounting)
        (message : Option String) (res : _), hist receipt.attempt = some res ∧
        ∃ (transcript : PublicationReads.registeredJobs receipt → Hydra.Store.Realization.ChainObservation)
        (origin receiving : PublicationReads.registeredJobs receipt → Hydra.Store.PublicationEvidence.Receipt)
        (q : ∀ nm : PublicationReads.registeredJobs receipt,
          Hydra.Store.PublicationRefinement.Joint.Query
            (PublicationReads.request receipt nm.val (job nm.val)) (transcript nm) (origin nm)),
        (displayRun receipt evaluation detail.run.builds accounting message).val.status = .succeeded ∧
        res.source = ⟨receipt.attempt.invocation.toNat, receipt.binding.source, receipt.binding.arguments⟩ ∧
        (∀ nm : PublicationReads.registeredJobs receipt,
          res.discovery.lookup nm.val = .present (job nm.val)) ∧
        (∀ nm, PublicationReads.matchesBundle nm.val (job nm.val)
          (transcript nm).terminal.output? detail.run.builds = true) ∧
        (∀ nm, Protocol.JointObservation.Delivered
          Hydra.Store.PublicationRefinement.Joint.check (q nm) (receiving nm)) ∧
        (∀ nm, Coherent (receiving nm).table destView.references destView.resolve destView.accepted)) :
    ∃ (detail : RunDetail), ∃ t rows r receipt requests c d,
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
      (∀ build ∈ detail.run.builds, ∀ path, build.outputPath = some path →
        (∃ held tag expected start finish,
          Hydra.Store.PublicationEvidence.capture tools.nix ⟨tools.nixStore, cfg.store⟩
            ⟨cfg.destination, tag, tools.storeDir⟩ held.roots (some expected) start = .ok held finish ∧
          detail.run.builds.size = held.roots.size ∧
          ∀ (i : Nat) (h : i < detail.run.builds.size) (k : i < held.roots.size),
            detail.run.builds[i].outputPath = some held.roots[i].path ∧
            detail.run.builds[i].publication = some ⟨cfg.destination, true, none⟩) ∧
        ∀ q (r : Option (NamedResult.Result q)), q.build r ∉ detail.run.builds) ∧
      (detail.run.status = .succeeded →
        ∃ (res : _) (recorded : hist receipt.attempt = some res)
          (transcript : PublicationReads.registeredJobs receipt → Hydra.Store.Realization.ChainObservation)
          (origin receiving : PublicationReads.registeredJobs receipt → Hydra.Store.PublicationEvidence.Receipt)
          (q : ∀ nm : PublicationReads.registeredJobs receipt,
            Hydra.Store.PublicationRefinement.Joint.Query
              (PublicationReads.request receipt nm.val (job nm.val)) (transcript nm) (origin nm)),
          let chosen := fun nm => (q nm).selected.result.output
          let names := fun nm => ((PublicationReads.request receipt nm (job nm)).names : Set String)
          let brows := fun nm => detail.run.builds.toList.filter (·.selection.name == nm)
          let original : Evaluation.InputObservation Nat String (Array String) :=
            ⟨receipt.attempt.invocation.toNat, receipt.binding.source, receipt.binding.arguments⟩
          AddressedClosure.usable destView.references destView.resolve destView.accepted
            (⋃ nm, Set.range (chosen nm)) ∧
          (∀ (nm : PublicationReads.registeredJobs receipt) (k : names nm.val),
            destView.resolve (chosen nm k).path = some (chosen nm k) ∧
            ∀ drv path, (∃ b ∈ brows nm.val, b.selection.output = k.val ∧
              b.derivationPath = drv ∧ b.outputPath = path) ↔
              drv = (job nm.val).drvPath ∧ path = some (chosen nm k).path) ∧
          ∀ (inventory : Set (List String))
            (fatal : List String → Hydra.Evaluator.Iets.Diagnostic → Prop)
            (allowed : Evaluation.InputObservation Nat String (Array String) → Hydra.Evaluator.Iets.Job →
              Demand Fact (Hydra.Realization.Interpretation String String Artifact)) (facts : Set Fact),
            chosen ∈ (Release.published hist receipt.attempt res inventory fatal allowed
              Hydra.Evaluator.Iets.Job.drvPath (fun _ => none) (fun _ => []) names destView facts
              recorded).eligible (PublicationReads.registeredJobs receipt) ↔
              (↑(PublicationReads.registeredJobs receipt) : Set (List String)) = inventory ∧
              (∀ name d, res.discovery.report name = some (.error d) → ¬ fatal name d) ∧
              ∀ nm : PublicationReads.registeredJobs receipt, ∃ i ∈ allowed original (job nm.val) facts,
                ∀ b ∈ brows nm.val,
                  i.output (job nm.val).drvPath b.selection.output = b.outputPath.bind destView.resolve) := by
  obtain ⟨detail, t, rows, r, receipt, requests, c, d, hrun, hbytes, hinv, hrow, hepoch,
    hid, hintents, hsel, hcap⟩ :=
    Publication.reserved_get direct installed route opened target method parts parsed ok
  refine ⟨detail, t, rows, r, receipt, requests, c, d, hrun, hbytes, hinv, hrow, hepoch,
    hid, hintents, hsel, hcap, fun hsucc => ?_⟩
  obtain ⟨evaluation, accounting, message, res, recorded, transcript, origin, receiving, q,
    hdisp, srcEq, regMember, checked, delivered, coherent⟩ :=
    eligibleEvidence detail receipt hsucc
  refine ⟨res, recorded, transcript, origin, receiving, q, ?_⟩
  exact PublicationReads.run_eligible_iff
    hdisp recorded srcEq job regMember q checked delivered coherent

end Hydra.Web.Jobsets.WorkflowRefinement
