module

public import HydraSystemLaws.Web.Jobsets.WorkflowRefinement
public import HydraSystemLaws.Queue.DurableQueue.HeldService
public import HydraSystemLaws.Execution.Promotion.PartitionFence
public import HydraSystemLaws.Delivery.NamedDelivery.DeploymentRefinement
public import HydraSystemLaws.Execution.BackendSubstitution

/-!
# Replicated jobset service refinement

Composes replicated web jobset publication (`replicated_web_jobset_publication`),
partition-promotion fencing (`PartitionFence.check_sound`), maximal-execution
scheduler progress and expiry/fulfillment distinction
(`HeldService.Progress.class_resolution_or_fulfillment`), and unacknowledged
delivery replay (`NamedDelivery.DeploymentRefinement.deployment_refinement`) for
Blueprint claim `replicated-jobset-service`.
-/

namespace Hydra.Execution.ReplicatedJobsetService

open Cslib Filter
open Hydra.CausalAdmission
open Hydra.Completion
open Hydra.Completion.Promotion (Request Fence Position VerifiedPromotion)
open Hydra.Completion.Promotion.PartitionFence (Cut Exclusion check)
open Hydra.ConcurrentGrants (Invocation)
open Hydra.Controller
open Hydra.Controller.HeldService
open Hydra.Controller.HeldService.Progress
open Hydra.Controller.NamedDelivery
open Hydra.Controller.NamedDelivery.DeploymentRefinement
open Hydra.Jobset
open Hydra.Persistence
open Hydra.Persistence.Failover
open Hydra.Persistence.Sql (Cuts)
open Hydra.Protocol.JobsetGateway (callerTraces replies)
open Hydra.Protocol.JobsetRegistryRead (observe)
open Hydra.Protocol.NamedDelivery
open Hydra.Scheduler
open Hydra.StandingObligation
open Hydra.Store
open Hydra.Store.NamedReceipt
open Hydra.Store.PublicationEvidence (Artifact Coherent)
open Hydra.Web.Http.Observation
open Hydra.Web.Http.ReadRecovery
open Hydra.Web.Jobsets
open Hydra.Web.Jobsets.WorkflowRefinement
open Hydra.WP

local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × JobsetRunRegistry.Run ByteArray ByteArray)
local notation "PageView" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "IssuedCmd" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray) ByteArray ByteArray →
  Hydra.Evaluator.Journal.Attempt → Prop

/-- After control-plane host loss with explicit surviving authorities, fence
evidence, fair retry, and compatible capacity windows:
1. Partition promotion accepts a fence only by joining the frozen
   acknowledgement cut and durable writer exclusion for the exact request
   (`PartitionFence.check_sound`).
2. Replicated web jobset publication preserves the indexed caller replay across
   worker replacement, binds the full-copy failover history while permanently
   fencing the old writer epoch, and guards mutable destination renames
   (`replicated_web_jobset_publication`).
3. Every outstanding request in a promised class either lapses cleanly on
   expiry (no fabricated acknowledgement) or reaches first-fit selection,
   preparation, and settled live dispatch before every terminal cut
   (`HeldService.Progress.class_resolution_or_fulfillment`).
4. Replay of unacknowledged named deliveries recovers a confirmation matching
   the original decoded claim across direct local, unary gRPC, and
   observation-only restart reads (`deployment_refinement`). -/
public theorem replicated_jobset_service
    -- (1) Partition promotion fence soundness
    {fenceReq : Hydra.Completion.Promotion.Request} {cut : Cut} {excluded : Option Exclusion} {fence : Fence}
    (fenceOk : check fenceReq cut excluded = some fence)
    -- (2) Replicated web jobset publication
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
    {x : Failover.Transfer} {prom : VerifiedPromotion} {oldWriter freshWriter : Writer}
    {protectedAt : Position} {beforeAuth : AuthorityHandoff.State Hydra.Persistence.Call}
    {calls more : List (Invocation Hydra.Persistence.Call Hydra.Persistence.Reply)} {boundary : Nat}
    (ok : x.check prom oldWriter freshWriter protectedAt)
    (firstCut : Cuts calls (x.earlier.map Transaction.invocation))
    (lastCut : Cuts more (x.later.map Transaction.invocation))
    (distinct : (calls.map Invocation.start).Disjoint (more.map Invocation.start))
    (started : ∀ c ∈ calls, max c.start (firstCut.point c.start) ≤ boundary)
    (later : ∀ c ∈ x.later.map Transaction.invocation, boundary ≤ lastCut.point c.start)
    (draining : beforeAuth.admission = .draining)
    (epochAtClose : oldWriter.route.epoch = beforeAuth.authority.writer.epoch)
    (complete : beforeAuth.authority.writer.observation = Transaction.calls x.earlier)
    {mutReg : Store.Retention.Registry} {mutDest : Hydra.Fencing.Destination}
    {mutUpdate : Hydra.Fencing.Update Store.MutablePublication.Release}
    {retained : Store.Retention.Retained} {ms mt : World}
    (commit : Store.MutablePublication.Commit mutReg mutDest mutUpdate retained ms mt)
    -- (3) Scheduler progress (expiry vs fulfillment)
    {Occurrence Work : Type*}
    (policy : Policy Occurrence Work)
    (journal : Hydra.Semantics.TwoStageLedger.Journal (Key × Occurrence))
    (now : Nat) (active : Set Key) (work : Work)
    (batch : Set (Key × Occurrence)) (occKey : Key) (occ : Occurrence)
    (selectedOcc : (occKey, occ) ∈ batch) (unpaid : (occKey, occ) ∉ journal.acknowledged)
    {S L R : Type} [Fintype R] {ts : Cslib.LTS S L} {states : Cslib.ωSequence S}
    {labels : Cslib.ωSequence L} {admView : Admission.Projection S L R}
    {sn : Nat} {si : Fin (sn + 1)} {snapshots : Nat → Snapshot}
    (run : Maximal ts states labels)
    (w : Visits.Watch si snapshots) (kind : w.kind = .realization)
    (next : S → Nat) (pending : S → Prop)
    (fair : (Admission.registration w next pending).Fair
      (fun t => (w.page t).visits w.rank) ts states labels)
    (window : ts.OmegaExecution states labels → (∀ j, pending (states j)) →
      ∃ start ≥ next (states 0), ∀ t, start ≤ t → t ≤ start + (w.page start).delay w.rank →
        Visits.Step w.rank (w.page t) (w.page (t + 1)) ∧
        (Admission.registration w next pending).eligible t)
    (key : Key) (reqWork : Hydra.CausalAdmission.Work)
    (operation workerFn : Nat → Snapshot.Alternative → Nat)
    (prepare : ∀ j, Reached ts states labels (j + 1) →
      Hydra.CausalAdmission.FirstSince 0 (Admission.Wins w next pending states) j →
      let t := next (states j)
      ∀ p, (snapshots (Visits.slot si t)).plan = .ok p →
      ∀ a ∈ (w.offers t).toList, Snapshot.Selection.mk w.id .realization a ∈ p.selected →
        let c : Hydra.CausalAdmission.Candidate := ⟨key, operation t a, workerFn t a, reqWork⟩
        Admission.Fair ts states labels admView (j + 1) c (snapshots (Visits.slot si t)) p
          ⟨w.id, .realization, a⟩)
    -- (4) Unacknowledged named delivery replay
    {endpoint : Hydra.Transport.Grpc.Endpoint} {order : Order}
    {delReg remote : Store.Retention.Registry} {originClient srcClient : Hydra.Store.Nix.Client}
    {da db dc dd s₁ t₁ dx dy di dj s₂ t₂ : World}
    {call peer : Hydra.Controller.NamedDelivery.Call} {dq echoed echo : NamedDelivery.Request}
    {report reply restartReport : Lean.Json} {limit budget : Nat}
    {reference : String} {root : Artifact} {delRoute : NamedPublication.Route}
    {publish : NamedDelivery.Publish} {delState : System.FilePath}
    {directRoute : Option NamedDelivery.Command.DirectRoute} {initJson : Lean.Json}
    (delOpened : Hydra.Store.NamedReceipt.Receiver.openCall order delReg originClient da = .ok call db)
    (delAlso : Hydra.Store.NamedReceipt.Receiver.openCall order remote srcClient dc = .ok peer dd)
    (action : dq.action = .install)
    (directOk : call dq s₁ = .ok ⟨echoed, .confirmed report⟩ t₁)
    (grpcRet : NamedDelivery.Grpc.client endpoint limit dq di = .ok ⟨echo, .confirmed reply⟩ dj)
    (grpcDec : NamedDelivery.Grpc.decodeRequest limit (NamedDelivery.Grpc.encodeRequest dq) = some dq)
    (pairedGrpc : NamedDelivery.Grpc.handle limit peer (NamedDelivery.Grpc.encodeRequest dq) dx =
      .ok (NamedDelivery.Grpc.encodeReply ⟨echo, .confirmed reply⟩, .ok) dy)
    (captured : NamedPublication.Capture delReg order reference root)
    (pairedRoute : delRoute.Paired delReg order reference)
    (firstConf : order.checkReport initJson = .ok reference)
    (stable : ∀ prior u v, NamedDelivery.Issue.ReadConfirmation order directRoute delState prior u v →
      prior = initJson)
    (restarted : NamedDelivery.Command.run order delState true (delRoute.call budget) publish
      directRoute s₂ = .ok restartReport t₂) :
    -- (1) Fence soundness
    (cut.request = fenceReq ∧ excluded = some ⟨fenceReq⟩ ∧
      fence = ⟨fenceReq, cut.watermark⟩ ∧ fence.watermark.Covers fenceReq.watermark) ∧
    -- (2) Replicated web publication + failover + mutable rename guard
    ((∃ (r : DurableService.Matched (p, n) token force) (c : World),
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
          ∀ (writer : Hydra.Agent.ExecutionAuthority.Worker UInt64 UInt64 String
                Hydra.Store.Realization.Bundle (Hydra.Completion.Evidenced.Decision ByteArray))
            (reader : Key → IO (Hydra.Completion.Evidenced.Observation ByteArray))
            (cut : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger) (nix : System.FilePath)
            (echo : Hydra.Agent.Control.Evidence) (j k : World)
            (status : Authorized.ResolveResult) (bytes : ByteArray),
            Hydra.Agent.ExecutionAuthority.CompletionHistory.completed cut h.key =
              some (.completed h (.succeeded bytes)) →
            Hydra.Agent.Grpc.InterpretedCompletion writer reader nix h echo status j k →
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
    (∃ (live : Store.PublicationEvidence.Receipt) (rows : Store.PublicationEvidence.Table),
      ∃ ma mb mc md stdout,
      live.roots = retained.observation.roots ∧ live.table.toList = retained.original.toList ∧
      Store.PublicationEvidence.Command mutReg.nix mutReg.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (live.table.toList.map Prod.fst) ++ "\n"))
        stdout ma mb ∧
      Store.PublicationEvidence.Query mutReg.nix mutReg.client
        ⟨mutReg.destination, mutDest.history, mutReg.storeDir⟩
        retained.observation.roots rows mb mc ∧
      IO.FS.writeFile ((Store.MutablePublication.file mutReg mutDest.name).toString ++ ".new")
        (Store.MutablePublication.encode mutReg mutDest ⟨mutUpdate.epoch, some mutUpdate.next⟩)
        mc = .ok () md ∧
      IO.FS.rename ((Store.MutablePublication.file mutReg mutDest.name).toString ++ ".new")
        (Store.MutablePublication.file mutReg mutDest.name) md = .ok () mt ∧
      ∀ (checked visible : JobPublication.DestinationObservation Artifact String) active,
        (∀ path row, rows[path]? = some row →
          checked.resolve path = some (row.artifact path) ∧
          checked.references (row.artifact path) = {p | p ∈ row.references}) →
        (∀ path ∈ live.table.toList.map Prod.fst, ∀ artifact,
          checked.resolve path = some artifact → artifact ∈ checked.accepted) →
        Store.PublicationRefinement.Joint.Protected {a | a ∈ retained.observation.roots}
          active checked visible →
        Store.PublicationRefinement.Joint.Present live visible ∧
        (AddressedClosure.usable visible.references visible.resolve visible.accepted
          {a | a ∈ retained.observation.roots} ↔
          Store.PublicationRefinement.Joint.required live ⊆ visible.accepted) ∧
        (JobPublication.Transfer (Store.PublicationRefinement.recordedView live.table) visible
          {a | a ∈ retained.observation.roots} ↔
          Store.PublicationRefinement.Joint.required live ⊆ visible.accepted))) ∧
    -- (3) Scheduler progress (expiry vs fulfillment)
    (((∀ k x, ((k, x), work) ∈ policy.supports → policy.expires (k, x) ≤ now) →
      (occKey, occ) ∈ (journal.record batch).recover.pending ∧
      work ∉ (owing policy (journal.record batch) now).image active) ∧
    (∃ j, Reached ts states labels (j + 1) ∧
      Hydra.CausalAdmission.FirstSince 0 (Admission.Wins w next pending states) j ∧
      let t := next (states j)
      ∃ p, (snapshots (Visits.slot si t)).plan = .ok p ∧
      ∃ a ∈ (w.offers t).toList, Snapshot.Selection.mk w.id .realization a ∈ p.selected ∧
      let c : Hydra.CausalAdmission.Candidate := ⟨key, operation t a, workerFn t a, reqWork⟩
      (admView.focus (states (j + 1))).caller = .pending c.call ∧
      ∃ k ≥ j + 1, Reached ts states labels (k + 1) ∧
        admView.contact (labels k) = .observed ∧
        (∀ m, ts.IsTerminal (states m) → k < m) ∧
        let final := admView.focus (states (k + 1))
        final.caller = .settled c.call (.granted 0) ∧
        final.authority.completion.records (c.key, c.operation) =
          some ⟨c.call.request, .granted 0⟩ ∧
        final.authority.completion.pendingDispatch c.key =
          some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩ ∧
        (c.key, 0) ∈ final.authority.reservation.held)) ∧
    -- (4) Unacknowledged delivery replay confirmation
    (echoed = dq ∧ echo = dq ∧ (dq.order == order) = true ∧ dq.check.isOk = true ∧
      ∃ (actual : Lean.Json) (claim : Claim),
        order.check = .ok claim ∧ claim.root = root ∧
        delReg.destination = claim.destination ∧
        delReg.directory.toString = order.directory ∧
        peer dq dx = .ok ⟨dq, .confirmed actual⟩ dy ∧
        NamedDelivery.Grpc.Received endpoint limit dq
          (NamedDelivery.Grpc.encodeReply ⟨dq, .confirmed actual⟩) ∧
        (reply == actual) = true ∧
        (∃ left right : Confirmed claim,
          NamedReceipt.encode left.retained = .ok report ∧
          NamedReceipt.encode right.retained = .ok actual ∧
          (Handoff.answer left).subject = (Handoff.answer right).subject ∧
          ∀ path : String,
            left.retained.original[path]? = right.retained.original[path]? ∧
            left.retained.observation.table[path]? = right.retained.observation.table[path]?) ∧
        Hydra.Store.NamedReceipt.Receiver.CacheInstallation order claim delReg originClient report s₁ t₁ ∧
        (∃ result : Confirmed claim,
          NamedReceipt.encode result.retained = .ok report ∧
          result.retained.handle.directory = delReg.directory.toString ∧
          ∃ p u v w stdout before live,
            Store.PublicationEvidence.capture delReg.nix delReg.client
              ⟨delReg.destination, (Handoff.answer result).tag, delReg.storeDir⟩
              #[claim.root] (some result.retained.original) p =
              .ok result.retained.observation w ∧
            Store.PublicationEvidence.Query delReg.nix delReg.client
              ⟨delReg.destination, (Handoff.answer result).tag, delReg.storeDir⟩
              #[claim.root] before p u ∧
            Store.PublicationEvidence.sameObservation before result.retained.observation.table = true ∧
            Store.PublicationEvidence.Command delReg.nix delReg.client #["store", "verify", "--stdin"]
              (some (String.intercalate "\n" (claim.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
            Store.PublicationEvidence.Query delReg.nix delReg.client
              ⟨delReg.destination, (Handoff.answer result).tag, delReg.storeDir⟩
              #[claim.root] live v w ∧
            Store.PublicationRefinement.recordedView live =
              Store.PublicationRefinement.recordedView claim.table ∧
            ∀ worker receiver : JobPublication.DestinationObservation Artifact String,
              Coherent claim.table worker.references worker.resolve worker.accepted →
              (∀ path row, live[path]? = some row →
                receiver.resolve path = some (row.artifact path) ∧
                receiver.references (row.artifact path) = {r | r ∈ row.references}) →
              (∀ path ∈ claim.table.toList.map Prod.fst, ∀ artifact,
                receiver.resolve path = some artifact → artifact ∈ receiver.accepted) →
              JobPublication.Transfer worker receiver {claim.root}) ∧
        (∃ r₁ r₂, NamedDelivery.Issue.ReadConfirmation order directRoute delState initJson r₁ r₂ ∧
          ∃ (retry publicRead : Confirmed claim), ∃ u₁ v₁ x₁ y₁ earlier later k₁ k₂,
            NamedReceipt.observe claim delReg reference u₁ = .ok retry v₁ ∧
            NamedReceipt.observe claim delReg reference x₁ = .ok publicRead y₁ ∧
            retry.retained.handle = publicRead.retained.handle ∧
            Store.PublicationRefinement.Joint.VerifiedRead delReg earlier retry.retained k₁ ∧
            Store.PublicationRefinement.Joint.VerifiedRead delReg later publicRead.retained k₂ ∧
            ∀ (previous view : JobPublication.DestinationObservation Artifact String),
              Store.PublicationRefinement.Joint.Interprets delReg earlier retry.retained k₁ previous →
              Store.PublicationRefinement.Joint.Interprets delReg later publicRead.retained k₂ view →
              Hydra.Availability.referenceClosure view.resolved.refersTo {root} =
                Hydra.Availability.referenceClosure previous.resolved.refersTo {root} ∧
              ∀ lost, Hydra.Availability.usable view.resolved.refersTo (view.accepted \ lost) {root} ↔
                Disjoint (Hydra.Availability.referenceClosure previous.resolved.refersTo {root}) lost)) :=
  ⟨Hydra.Completion.Promotion.PartitionFence.check_sound fenceOk,
   replicated_web_jobset_publication start uses triggered covered serving opened page route
     direct unreserved worker dynamic returned atIndex publication advertised
     ok firstCut lastCut distinct started later draining epochAtClose complete commit,
   class_resolution_or_fulfillment policy journal now active work batch occKey occ selectedOcc unpaid
     run w kind next pending fair window key reqWork operation workerFn prepare,
   deployment_refinement delOpened delAlso action directOk grpcRet grpcDec pairedGrpc
     captured pairedRoute firstConf stable restarted⟩

/-- After host loss with a verified fence and full-copy failover, the former
writer epoch is permanently fenced and the surviving evaluator and worker
service fresh work to confirmed terminal decisions preserved across all later
extensions. -/
public theorem surviving_service_accepts_fresh_and_fences_old
    {fenceReq : Hydra.Completion.Promotion.Request} {cut : Cut} {excluded : Option Exclusion} {fence : Fence}
    (fenceOk : check fenceReq cut excluded = some fence)
    {x : Failover.Transfer} {prom : VerifiedPromotion} {oldWriter freshWriter : Writer}
    {protectedAt : Position} {beforeAuth : AuthorityHandoff.State Hydra.Persistence.Call}
    {calls more : List (Invocation Hydra.Persistence.Call Hydra.Persistence.Reply)} {boundary : Nat}
    (ok : x.check prom oldWriter freshWriter protectedAt)
    (firstCut : Cuts calls (x.earlier.map Transaction.invocation))
    (lastCut : Cuts more (x.later.map Transaction.invocation))
    (distinct : (calls.map Invocation.start).Disjoint (more.map Invocation.start))
    (started : ∀ c ∈ calls, max c.start (firstCut.point c.start) ≤ boundary)
    (later : ∀ c ∈ x.later.map Transaction.invocation, boundary ≤ lastCut.point c.start)
    (draining : beforeAuth.admission = .draining)
    (epochAtClose : oldWriter.route.epoch = beforeAuth.authority.writer.epoch)
    (complete : beforeAuth.authority.writer.observation = Transaction.calls x.earlier)
    {Se Le Ke : Type} [LinearOrder Ke] {tse : Cslib.LTS Se Le}
    {statesE : Cslib.ωSequence Se} {labelsE : Cslib.ωSequence Le} {we : Watch Se}
    {e : Type} {jid : Hydra.Evaluator.JournalAuthority.Id}
    {pe : NamedEvaluationConsumer.Sweep Ke} {tx : NamedEvaluationConsumer.Target e jid}
    (runE : Maximal tse statesE labelsE)
    (fairE : we.Fair (evaluationHit pe tx) tse statesE labelsE)
    (authE : pe.Authentic tx.grant)
    (windowE : tse.OmegaExecution statesE labelsE → (∀ i, we.pending (statesE i)) →
      ∃ start ≥ we.next (statesE 0), ∃ c, pe.Wins tx.grant start c ∧
        Keeps we.eligible (evaluationHit pe tx) start (pe.delay tx.grant start c))
    (actors : Nat → Set (NamedEvaluationConsumer.Actor e))
    (serveE : ∀ i, Reached tse statesE labelsE (i + 1) →
      we.Visit (evaluationHit pe tx) (statesE i) (statesE (i + 1)) →
        pe.Service tx (actors i) (we.next (statesE i)))
    {Sr Lr Kr : Type} [LinearOrder Kr] {tsr : Cslib.LTS Sr Lr}
    {statesR : Cslib.ωSequence Sr} {labelsR : Cslib.ωSequence Lr} {wr : Watch Sr}
    {scan : ResourceReservedSQLite.Scan Kr}
    {row : ResourceReservedSQLite.RecordedGrant}
    {clients : Std.HashMap UInt64 WorkerDispatch.ScopedTransport}
    {connect : NamedRealizationConsumer.Route → WorkerDispatch.ScopedTransport}
    (runR : Maximal tsr statesR labelsR)
    (fairR : wr.Fair (realizationHit scan row) tsr statesR labelsR)
    (opened : scan.config.clients connect = Except.ok clients)
    (history : Nat → GrantRecovery.State UInt64 UInt64 String)
    (initial : Relation.ReflTransGen GrantRecovery.State.Step GrantRecovery.State.empty (history 0))
    (order : ∀ j, Relation.ReflTransGen GrantRecovery.State.Step (history j) (history (j + 1)))
    (stored : (history 0).records (row.call.key, row.call.operation) =
      some ⟨row.call.request, .granted row.assignment⟩)
    (faithful : ∀ i, ∀ g ∈ scan.rows i, (history i).records (g.call.key, g.call.operation) =
      some ⟨g.call.request, .granted g.assignment⟩)
    (windowR : tsr.OmegaExecution statesR labelsR → (∀ i, wr.pending (statesR i)) →
      ∃ start ≥ wr.next (statesR 0), ∃ c, scan.Wins row start c ∧
        Keeps wr.eligible (realizationHit scan row) start (scan.delay row start c))
    (executed : Nat → NamedRealizationConsumer.Service.Visit scan clients row → Prop)
    (serveR : ∀ i, Reached tsr statesR labelsR (i + 1) →
      wr.Visit (realizationHit scan row) (statesR i) (statesR (i + 1)) →
        ∃ v c, executed i v ∧
          v.AtCut (history (wr.next (statesR i))) c (history (wr.next (statesR i) + 1))) :
    (cut.request = fenceReq ∧ excluded = some ⟨fenceReq⟩ ∧
      fence = ⟨fenceReq, cut.watermark⟩ ∧ fence.watermark.Covers fenceReq.watermark) ∧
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
    ((∃ i, Reached tse statesE labelsE (i + 1) ∧
      we.Visit (evaluationHit pe tx) (statesE i) (statesE (i + 1)) ∧
      ∃ actor ∈ actors i, ∃ s, actor.runs (we.next (statesE i)) tx.grant s ∧
        actor.store.authority.lineage = some pe.pin ∧
        (∃ u v, NamedEvaluationConsumer.configure pe.config actor.endpointFor u =
          .ok actor.table v) ∧
        tx.Issued pe.exe actor.store actor.table s ∧
        ∃ u t answer, tx.remote.start ⟨tx.work.attempt, tx.work.profile⟩
          tx.work.profileBinding.toUTF8 tx.work.operation u = .ok answer t ∧
          NamedEvaluationConsumer.task pe.exe actor.store actor.table tx.grant s =
            NamedEvaluationConsumer.finish (answer.map Hydra.Evaluator.JournalAuthority.Receipt.value) t) ∧
    (∃ i, Reached tsr statesR labelsR (i + 1) ∧
      wr.Visit (realizationHit scan row) (statesR i) (statesR (i + 1)) ∧
      ∃ v c, executed i v ∧
        v.AtCut (history (wr.next (statesR i))) c (history (wr.next (statesR i) + 1)) ∧
        v.Confirmed c connect ∧
        ∀ last, Relation.ReflTransGen GrantRecovery.State.Step
            (history (wr.next (statesR i) + 1)) last →
          last.authority row.call.key = .terminal row.assignment .succeeded ∧
          last.grant row.call.key row.call.operation row.call.request =
            (.recorded (.granted row.assignment), last))) :=
  ⟨Hydra.Completion.Promotion.PartitionFence.check_sound fenceOk,
   Hydra.SystemLaws.Execution.BackendSubstitution.failover_preserves_history_and_fences_old_writer
     ok firstCut lastCut distinct started later draining epochAtClose complete,
   held_service_evaluation_and_realization runE fairE authE windowE actors serveE
     runR fairR opened history initial order stored faithful windowR executed serveR⟩

end Hydra.Execution.ReplicatedJobsetService
