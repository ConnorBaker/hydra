module

public import HydraSystemLaws.Store.RealizationRefinement
public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraSystemLaws.Web.Jobsets.PublicationReads
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination
public import HydraEvaluationLaws.Execution.JobPublication.Reads

/-!
# Job output to store refinement

Composes Nix realization provenance (`nix_realization_refinement`), cited
joint receiving capture (`Selected.cited_publication`, `Joint.transfer`,
`JobPublication.observed_family_iff`), classifier provenance sensitivity
(`swapped_generated_outputs`), ordinary and reserved native HTTP historical
publication (`historical_publication`, `reserved_get`, `run_eligible_iff`),
and collection stability of covering publication reads.
-/

namespace Hydra.Execution.JobOutputToStore

open Hydra.Agent.NixInvocation
open Hydra.Controller
open Hydra.Evaluation
open Hydra.Evaluator
open Hydra.JobPublication
open Hydra.Realization
open Hydra.Realization.Acceptance
open Hydra.Store
open Hydra.Store.Capabilities
open Hydra.Store.PublicationEvidence
open Hydra.Store.PublicationRefinement
open Hydra.Store.Realization
open Hydra.Web
open Hydra.Web.Jobsets
open Hydra.Web.Jobsets.DurableService
open Hydra.Web.Http.ReadRecovery
open Hydra.WP

/-- End-to-end job-output-to-store refinement uniting:
1. Direct `realizeFrom`, multi-worker `Bundle.checkDemand`, audited generated
   acceptance, and static named-demand completion (`nix_realization_refinement`).
2. Historical citation through `Selected.cited_publication` and single-view
   `Joint.transfer` of the entire named selection to a coherent receiver.
3. Exact closure acceptance equivalence for a joint capability call
   (`JobPublication.observed_family_iff`).
4. Classifier provenance sensitivity (`swapped_generated_outputs`): identical
   selected root sets do not recover which derivation classified a generated
   artifact. -/
public theorem job_output_to_store
    -- (1) Nix realization refinement
    {I P : Type*}
    {nix dir : System.FilePath} {originClient targetClient : Nix.Client}
    {directJob : Iets.Job} {directOutput : String}
    {trace : Option Hydra.Agent.NixActivities.Observer}
    {s₁ t₁ : World} {directResult : Bundle}
    (directOk : Hydra.Agent.realizeFrom nix originClient targetClient dir directJob directOutput trace s₁ =
      .ok directResult t₁)
    {terminalBundle : Bundle} {names : List String} {calls : List Bundle}
    (demandOk : terminalBundle.checkDemand names calls = true)
    {genJob : Iets.Job} {genName genTerminal : String}
    {additional : List String} {s₂ t₂ a₂ b₂ : World}
    {genResult : GeneratedResult} {rows : List TraceRow}
    {request : Request String String} {originReceipt : Receipt}
    {selected : Selected request genResult.chain originReceipt}
    (genRun : Generated nix originClient targetClient dir genJob genName genTerminal s₂ t₂
      genResult additional)
    (auditOk : auditGenerated nix genResult selected a₂ = .ok rows b₂)
    (policy : Policy (Evidence I String String Artifact P)) (input : I)
    (evidence : Evidence I String String Artifact P)
    (agrees : ∀ drv output path, TraceRow.named drv output path ∈ rows →
      evidence.interpretation.output drv output =
        PublicationEvidence.resolve originReceipt.table path)
    (genClassify : Artifact → Option String)
    (generatedCls : ∀ child,
      PublicationEvidence.resolve originReceipt.table selected.result.terminal = some child →
        genClassify child = some selected.result.terminal)
    {session : Hydra.Agent.NixExecutionBoundary.NamedDemand.Session}
    {handle : Hydra.Agent.Control.DispatchHandle}
    {expected : ByteArray}
    {demandTerminal : Hydra.Agent.NixExecutionBoundary.NamedDemand.Terminal}
    {s₃ t₃ : World}
    (completedOk : session.complete handle expected s₃ = .ok (some demandTerminal) t₃)
    -- (2) Cited publication and joint receiving transfer
    {Fact Invocation Id Key Provenance JobName Job Diagnostic : Type*}
    {history : MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic}
    {invocation : Invocation} {jobName : JobName}
    {source : InputObservation Id Key Provenance} {histJob : Job}
    (member : history.lookup invocation jobName = some (source, histJob))
    (root : Job → String) (requested : request.root = root histJob)
    (allowed : InputObservation Id Key Provenance → Job →
      Demand Fact (Interpretation String String Artifact))
    (facts : Set Fact)
    (admitted : (exactView genResult.chain.observed originReceipt.table).outputs ∈
      allowed source histJob facts)
    (exactCls : ∀ artifact drv,
      (exactView genResult.chain.observed originReceipt.table).asDerivation artifact = some drv →
        genClassify artifact = some drv)
    {expectedScope : PublicationEvidence.Scope} {selector : String} {receiving : Receipt}
    {observation : DestinationObservation Artifact String}
    (delivery : Protocol.JointObservation.Delivered Joint.check
      (Joint.Query.mk selected expectedScope selector) receiving)
    (sourceCoherent : Coherent originReceipt.table observation.references
      observation.resolve observation.accepted)
    (targetCoherent : Coherent receiving.table observation.references
      observation.resolve observation.accepted)
    -- (3) Observed job family on a joint capability call
    {BuildContext StoreContext Derivation Output Address Destination Revision
      BuildDiagnostic StoreDiagnostic : Type}
    [DecidableEq Derivation] [DecidableEq Output] [DecidableEq Artifact]
    {realizer : Realizer BuildContext Derivation Output Artifact BuildDiagnostic}
    {reader : DestinationReader StoreContext Destination Revision Artifact Address StoreDiagnostic}
    {famBuild : BuildContext} {famStore : StoreContext} {famReq : Request Derivation Output}
    {famDest : Destination} {famResult : Realized famReq Artifact}
    {famCapture : CertifiedView famDest Revision Artifact Address famResult.selection.roots}
    {famHistory : MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic}
    {famInv : Invocation} {famName : JobName}
    {famSource : InputObservation Id Key Provenance} {famJob : Job}
    {s₄ t₄ : World}
    (famMember : famHistory.lookup famInv famName = some (famSource, famJob))
    (famDemand : InputObservation Id Key Provenance → Job → Request Derivation Output)
    (famRequested : famReq = famDemand famSource famJob)
    (famAllowed : InputObservation Id Key Provenance → Job →
      Demand Fact (Interpretation Derivation Output Artifact))
    (famClassify : InputObservation Id Key Provenance → Job → Artifact → Option Derivation)
    (famOk : observePublication realizer reader famBuild famStore famReq famDest s₄ =
      .ok (.realized famResult (.ok famCapture)) t₄)
    (famAdmit : ∀ u, realizer.realize famBuild famReq s₄ = .ok (.ok famResult.view) u →
      famResult.view.outputs ∈ famAllowed famSource famJob facts ∧
      ∀ a d, famResult.view.asDerivation a = some d → famClassify famSource famJob a = some d)
    (famReceiver : DestinationObservation Artifact Address)
    (famInterpret : ∀ u, reader.read famStore famDest famResult.selection.roots u =
        .ok (.ok famCapture) t₄ →
      ∀ x ∈ Hydra.Availability.referenceClosure
        (recordedDestination famCapture.view).resolved.refersTo
        (Set.range famResult.selection.output),
      famCapture.view.declared x = famReceiver.references x ∧
        ∀ p ∈ famCapture.view.declared x, famCapture.view.resolve p = famReceiver.resolve p) :
    -- (1) Realization refinement
    ((Built nix originClient targetClient dir directJob directOutput trace s₁ t₁ directResult ∧
        directResult.derivationPath = directJob.drvPath ∧
        directResult.client = targetClient ∧ directResult.storeDir = dir ∧
        ∃ path, directResult.outputs = #[(directOutput, path)] ∧
          Outputs.agrees directJob.outputs directOutput path = true) ∧
      ((∀ worker ∈ calls, worker.client = terminalBundle.client ∧
          worker.storeDir = terminalBundle.storeDir ∧
          worker.derivationPath = terminalBundle.derivationPath ∧
          (∀ name path, (name, path) ∈ worker.outputs →
            name ∈ names ∧ terminalBundle.output? name = some path) ∧
          (∀ name path, (name, path) ∈ worker.reportedOutputs →
            name ∈ names → terminalBundle.output? name = some path)) ∧
        ∀ name ∈ names, ∃ worker ∈ calls, (worker.output? name).isSome) ∧
      (selected.result.output ∈ admissibleResults
        (Hydra.Realization.Acceptance.allowed policy input genJob.drvPath)
        genClassify genJob.drvPath request.chain request.names {evidence} ↔
        Accepts policy input genJob.drvPath evidence) ∧
      (expected = demandTerminal.reference ∧
        Hydra.Agent.NixExecutionBoundary.NamedDemand.Joined session handle demandTerminal ∧
        ∃ original fresh a b c result d e,
          Hydra.Agent.NixExecutionBoundary.NamedDemand.Joined session handle original ∧
          original.rows = demandTerminal.rows ∧ original.reference = demandTerminal.reference ∧
          PublicationEvidence.capture session.target.config.nix session.target.client
            (Hydra.Agent.NixExecutionBoundary.NamedDemand.scope
              (session.directory.identity (Hydra.Agent.NixExecutionBoundary.NamedDemand.binding handle))
              "completion")
            original.roots none a = .ok fresh b ∧
          Nonempty (Hydra.Agent.NixExecutionBoundary.NamedDemand.Confirmed
            (Hydra.Agent.NixExecutionBoundary.NamedDemand.subject
              session.origin session.directory.name handle)
            original session.target.client fresh) ∧
          session.worker.Guard handle (.succeeded demandTerminal.reference) result b c ∧
          (result = .committed ∨ result = .alreadyCommitted) ∧
          session.ledger.read handle.key d =
            .ok (.terminal (.succeeded demandTerminal.reference)) e)) ∧
    -- (2) Cited publication and single-view transfer
    ((source, selected.result.output) ∈ citedResults history invocation jobName
        (fun src j => directResults (allowed src j) genClassify (root j)
          request.chain request.names observation) facts ∧
      {x | x ∈ receiving.roots} = Set.range selected.result.output ∧
      Transfer observation observation (Set.range selected.result.output)) ∧
    -- (3) Observed job family equivalence
    ((famSource, famResult.selection.output) ∈ citedResults famHistory famInv famName
        (fun input j => directResults (famAllowed input j) (famClassify input j)
          (famDemand input j).root famReq.chain famReq.names famReceiver) facts ↔
      (⋃ n, Hydra.Availability.referenceClosure
        (recordedDestination famCapture.view).resolved.refersTo
        {famResult.selection.output n}) ⊆ famReceiver.accepted) ∧
    -- (4) Classifier provenance sensitivity counterexample
    (∃ (rq : Request Bool Bool)
        (graph : Interpretation Bool Bool Bool)
        (answer : Bool → Selection rq Bool),
      rq.chain = [false] ∧ rq.names = {false, true} ∧
      (∀ src, rq.select ⟨graph, fun _ => some src⟩ = some (answer src)) ∧
      (answer false).roots = (answer true).roots ∧
      (∀ n, (answer false).output n = n.val ∧ (answer true).output n = !n.val) ∧
      (answer false).output ∉ admissibleResults
        (fun _ : Set Unit => {graph}) (fun _ => some true) rq.root rq.chain rq.names ∅) := by
  have nr := RealizationRefinement.nix_realization_refinement
    directOk demandOk genRun auditOk policy input evidence agrees genClassify generatedCls completedOk
  have checked := Protocol.JointObservation.delivered_iff.mp delivery
  have cited := selected.cited_publication history member root requested allowed facts admitted
    genClassify exactCls (by simpa [Joint.check] using checked) targetCoherent
  refine ⟨nr, ⟨cited, Joint.roots_eq delivery, Joint.transfer delivery sourceCoherent targetCoherent⟩,
    Hydra.JobPublication.observed_family_iff famMember famDemand famRequested
      famAllowed famClassify facts famOk famAdmit famReceiver famInterpret,
    Hydra.JobPublication.swapped_generated_outputs⟩

/-- Links the ordinary native HTTP historical route to store verification and
receiver usability, and characterizes run-level eligibility across all
registered jobs at a coherent receiver observation. -/
public theorem native_historical_output_to_store
    -- Ordinary native HTTP route
    {first front : Jobset.Service}
    {old current : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray}
    {initial : DurableService} {wake : DurableReceipt → BaseIO Bool}
    {p n token epoch segment : String} {force replayed : Bool} {id : Nat}
    {issued : Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray) ByteArray ByteArray →
      Hydra.Evaluator.Journal.Attempt → Prop}
    {before : Hydra.AuthorityPromotion.State (ByteArray × JobsetRunRegistry.Run ByteArray ByteArray)}
    {view : Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray}
    {service : RemoteService} {pool : NativeWorker.Pool} {scope : NativeWorker.DynamicScope}
    {s t a b c : World} {body : ByteArray} {payload : Lean.Json}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit first p n body s =
      .ok (.accepted, Lean.Json.mkObj [("accepted", Lean.toJson true), ("runId", Lean.toJson id),
        ("durable", Lean.toJson true), ("replayed", Lean.toJson replayed)]) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view
        (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory
      (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none)
    (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (NativeWorker.Pool.config pool).dynamicScope = some scope)
    (sameId : segment.toNat? = some id)
    (returned : Http.Historical.read front p n epoch segment a = .ok (.ok, payload) c)
    -- Registered-run eligibility at one coherent receiver
    {Fact : Type*}
    {run : DurableReceipt} {evaluation : Jobset.EvaluationStatus}
    {builds : Array Jobset.Build} {accounting : DurableEvaluator.Accounting}
    {message : Option String}
    (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    {hist : MembershipHistory Hydra.Evaluator.Journal.Attempt Nat String (Array String)
      (List String) Iets.Job Iets.Diagnostic}
    {res} (recorded : hist run.attempt = some res)
    (srcEq : res.source = ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩)
    (job : List String → Iets.Job)
    (regMember : ∀ nm : PublicationReads.registeredJobs run,
      res.discovery.lookup nm.val = .present (job nm.val))
    {transcript : PublicationReads.registeredJobs run → ChainObservation}
    {origin receiving : PublicationReads.registeredJobs run → Receipt}
    (query : ∀ nm : PublicationReads.registeredJobs run,
      Joint.Query (PublicationReads.request run nm.val (job nm.val)) (transcript nm) (origin nm))
    (checked : ∀ nm, PublicationReads.matchesBundle nm.val (job nm.val) (transcript nm).terminal.output? builds = true)
    (delivered : ∀ nm, Protocol.JointObservation.Delivered Joint.check (query nm) (receiving nm))
    {destView : DestinationObservation Artifact String}
    (coherent : ∀ nm, Coherent (receiving nm).table destView.references destView.resolve destView.accepted) :
    (toString id = segment ∧ ∃ detail : Jobset.RunDetail,
      detail.project = p ∧ detail.name = n ∧ detail.epoch = epoch ∧ detail.run.id = id ∧
      payload = (if front.logsEnabled then (Lean.toJson detail).setObjVal! "logsEnabled" true
        else Lean.toJson detail) ∧
      ∃ (r : Matched (p, n) token force),
        NativeAttribution.TriggerHistory initial old wake p n token epoch force replayed id s b c
          (RemoteService.readRun service) r detail (· = t) ∧
        ∃ all observed v w,
          (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
          (all.filter (·.1.origin.attempt == r.val.attempt)).size = detail.run.builds.size ∧
          ∀ (i : Nat) (build : Jobset.Build), detail.run.builds[i]? = some build →
            ∃ row, NativeAttribution.AttributedRow service observed all r.val i build row ∧
              ∀ info path, build.publication = some info → build.outputPath = some path →
                ∃ x y store pub result live bytes,
                  RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
                  NativeAttribution.PublishedRead pool scope row.1 row.2 build info path
                    x y store pub result live bytes ∧
                  ∃ registry tag u v z stdout after,
                    (NativeWorker.Publication.destination pub).targets result registry
                      live.retained.handle.key ∧
                    result.receipt.result.storeDir = registry.storeDir.toString ∧
                    Command registry.nix registry.client #["store", "verify", "--stdin"]
                      (some (String.intercalate "\n"
                        (live.retained.observation.table.toList.map Prod.fst) ++ "\n"))
                      stdout u v ∧
                    Query registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
                      #[result.receipt.result.artifact] after v z ∧
                    sameObservation live.retained.observation.table after = true ∧
                    ∀ receiver : DestinationObservation Artifact String,
                      (∀ address entry, after[address]? = some entry →
                        receiver.resolve address = some (entry.artifact address) ∧
                        receiver.references (entry.artifact address) = {a | a ∈ entry.references}) →
                      (∀ address ∈ live.retained.observation.table.toList.map Prod.fst,
                        ∀ artifact, receiver.resolve address = some artifact →
                          artifact ∈ receiver.accepted) →
                      AddressedClosure.usable receiver.references receiver.resolve receiver.accepted
                        {result.receipt.result.artifact}) ∧
    (let chosen := fun nm => (query nm).selected.result.output
     let names := fun nm => ((PublicationReads.request run nm (job nm)).names : Set String)
     let rows := fun nm => builds.toList.filter (·.selection.name == nm)
     let original : InputObservation Nat String (Array String) :=
       ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
     AddressedClosure.usable destView.references destView.resolve destView.accepted
       (⋃ nm, Set.range (chosen nm)) ∧
     (∀ (nm : PublicationReads.registeredJobs run) (k : names nm.val),
       destView.resolve (chosen nm k).path = some (chosen nm k) ∧
       ∀ drv path, (∃ b ∈ rows nm.val, b.selection.output = k.val ∧
         b.derivationPath = drv ∧ b.outputPath = path) ↔
         drv = (job nm.val).drvPath ∧ path = some (chosen nm k).path) ∧
     ∀ (inventory : Set (List String)) (fatal : List String → Iets.Diagnostic → Prop)
       (allowed : InputObservation Nat String (Array String) → Iets.Job →
         Demand Fact (Interpretation String String Artifact)) (facts : Set Fact),
       chosen ∈ (Release.published hist run.attempt res inventory fatal allowed Iets.Job.drvPath
         (fun _ => none) (fun _ => []) names destView facts recorded).eligible
           (PublicationReads.registeredJobs run) ↔
         (↑(PublicationReads.registeredJobs run) : Set (List String)) = inventory ∧
         (∀ name d, res.discovery.report name = some (.error d) → ¬ fatal name d) ∧
         ∀ nm : PublicationReads.registeredJobs run, ∃ i ∈ allowed original (job nm.val) facts,
           ∀ b ∈ rows nm.val,
             i.output (job nm.val).drvPath b.selection.output = b.outputPath.bind destView.resolve) :=
  ⟨NativeAttribution.historical_publication start uses decoded submitted covered serving
     opened page route direct unreserved worker dynamic sameId returned,
   PublicationReads.run_eligible_iff success recorded srcEq job regMember query checked delivered coherent⟩

/-- Covering publication reads across further membership records hold exactly
when the source matches, one admitted interpretation supplies every reply, and
each returned root is usable at the destination; collection preserves the
exchange iff it misses the reference closure of the replies. -/
public theorem published_reads_collection_stability
    {Fact Invocation Id Key Provenance JobName Job Diagnostic Derivation Output Address : Type*}
    {history : MembershipHistory Invocation Id Key Provenance JobName Job Diagnostic}
    {invocation : Invocation} {name : JobName}
    {original : InputObservation Id Key Provenance} {job : Job}
    (observed : history.lookup invocation name = some (original, job))
    (records : List (Invocation × Evaluation.Result Id Key Provenance JobName Job Diagnostic))
    (allowed : InputObservation Id Key Provenance → Job →
      Demand Fact (Interpretation Derivation Output Artifact))
    (root : Job → Derivation) (asDerivation : Artifact → Option Derivation) (chain : List Output)
    {names : Set Output} (view : DestinationObservation Artifact Address) (facts : Set Fact)
    (source : InputObservation Id Key Provenance) (rows : List (names × Artifact))
    (covered : ∀ n : names, ∃ a, (n, a) ∈ rows) (collected : Set Artifact) :
    let extended := records.foldl (fun h (i, r) => h.record i r) history
    let permitted := fun destination => rows.map Prod.snd ∈ reads (citedResults extended
      invocation name (fun input j =>
        directResults (allowed input j) asDerivation (root j) chain names destination)
      facts) source (rows.map Prod.fst)
    (permitted view ↔
      source = original ∧
      (∃ interpretation ∈ allowed original job facts, ∃ terminal,
        interpretation.resolveChain asDerivation (root job) chain = some terminal ∧
        ∀ row ∈ rows, interpretation.output terminal row.1 = some row.2) ∧
      ∀ row ∈ rows, AddressedClosure.usable view.references view.resolve view.accepted {row.2}) ∧
    (permitted {view with accepted := view.accepted \ collected} ↔
      permitted view ∧ Disjoint (Hydra.Availability.referenceClosure view.resolved.refersTo
        {a | a ∈ rows.map Prod.snd}) collected) :=
  ⟨Hydra.JobPublication.published_reads_iff observed records allowed root asDerivation chain
     view facts source rows covered,
   Hydra.JobPublication.published_reads_after_collection_iff _ invocation name allowed root
     asDerivation chain view facts source rows covered collected⟩

end Hydra.Execution.JobOutputToStore
