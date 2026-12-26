module

public import HydraSystemLaws.Store.PublicationRefinement
public import HydraNixExecutionLaws.NixExecutionBoundary.JointFence
public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraSystemLaws.Web.Jobsets.PublicationReads
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination
public import HydraEvaluationLaws.Execution.JobPublication.Reads

/-!
# Job output to store refinement

Composes audited generated realization acceptance
(`auditGenerated_accepted_iff`), cited joint receiving capture
(`Selected.cited_publication`, `Joint.transfer`) over one shared realization,
receipt, history, and receiver view, native HTTP historical publication unified
with run-level eligibility (`historical_publication`, `run_eligible_iff`), and
collection stability of covering publication reads.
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

/-- End-to-end job-output-to-store refinement over one shared
`(genResult, selected, originReceipt, receiving, history, observation)` tuple,
uniting:
1. Audited one-step generated-derivation acceptance
   (`auditGenerated_accepted_iff`).
2. Historical citation of the exact selected outputs through
   `Selected.cited_publication`.
3. Exact receiving roots and single-view `Joint.transfer` of the entire named
   selection to a coherent receiver. -/
public theorem job_output_to_store
    {I P : Type*}
    {nix dir : System.FilePath} {originClient targetClient : Nix.Client}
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
      observation.resolve observation.accepted) :
    (selected.result.output ∈ admissibleResults
        (Hydra.Realization.Acceptance.allowed policy input genJob.drvPath)
        genClassify genJob.drvPath request.chain request.names {evidence} ↔
      Accepts policy input genJob.drvPath evidence) ∧
    (source, selected.result.output) ∈ citedResults history invocation jobName
        (fun src j => directResults (allowed src j) genClassify (root j)
          request.chain request.names observation) facts ∧
    {x | x ∈ receiving.roots} = Set.range selected.result.output ∧
    Transfer observation observation (Set.range selected.result.output) := by
  have accepted := auditGenerated_accepted_iff
    genRun auditOk policy input evidence agrees genClassify generatedCls
  have checked := Protocol.JointObservation.delivered_iff.mp delivery
  have cited := selected.cited_publication history member root requested allowed facts admitted
    genClassify exactCls (by simpa [Joint.check] using checked) targetCoherent
  exact ⟨accepted, cited, Joint.roots_eq delivery,
    Joint.transfer delivery sourceCoherent targetCoherent⟩

/-- Links the ordinary native HTTP historical route to store verification and
receiver usability, and shows that the response's own `r.val` and
`detail.run.builds` satisfy run-level eligibility (`PublicationReads.run_eligible_iff`)
across all registered jobs at any coherent receiver observation `destView`. -/
public theorem native_historical_output_to_store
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
    (returned : Http.Historical.read front p n epoch segment a = .ok (.ok, payload) c) :
    toString id = segment ∧ ∃ detail : Jobset.RunDetail,
      detail.project = p ∧ detail.name = n ∧ detail.epoch = epoch ∧ detail.run.id = id ∧
      payload = (if front.logsEnabled then (Lean.toJson detail).setObjVal! "logsEnabled" true
        else Lean.toJson detail) ∧
      ∃ (r : Matched (p, n) token force),
        NativeAttribution.TriggerHistory initial old wake p n token epoch force replayed id s b c
          (RemoteService.readRun service) r detail (· = t) ∧
        (∃ all observed v w,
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
        (∀ {Fact : Type*}
          {evaluation : Jobset.EvaluationStatus}
          {accounting : DurableEvaluator.Accounting}
          {message : Option String}
          (_ : (displayRun r.val evaluation detail.run.builds accounting message).val.status = .succeeded)
          {hist : MembershipHistory Hydra.Evaluator.Journal.Attempt Nat String (Array String)
            (List String) Iets.Job Iets.Diagnostic}
          {res} (recorded : hist r.val.attempt = some res)
          (_ : res.source = ⟨r.val.attempt.invocation.toNat, r.val.binding.source, r.val.binding.arguments⟩)
          (job : List String → Iets.Job)
          (_ : ∀ nm : PublicationReads.registeredJobs r.val,
            res.discovery.lookup nm.val = .present (job nm.val))
          {transcript : PublicationReads.registeredJobs r.val → ChainObservation}
          {origin receiving : PublicationReads.registeredJobs r.val → Receipt}
          (query : ∀ nm : PublicationReads.registeredJobs r.val,
            Joint.Query (PublicationReads.request r.val nm.val (job nm.val)) (transcript nm) (origin nm))
          (_ : ∀ nm, PublicationReads.matchesBundle nm.val (job nm.val) (transcript nm).terminal.output? detail.run.builds = true)
          (_ : ∀ nm, Protocol.JointObservation.Delivered Joint.check (query nm) (receiving nm))
          {destView : DestinationObservation Artifact String}
          (_ : ∀ nm, Coherent (receiving nm).table destView.references destView.resolve destView.accepted),
          let chosen := fun nm => (query nm).selected.result.output
          let names := fun nm => ((PublicationReads.request r.val nm (job nm)).names : Set String)
          let rows := fun nm => detail.run.builds.toList.filter (·.selection.name == nm)
          let original : InputObservation Nat String (Array String) :=
            ⟨r.val.attempt.invocation.toNat, r.val.binding.source, r.val.binding.arguments⟩
          AddressedClosure.usable destView.references destView.resolve destView.accepted
            (⋃ nm, Set.range (chosen nm)) ∧
          (∀ (nm : PublicationReads.registeredJobs r.val) (k : names nm.val),
            destView.resolve (chosen nm k).path = some (chosen nm k) ∧
            ∀ drv path, (∃ b ∈ rows nm.val, b.selection.output = k.val ∧
              b.derivationPath = drv ∧ b.outputPath = path) ↔
              drv = (job nm.val).drvPath ∧ path = some (chosen nm k).path) ∧
          ∀ (inventory : Set (List String)) (fatal : List String → Iets.Diagnostic → Prop)
            (allowed : InputObservation Nat String (Array String) → Iets.Job →
              Demand Fact (Interpretation String String Artifact)) (facts : Set Fact),
            chosen ∈ (Release.published hist r.val.attempt res inventory fatal allowed Iets.Job.drvPath
              (fun _ => none) (fun _ => []) names destView facts recorded).eligible
                (PublicationReads.registeredJobs r.val) ↔
              (↑(PublicationReads.registeredJobs r.val) : Set (List String)) = inventory ∧
              (∀ name d, res.discovery.report name = some (.error d) → ¬ fatal name d) ∧
              ∀ nm : PublicationReads.registeredJobs r.val, ∃ i ∈ allowed original (job nm.val) facts,
                ∀ b ∈ rows nm.val,
                  i.output (job nm.val).drvPath b.selection.output = b.outputPath.bind destView.resolve) := by
  obtain ⟨canonical, detail, hp, hn, he, hid, hpay, r, th, attribution⟩ :=
    NativeAttribution.historical_publication start uses decoded submitted covered serving
      opened page route direct unreserved worker dynamic sameId returned
  refine ⟨canonical, detail, hp, hn, he, hid, hpay, r, th, attribution, ?_⟩
  intro Fact evaluation accounting message success hist res recorded srcEq job regMember
    transcript origin receiving query checked delivered destView coherent
  exact PublicationReads.run_eligible_iff success recorded srcEq job regMember query checked delivered coherent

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
