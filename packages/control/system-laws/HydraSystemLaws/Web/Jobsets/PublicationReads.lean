module

public import HydraWeb.Jobsets.DurableEvaluator
public import HydraWeb.Jobsets.Publication
public import HydraWeb.Jobsets.NamedQueue
public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.SharedResult
public import HydraWebGatewayLaws.Jobsets.NamedPublication
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraWebGatewayLaws.Jobsets.NamedQueue
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
public import HydraWebGatewayLaws.Jobsets.Remote
public import HydraNixApi.Report
public import HydraEvaluationLaws.Execution.JobPublication.Reads
public import HydraEvaluationLaws.Execution.PublishedRelease
public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraFoundationProof.WP
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraStore.PublicationEvidence
import all HydraSystemLaws.Store.PublicationRefinement
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.Remote
import all HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
import all HydraWebGatewayLaws.Http.Endpoint
import all Std.Http.Data.Body.Full
import all HydraStore.Retention
import HydraStoreNixLaws.Retention

/-! A separate evidence check for one job in a successful durable display.
Use the original registration, a single terminal Nix bundle, and a joint
receiving capture. A historical verdict alone checks none of the paths. -/

namespace Hydra.Web.Jobsets.PublicationReads
open Hydra.Jobset Hydra.Evaluator Hydra.Store PublicationEvidence PublicationRefinement

local notation "Input" => Evaluation.InputObservation Nat String (Array String)
local notation "History" => Evaluation.MembershipHistory Journal.Attempt Nat String (Array String)
  (List String) Iets.Job Iets.Diagnostic

/-- Query the direct outputs of the cited job that the original trigger
requested. Output names are local to the full segmented job name. -/
public def request (run : DurableReceipt) (name : List String) (job : Iets.Job) :
    Capabilities.Request String String :=
  ⟨job.drvPath, [], ((run.binding.selections.toList.filter (·.name == name)).map Selection.output).toFinset⟩

variable {run : DurableReceipt} {name : List String} {job : Iets.Job} {evaluation : EvaluationStatus}
  {builds : Array Build} {accounting : DurableEvaluator.Accounting} {message : Option String}

private theorem selected_outputs (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    (name : List String) (job : Iets.Job) (output : String) :
    output ∈ (request run name job).names ↔
      ∃ b ∈ builds.toList.filter (·.selection.name == name), b.selection.output = output := by
  have inventory := ((displayRun_succeeded_iff ..).mp success).2.2.2
  simp only [request, List.mem_toFinset, List.mem_map, List.mem_filter, ← inventory.mem_iff]
  exact ⟨fun ⟨_, ⟨⟨b, m, rfl⟩, s⟩, o⟩ => ⟨b, ⟨m, s⟩, o⟩, fun ⟨b, ⟨m, s⟩, o⟩ => ⟨_, ⟨⟨b, m, rfl⟩, s⟩, o⟩⟩

private theorem resolves {receipt : Receipt} {view : JobPublication.DestinationObservation Artifact String}
    (coherent : Coherent receipt.table view.references view.resolve view.accepted)
    (a : Artifact) (member : a ∈ receipt.roots) : view.resolve a.path = some a :=
  ((Joint.present_of_coherent coherent).1 a ((Hydra.Availability.mem_referenceClosure ..).mpr ⟨a, member, .refl⟩)).1

/-- At a trusted positive lookup, one admitted exact interpretation and
a coherent joint capture justify the displayed names and realized paths.
Their exact artifacts cover the receiving roots in both directions. -/
public theorem displayed_reads {Fact : Type*}
    (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    {history : History}
    (member : history.lookup run.attempt name =
      some (⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩, job))
    {transcript : Store.Realization.ChainObservation} {origin receiving : Receipt}
    (query : Joint.Query (request run name job) transcript origin)
    (checked : matchesBundle name job transcript.terminal.output? builds = true)
    (allowed : Input → Iets.Job → Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact)
    (admitted : (exactView transcript.observed origin.table).outputs ∈
      allowed ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩ job facts)
    (delivered : Protocol.JointObservation.Delivered Joint.check query receiving)
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : Coherent receiving.table view.references view.resolve view.accepted) :
    let req := request run name job
    let shown := displayRun run evaluation builds accounting message
    let source : Input := ⟨shown.val.id, shown.val.source, run.binding.arguments⟩
    let rows := shown.val.builds.toList.filter (·.selection.name == name)
    ∃ replies : List (req.names × Artifact),
      replies.map (fun r => (r.1.val, some r.2.path)) =
        rows.map (fun b => (b.selection.output, b.outputPath)) ∧
      replies.map Prod.snd ∈ JobPublication.reads (JobPublication.citedResults history run.attempt
        name (fun s j => JobPublication.directResults (allowed s j)
          (exactView transcript.observed origin.table).asDerivation j.drvPath [] req.names view) facts)
        source (replies.map Prod.fst) ∧
      (∀ n a, (n, a) ∈ replies ↔ a = query.selected.result.output n) ∧
      {x | x ∈ replies.map Prod.snd} = {x | x ∈ receiving.roots} := by
  intro req shown source rows
  have inventory := selected_outputs success name job
  let output (b : {b // b ∈ rows}) : req.names := ⟨b.val.selection.output, (inventory _).mpr ⟨_, b.property, rfl⟩⟩
  let answer := query.selected.result.output
  let replies := rows.attach.map fun b => (output b, answer (output b))
  have covers (n : req.names) (a : Artifact) : (n, a) ∈ replies ↔ a = answer n :=
    ⟨fun h => by obtain ⟨_, _, s⟩ := List.mem_map.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj s; rfl,
      fun h => by subst h; obtain ⟨b, hb, eq⟩ := (inventory _).mp n.property
                  exact List.mem_map.mpr ⟨⟨b, hb⟩, List.mem_attach ..,
                    congrArg (fun i => (i, answer i)) (Subtype.ext eq : output ⟨b, hb⟩ = n)⟩⟩
  refine ⟨replies, ?_, ?_, covers, ?_⟩
  · simp only [replies, List.map_map, ← List.attach_map_val (l := rows), List.map_eq_map_iff]
    exact fun b _ => Prod.ext rfl (((((matchesBundle_iff ..).mp checked) b.val b.property).2.1.trans
      (query.selected.terminalOutputs (output b))).symm)
  · apply (JobPublication.mem_reads_iff _ _ replies).mpr
    have ok := Protocol.JointObservation.delivered_iff.mp delivered; unfold Joint.check at ok
    have cited := query.selected.cited_publication history member Iets.Job.drvPath rfl
      allowed facts admitted _ (fun _ _ h => h) ok coherent
    exact ⟨answer, by dsimp only [source]; rw [shown.property.1, shown.property.2]; exact cited,
      fun row h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl⟩
  · rw [Joint.roots_eq delivered]; ext x; change x ∈ replies.map Prod.snd ↔ _; rw [List.mem_map]
    exact ⟨fun ⟨⟨n, a⟩, v, h⟩ => ⟨n, h ▸ ((covers n a).mp v).symm⟩,
      fun ⟨n, h⟩ => by subst h; exact ⟨_, (covers n _).mpr rfl, rfl⟩⟩

/-- A successful inventory and the same set of paths can still associate
each name with the other output's path. -/
public theorem swapped_paths :
    let name := ["pkg"]
    let out : Selection := ⟨name, "out"⟩
    let dev : Selection := ⟨name, "dev"⟩
    let job : Iets.Job := ⟨"pkg.drv", #[("out", none), ("dev", none)]⟩
    let terminal := fun n : String => if n = "out" then some "/out" else some "/dev"
    let build := fun s p => ({
      selection := s, status := .succeeded,
      derivationPath := job.drvPath, outputPath := some p } : Build)
    let rows := #[build out "/dev", build dev "/out"]
    (verdict #[out, dev] ⟨.succeeded, none⟩ rows .accounted).1 = .succeeded ∧
      (rows.toList.map Build.outputPath).Perm [terminal "out", terminal "dev"] ∧
      matchesBundle name job terminal rows = false := by
  intro name out dev job terminal build rows
  have same : exactSelections #[out, dev] rows = true := (exactSelections_iff ..).mpr (.refl _)
  refine ⟨?_, List.Perm.swap _ _ [], ?_⟩ <;> simp [verdict, matchesBundle, same, rows, build, out, dev, terminal, job]

section Capture
open Hydra.WP

/-- After one successful capture against the exact origin closure, the
displayed paths fix a nonempty list of candidate replies. Membership for
a caller is equivalent to citing this input and admitting one realization
of these outputs at their exact receiving identities. Other outputs of
the transcript need not belong to the caller's interpretation. -/
public theorem capture_reads_iff {Fact : Type*}
    {run : DurableReceipt} {name : List String} {job : Iets.Job} {evaluation : EvaluationStatus}
    {builds : Array Build} {accounting : DurableEvaluator.Accounting} {message : Option String}
    (success : (displayRun run evaluation builds accounting message).val.status = .succeeded) {history : History}
    (member : history.lookup run.attempt name =
      some (⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩, job))
    {transcript : Store.Realization.ChainObservation} {origin receiving : Receipt}
    (query : Joint.Query (request run name job) transcript origin)
    (checked : matchesBundle name job transcript.terminal.output? builds = true)
    {nix : System.FilePath} {client : Nix.Client} {s t : World}
    (namespaceEq : query.scope.storeDir = origin.scope.storeDir) (selector : client.store = query.selector)
    (roots : origin.roots.toList.toFinset = query.selected.result.roots)
    (captured : capture nix client query.scope origin.roots (some origin.table) s = .ok receiving t)
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : Coherent receiving.table view.references view.resolve view.accepted) :
    let req := request run name job
    let shown := displayRun run evaluation builds accounting message
    let original : Input := ⟨shown.val.id, shown.val.source, run.binding.arguments⟩
    let rows := shown.val.builds.toList.filter (·.selection.name == name)
    ∃ replies : List (req.names × Artifact), replies ≠ [] ∧
      replies.map (fun r => (r.1.val, some r.2.path)) =
        rows.map (fun b => (b.selection.output, b.outputPath)) ∧
      (∀ n a, (n, a) ∈ replies ↔ a = query.selected.result.output n) ∧
      {x | x ∈ replies.map Prod.snd} = {x | x ∈ receiving.roots} ∧
      ∀ (allowed : Input → Iets.Job → Demand Fact (Hydra.Realization.Interpretation String String Artifact))
        (facts : Set Fact) (source : Input),
      replies.map Prod.snd ∈ JobPublication.reads (JobPublication.citedResults history run.attempt
        name (fun input j => JobPublication.directResults (allowed input j)
          (exactView transcript.observed origin.table).asDerivation j.drvPath [] req.names view) facts)
        source (replies.map Prod.fst) ↔
      source = original ∧ ∃ interpretation ∈ allowed original job facts, ∀ b ∈ rows,
        interpretation.output job.drvPath b.selection.output = b.outputPath.bind view.resolve := by
  intro req shown original rows
  have delivery := (Joint.capture_iff (q := query) captured).mpr
    ⟨rfl, rfl, rfl, namespaceEq, selector, roots, agreesOnRows_of_sameMetadata
      (decide_eq_true ((capture_calls captured).2.2.2.1 origin.table (by simp)).symm)⟩
  -- First recover the ordered graph for the transcript itself. The caller
  -- policy is quantified only after the receiving identities have been fixed.
  obtain ⟨replies, paths, observed, graph, covered⟩ := displayed_reads success member query checked
    (fun _ _ _ => {(exactView transcript.observed origin.table).outputs}) (∅ : Set Unit)
    (Set.mem_singleton _) delivery (view := view) coherent
  have present (row) (h : row ∈ replies) : view.resolve row.2.path = some row.2 :=
    resolves coherent _ (show row.2 ∈ {x | x ∈ receiving.roots} from covered ▸ List.mem_map_of_mem h)
  have nonempty : replies ≠ [] := fun empty => by
    have h := receiving.checked; simp only [checkClosure, Bool.and_eq_true] at h
    have pos : 0 < receiving.roots.size := Nat.pos_of_ne_zero fun z => by simp [Array.isEmpty, z] at h
    have : receiving.roots[0] ∈ {x | x ∈ replies.map Prod.snd} := covered ▸ Array.getElem_mem pos
    simp [empty] at this
  refine ⟨replies, nonempty, paths, graph, covered, fun allowed facts source => ?_⟩
  have cite : history.lookup run.attempt name = some (original, job) := by
    dsimp only [original]; rw [shown.property.1, shown.property.2]; exact member
  have cover (n : req.names) : ∃ a, (n, a) ∈ replies := ⟨_, (graph n _).mpr rfl⟩
  have useRows := JobPublication.published_reads_iff cite [] allowed Iets.Job.drvPath
    (exactView transcript.observed origin.table).asDerivation [] view facts source replies cover
  simp only [List.foldl_nil, Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq,
    exists_eq_left'] at useRows
  refine useRows.trans ⟨fun ⟨sameSource, ⟨i, adm, sup⟩, _⟩ => ⟨sameSource, i, adm, fun b hb => ?_⟩,
    fun ⟨sameSource, i, adm, sup⟩ => ⟨sameSource, ⟨i, adm, fun r hr => ?_⟩, fun r hr => ?_⟩⟩
  · obtain ⟨r, hr, pair⟩ := List.mem_map.mp (paths ▸ List.mem_map_of_mem (f := fun b : Build => (b.selection.output, b.outputPath)) hb)
    rw [← (Prod.mk.inj pair).1, ← (Prod.mk.inj pair).2, Option.bind_some, present r hr]; exact sup _ hr
  · obtain ⟨b, hb, pair⟩ := List.mem_map.mp (paths ▸ List.mem_map_of_mem (f := fun r : req.names × Artifact => (r.1.val, some r.2.path)) hr)
    have answer := sup b hb; rwa [(Prod.mk.inj pair).1, (Prod.mk.inj pair).2, Option.bind_some, present r hr] at answer
  · exact ((JobPublication.published_reads_iff cite [] (fun _ _ _ => {(exactView transcript.observed origin.table).outputs})
      Iets.Job.drvPath (exactView transcript.observed origin.table).asDerivation [] view (∅ : Set Unit)
      original replies cover).mp observed).2.2 _ hr

/-- Checking even the exact same root at both ends can miss a changed
dependency. Both tables are closed under their own references. -/
public theorem changed_dependency :
    let root : Artifact := ⟨"/out", "root", 1⟩
    let table := fun hash : String => (∅ : Table)
      |>.insert "/out" ⟨"root", 1, #["/dep"]⟩
      |>.insert "/dep" ⟨hash, 1, #[]⟩
    checkClosure (table "old") #[root] = true ∧
    checkClosure (table "new") #[root] = true ∧
    agreesOnRows (table "old") (table "new") = false := by
  intro root table
  have closed (hash : String) : checkClosure (table hash) #[root] = true := by
    simp [checkClosure, List.all_eq_true, resolve, Metadata.artifact, root, table,
      Std.TreeMap.getElem?_insert, Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    intro _ _ row; split_ifs at row <;> cases row <;> simp
  refine ⟨closed _, closed _, Bool.eq_false_iff.mpr fun equal => by
    have conflict := agreesOnRows_lookup equal (by simp [table] : (table "new")["/dep"]? = some ⟨"new", 1, #[]⟩)
    simp [table] at conflict⟩

end Capture

section Run

/-- Group the registered direct outputs by their full segmented job names. -/
public def registeredJobs (run : DurableReceipt) : Finset (List String) :=
  (run.binding.selections.toList.map Selection.name).toFinset

/-- Once the bundle checks and joint deliveries hold, the registered
answers are usable together and resolve at the displayed paths. Eligibility
requires exactly a matching job inventory, no fatal diagnostic and one
admitted interpretation per job supplying all its displayed rows. Output
names come from registration. Other outputs need not agree. -/
public theorem run_eligible_iff {Fact : Type*}
    {run : DurableReceipt} {evaluation : EvaluationStatus} {builds : Array Build}
    {accounting : DurableEvaluator.Accounting} {message : Option String}
    (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    {history : History} {result} (recorded : history run.attempt = some result)
    (source : result.source = ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩)
    (job : List String → Iets.Job) (member : ∀ n : registeredJobs run, result.discovery.lookup n.val = .present (job n.val))
    {transcript : registeredJobs run → Store.Realization.ChainObservation} {origin receiving : registeredJobs run → Receipt}
    (query : ∀ n : registeredJobs run, Joint.Query (request run n.val (job n.val)) (transcript n) (origin n))
    (checked : ∀ n, matchesBundle n.val (job n.val) (transcript n).terminal.output? builds = true)
    (delivered : ∀ n, Protocol.JointObservation.Delivered Joint.check (query n) (receiving n))
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : ∀ n, Coherent (receiving n).table view.references view.resolve view.accepted) :
    let chosen := fun n => (query n).selected.result.output
    let names := fun name => ((request run name (job name)).names : Set String)
    let rows := fun name => builds.toList.filter (·.selection.name == name)
    let original : Input := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
    AddressedClosure.usable view.references view.resolve view.accepted (⋃ n, Set.range (chosen n)) ∧
    (∀ (n : registeredJobs run) (k : names n.val), view.resolve (chosen n k).path = some (chosen n k) ∧
      ∀ drv path, (∃ b ∈ rows n.val, b.selection.output = k.val ∧ b.derivationPath = drv ∧ b.outputPath = path) ↔
        drv = (job n.val).drvPath ∧ path = some (chosen n k).path) ∧
    ∀ (inventory : Set (List String)) (fatal : List String → Iets.Diagnostic → Prop)
      (allowed : Input → Iets.Job → Demand Fact (Hydra.Realization.Interpretation String String Artifact)) (facts : Set Fact),
    chosen ∈ (Release.published history run.attempt result inventory fatal allowed Iets.Job.drvPath
      (fun _ => none) (fun _ => []) names view facts recorded).eligible (registeredJobs run) ↔
      (↑(registeredJobs run) : Set (List String)) = inventory ∧
      (∀ name d, result.discovery.report name = some (.error d) → ¬ fatal name d) ∧
      ∀ n : registeredJobs run, ∃ i ∈ allowed original (job n.val) facts, ∀ b ∈ rows n.val,
        i.output (job n.val).drvPath b.selection.output = b.outputPath.bind view.resolve := by
  intro chosen names rows original
  have usable : AddressedClosure.usable view.references view.resolve view.accepted (⋃ n, Set.range (chosen n)) :=
    (Release.usable_iUnion view _).mpr fun n => by
      have ok := Protocol.JointObservation.delivered_iff.mp (delivered n); unfold Joint.check at ok
      exact checkDestination_usable (query n).selected ok (coherent n)
  have resolved (n : registeredJobs run) (k : names n.val) : view.resolve (chosen n k).path = some (chosen n k) :=
    resolves (coherent n) _ (by change chosen n k ∈ {a | a ∈ (receiving n).roots}; rw [Joint.roots_eq (delivered n)]; exact Set.mem_range_self k)
  have paths (n : registeredJobs run) (b : Build) (hb : b ∈ rows n.val) (k : names n.val) (same : b.selection.output = k.val) :
      b.derivationPath = (job n.val).drvPath ∧ b.outputPath = some (chosen n k).path :=
    ⟨((matchesBundle_iff ..).mp (checked n) b hb).1,
      ((matchesBundle_iff ..).mp (checked n) b hb).2.1.trans (by rw [same]; exact (query n).selected.terminalOutputs k)⟩
  refine ⟨usable, fun n k => ⟨resolved n k, fun drv path => ⟨by rintro ⟨b, hb, same, rfl, rfl⟩; exact paths n b hb k same,
    by rintro ⟨rfl, rfl⟩; obtain ⟨b, hb, same⟩ := (selected_outputs success n.val (job n.val) _).mp k.property
       exact ⟨b, hb, same, paths n b hb k same⟩⟩⟩, fun inventory fatal allowed facts => ?_⟩
  rw [Release.mem_published_iff, and_iff_left usable]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun n => ?_
  have outputs := selected_outputs success n.val (job n.val); rw [member n]
  simp only [Evaluation.Outcome.present.injEq, exists_eq_left', source,
    Hydra.Realization.mem_admissibleResults_iff, Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq]
  refine ⟨fun ⟨i, adm, sup⟩ => ⟨i, adm, fun b hb => ?_⟩, fun ⟨i, adm, sup⟩ => ⟨i, adm, fun k => ?_⟩⟩
  · let k : names n.val := ⟨b.selection.output, (outputs _).mpr ⟨b, hb, rfl⟩⟩
    rw [(paths n b hb k rfl).2, Option.bind_some, resolved n k]; exact sup k
  · obtain ⟨b, hb, same⟩ := (outputs _).mp k.property
    have answer := sup b hb; rwa [same, (paths n b hb k same).2, Option.bind_some, resolved n k] at answer

end Run

section Substitution
open Hydra.Store.PublicationEvidence Hydra.JobPublication

/-- A successful display provides a complete test order for each job. The
display supplies query names without justifying a path or a publication. -/
public theorem display_order {run : DurableReceipt} {evaluation : EvaluationStatus}
    {builds : Array Build} {accounting : DurableEvaluator.Accounting} {message : Option String}
    (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    (name : List String) (job : Iets.Job) :
    let names := (request run name job).names
    ∃ order : List names,
      order.map Subtype.val =
        (builds.toList.filter (·.selection.name == name)).map (·.selection.output) ∧
      ∀ (replacement original : Set (Input × (names → Artifact))) source,
        reads replacement source order ⊆ reads original source order ↔
          ∀ queries, reads replacement source queries ⊆ reads original source queries := by
  intro names
  let rows := builds.toList.filter (·.selection.name == name)
  have inventory := selected_outputs success name job
  let output (b : {b // b ∈ rows}) : names := ⟨b.val.selection.output, (inventory _).mpr ⟨_, b.property, rfl⟩⟩
  refine ⟨rows.attach.map output,
    by rw [List.map_map]; exact List.attach_map_val (l := rows) (f := fun b : Build => b.selection.output),
    fun replacement original source => covering_reads_iff _ _ _ _ fun n => by
      obtain ⟨b, member, same⟩ := (inventory _).mp n.property
      exact List.mem_map.mpr ⟨⟨b, member⟩, List.mem_attach .., Subtype.ext same⟩⟩

/-- Fix the registered input and interpretation policy. A replacement introduces
no new finite replies exactly when every publishable admitted table can also
be served at one original cut. Other objects and cuts need not agree. -/
public theorem destination_substitution_iff {Fact : Type*}
    {run : DurableReceipt} {name : List String} {job : Iets.Job} {history : History}
    (member : history.lookup run.attempt name =
      some (⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩, job))
    (records : List (Journal.Attempt × Evaluation.Result Nat String (Array String)
      (List String) Iets.Job Iets.Diagnostic))
    (allowed : Input → Iets.Job → Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact)
    (replacement original : ((request run name job).names → Artifact) →
      Set (DestinationObservation Artifact String)) :
    let names := (request run name job).names
    let input : Input := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
    let results := fun (h : History)
        (cuts : (names → Artifact) → Set (DestinationObservation Artifact String)) =>
      citedResults h run.attempt name (fun source j supplied =>
        {answer | ∃ view ∈ cuts answer, answer ∈ directResults (allowed source j)
          (fun _ => none) j.drvPath [] names view supplied}) facts
    let later := records.foldl (fun h (i, r) => h.record i r) history
    (∀ source queries, reads (results later replacement) source queries ⊆
      reads (results history original) source queries) ↔
      ∀ answer ∈ Realization.admissibleResults (allowed input job)
        (fun _ => none) job.drvPath [] names facts,
      ∀ next ∈ replacement answer,
        AddressedClosure.usable next.references next.resolve next.accepted (Set.range answer) →
        ∃ prev ∈ original answer, ∀ n : names,
          AddressedClosure.usable prev.references prev.resolve prev.accepted {answer n} := by
  intro names input results later
  rw [show results later replacement = results history replacement from
    citedResults_foldl_record history records _ facts member]
  refine ⟨fun refines answer adm next poss usable => ?_, fun keep source queries => ?_⟩
  · obtain ⟨other, kept, agrees⟩ := (reads_subset_iff ..).mp (refines input names.attach.toList)
      answer ⟨job, member, next, poss, adm, usable⟩
    have : other = answer := funext fun n => agrees n (by simp)
    subst other; obtain ⟨_, _, prev, perm, _, acc⟩ := kept
    exact ⟨prev, perm, (usable_range_iff ..).mp acc⟩
  · refine (reads_subset_iff ..).mpr fun answer ⟨j, bound, next, poss, adm, usable⟩ => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (bound.symm.trans member))
    obtain ⟨prev, perm, acc⟩ := keep answer adm next poss usable
    exact ⟨answer, ⟨_, member, prev, perm, adm, (usable_range_iff ..).mpr acc⟩, by simp⟩

end Substitution
end Hydra.Web.Jobsets.PublicationReads

namespace Hydra.Web.Jobsets.Publication
open Hydra.Jobset Hydra.Completion Hydra.Store Hydra.WP

section Selected
open PublicationEvidence PublicationRefinement

-- The loops may reject a request early. None can produce a positive
-- receipt without executing the subsequent receiving read.
private theorem no_success {α β γ : Type} {xs : Array α} {state : γ}
    {step : α → Option (Option β) × γ → IO (ForInStep (Option (Option β) × γ))} {s t : World} {out}
    (run : forIn xs (none, state) step s = .ok out t)
    (safe : ∀ x b s y t, step x b s = .ok y t → y.value.1 = none ∨ y.value.1 = some none) :
    out.1 = none ∨ out.1 = some none := by
  have inv := show ∀ (l : List α) (b : Option (Option β) × γ) s, (b.1 = none ∨ b.1 = some none) →
      forIn l b step s = .ok out t → out.1 = none ∨ out.1 = some none by
    intro l; induction l with
    | nil => intro b s h ok; rw [List.forIn_nil] at ok; exact (EIO.pure_ok ok).1 ▸ h
    | cons x l ih =>
      intro b s _ ok; rw [List.forIn_cons] at ok; obtain ⟨y, u, first, rest⟩ := EIO.bind_ok ok
      cases y with
      | done b => exact (EIO.pure_ok rest).1 ▸ safe x _ s (.done b) u first
      | yield b => exact ih b u (safe x _ s (.yield b) u first) rest
  rw [← Array.forIn_toList] at run; exact inv xs.toList (none, state) s (.inl rfl) run

private theorem winners {d : Destination} {pool rows} {receipt : Receipt} {s t : World}
    (ok : d.captureWinners pool rows s = .ok (some receipt) t) :
    ∃ handles tag a b attachments,
      d.registry.observeSelectedWithAttachments handles tag a = .ok (some (receipt, attachments)) b := by
  unfold Destination.captureWinners at ok
  obtain ⟨⟨flag, _, _⟩, _, loop, rest⟩ := EIO.bind_ok ok
  rcases no_success loop (fun ⟨_, _⟩ b s y t h => by
      apply Triple.of_ok h; set_option experimental.vcgen true in vcgen <;> (subst_vars; simp)) with
    h | h <;> change flag = _ at h <;> subst h
  · obtain ⟨_ | ⟨capture, extra⟩, _, read, rest⟩ := EIO.bind_ok rest
    · cases (EIO.pure_ok rest).1
    dsimp only at rest; split at rest
    · obtain ⟨⟨early, _⟩, _, loop, ret⟩ := EIO.bind_ok rest
      rcases no_success loop (fun ⟨_, _⟩ b s y t h => by
          dsimp only at h
          generalize Std.Stream.next? b.2.2.2 = src at h; generalize Std.Stream.next? b.2.2.1 = dst at h
          rcases src with _ | ⟨_ | _, _⟩ <;> rcases dst with _ | ⟨_, _⟩ <;>
            first
            | exact (EIO.pure_ok h).1 ▸ .inl rfl
            | (dsimp only at h; split at h
               · obtain ⟨_, _, _, r⟩ := EIO.bind_ok h; exact (EIO.pure_ok r).1 ▸ .inl rfl
               · exact (EIO.pure_ok h).1 ▸ .inr rfl)) with
        h | h <;> change early = _ at h <;> subst h
      · simp only at ret; split at ret
        · cases (EIO.pure_ok ret).1; unfold Destination.captureSelectedOrigins at read
          obtain ⟨⟨flag, _, _⟩, _, loop, rest⟩ := EIO.bind_ok read
          rcases no_success loop (fun ⟨_, _⟩ b s y t h => by
              apply Triple.of_ok h; set_option experimental.vcgen true in vcgen <;> (subst_vars; simp)) with
            h | h <;> change flag = _ at h <;> subst h
          · obtain ⟨_, _, _, rest⟩ := EIO.bind_ok rest
            obtain ⟨_ | ⟨_, _⟩, _, observed, rest⟩ := EIO.bind_ok rest
            · cases (EIO.pure_ok rest).1
            obtain ⟨_, _, _, ret'⟩ := EIO.bind_ok rest; cases (EIO.pure_ok ret').1; exact ⟨_, _, _, _, _, observed⟩
          · cases (EIO.pure_ok rest).1
        · cases (EIO.pure_ok ret).1
      · cases (EIO.pure_ok ret).1
    · cases (EIO.pure_ok rest).1
  · cases (EIO.pure_ok rest).1

private theorem selected_read {d : Destination} {pool : EvidencedPool}
    {requests : Array Request} {selections : Array Selection} {s t : World} {builds : Array Build}
    (run : d.readSelected pool selections requests s = .ok builds t)
    {build : Build} (mem : build ∈ builds) {path} (shown : build.outputPath = some path) :
    ∃ receipt history handles tag a b attachments,
      d.registry.observeSelectedWithAttachments handles tag a = .ok (some (receipt, attachments)) b ∧
      exactSelections selections history = true ∧ display d.name requests history receipt = some builds := by
  unfold Destination.readSelected at run
  obtain ⟨rows, u, _, rest⟩ := EIO.bind_ok run
  let old := rows.map fun (q, r) => q.history d.name r.status
  have changed : builds ≠ old := fun h => by
    subst h; obtain ⟨⟨_, _⟩, _, hEq⟩ := Array.mem_map.mp mem; cases hEq ▸ shown
  dsimp +zetaHave only at rest; split at rest
  · rename_i inventory
    obtain ⟨_ | (_ | receipt), v, read, ret⟩ := EIO.bind_ok rest
    · cases changed (EIO.pure_ok ret).1.symm
    · cases changed (EIO.pure_ok ret).1.symm
    · obtain ⟨_, _, _, _, _, ok⟩ := winners (EIO.lift_toBaseIO_ok read)
      change (pure ((display d.name requests old receipt).getD old) : IO _) v = .ok builds t at ret
      cases eq : display d.name requests old receipt <;> rw [eq] at ret
      · cases changed (EIO.pure_ok ret).1.symm
      · obtain ⟨hEq, _⟩ := EIO.pure_ok ret; cases hEq; exact ⟨_, _, _, _, _, _, _, ok, inventory, eq⟩
  · cases changed (EIO.pure_ok rest).1.symm

private theorem opened_config {tools : Tools} {cfg : Config} {d : Destination} {a b : World}
    (opened : openDestination tools cfg a = .ok d b) :
    d.registry.nix = tools.nix ∧ d.registry.client = ⟨tools.nixStore, cfg.store⟩ ∧
      d.registry.destination = cfg.destination ∧ d.registry.storeDir = tools.storeDir ∧
      d.name = cfg.destination ∧ ∃ u v, IO.FS.realPath cfg.rootDirectory u = .ok d.registry.directory v := by
  apply Triple.of_ok opened; unfold openDestination Retention.openLocal
  set_option experimental.vcgen true in vcgen <;> simp_all [Config.client]
  all_goals (subst_vars; first | rfl | exact ⟨_, _, ‹_›⟩)

/-- One visible path requires a joint capture at the configured destination.
All rows use its roots in order. Faithful registrations and acceptance of the
verified paths at the final observation give joint usability. A separately
checked delivery of this receipt gives transfer from its coherent origin. -/
public theorem Destination.selected_capture {tools : Tools} {cfg : Config} {d : Destination}
    {pool : EvidencedPool} {requests : Array Request} {selections : Array Selection}
    {a b s t : World} {builds : Array Build}
    (opened : openDestination tools cfg a = .ok d b) (run : d.readSelected pool selections requests s = .ok builds t)
    {build : Build} (mem : build ∈ builds) {path} (shown : build.outputPath = some path) :
    ∃ (registry : Retention.Registry) (receipt : Receipt), ∃ handles tag attachments i j
        history expected start u v finish stdout live,
      registry.nix = tools.nix ∧ registry.client = ⟨tools.nixStore, cfg.store⟩ ∧
      registry.destination = cfg.destination ∧ registry.storeDir = tools.storeDir ∧
      (∃ p q, IO.FS.realPath cfg.rootDirectory p = .ok registry.directory q) ∧
      registry.observeSelectedWithAttachments handles tag i = .ok (some (receipt, attachments)) j ∧
      (builds.toList.map Build.selection).Perm selections.toList ∧
      display cfg.destination requests history receipt = some builds ∧ builds.size = receipt.roots.size ∧
      (∀ (n : Nat) (h : n < builds.size) (k : n < receipt.roots.size),
        builds[n].outputPath = some receipt.roots[n].path ∧ builds[n].publication = some ⟨cfg.destination, true, none⟩) ∧
      capture registry.nix registry.client ⟨cfg.destination, tag, tools.storeDir⟩ receipt.roots
        (some expected) start = .ok receipt finish ∧
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      PublicationEvidence.Query registry.nix registry.client ⟨cfg.destination, tag, tools.storeDir⟩ receipt.roots live v finish ∧
      ∀ receiver : JobPublication.DestinationObservation Artifact String,
        (∀ p row, live[p]? = some row →
          receiver.resolve p = some (row.artifact p) ∧
            receiver.references (row.artifact p) = {address | address ∈ row.references}) →
        (∀ p ∈ receipt.table.toList.map Prod.fst, ∀ x, receiver.resolve p = some x → x ∈ receiver.accepted) →
        let roots := {x | x ∈ receipt.roots}
        AddressedClosure.usable receiver.references receiver.resolve receiver.accepted roots ∧
        (∀ x ∈ receipt.roots, receiver.resolve x.path = some x) ∧
        ∀ request transcript origin (q : Joint.Query request transcript origin)
          (worker : JobPublication.DestinationObservation Artifact String),
          Protocol.JointObservation.Delivered Joint.check q receipt →
          Coherent origin.table worker.references worker.resolve worker.accepted →
          JobPublication.Transfer worker receiver roots := by
  obtain ⟨receipt, history, handles, tag, i, j, attachments, read, inventory, displayed⟩ :=
    selected_read run mem shown
  obtain ⟨nix, client, dest, dir, name, resolved⟩ := opened_config opened; rw [name] at displayed
  obtain ⟨_, count, size, rows⟩ := display_supported displayed
  have kept : builds.toList.map Build.selection = history.toList.map Build.selection :=
    List.ext_getElem (by simpa using count) fun n h k => by
      simp only [List.getElem_map, Array.getElem_toList]
      rw [rows n (by simpa using h) (by simpa using k) (by simpa [← size] using h)]
  rw [exactSelections_iff, ← kept] at inventory
  obtain ⟨_, expected, start, finish, captured⟩ := Joint.selected_capture read; rw [dest, dir] at captured
  obtain ⟨_, _, _, _, u, v, stdout, _, live, _, _, verify, last, same⟩ := capture_calls captured
  refine ⟨_, receipt, handles, tag, attachments, i, j, history, expected, start, u, v, finish,
    stdout, live, nix, client, dest, dir, resolved, read, inventory, displayed, size,
    fun n h k => by rw [rows n h (by rwa [← count]) k]; exact ⟨rfl, rfl⟩,
    captured, verify, last, fun receiver registration trusted => by
      intro roots; have coherent := Joint.verified_rows (receiver := receiver) same registration trusted
      exact ⟨receipt.usable coherent, fun x hx =>
        ((Joint.present_of_coherent coherent).1 x ((Hydra.Availability.mem_referenceClosure ..).mpr ⟨x, hx, .refl⟩)).1,
        fun _ _ _ _ _ delivery source => by rw [show roots = _ from Joint.roots_eq delivery]; exact Joint.transfer delivery source coherent⟩⟩

/-- For all the direct outputs of one admitted job, one displayed path
fixes one answer from a joint capture. The receiving observation refers
to the final query of that capture. The job and selection attribution,
physical registration fidelity and acceptance remain caller premises. -/
public theorem Destination.selected_direct {Fact : Type*}
    {tools : Tools} {cfg : Config} {d : Destination} {pool : EvidencedPool}
    {requests : Array Request} {selections : Array Selection} {a b s t : World} {builds : Array Build}
    (opened : openDestination tools cfg a = .ok d b) (run : d.readSelected pool selections requests s = .ok builds t)
    {build : Build} (mem : build ∈ builds) {path} (shown : build.outputPath = some path)
    {job : List String} {drv : String} {names : Set String} (index : names ≃ Fin builds.size)
    (admitted : ∀ i, builds[index i].selection = ⟨job, i.val⟩ ∧ builds[index i].derivationPath = drv) :
    ∃ (receipt : Receipt) (answer : names → Artifact), ∃ (registry : Retention.Registry),
      ∃ handles tag attachments i j history expected start u v finish stdout live,
      registry.nix = tools.nix ∧ registry.client = ⟨tools.nixStore, cfg.store⟩ ∧
      registry.destination = cfg.destination ∧ registry.storeDir = tools.storeDir ∧
      (∃ p q, IO.FS.realPath cfg.rootDirectory p = .ok registry.directory q) ∧
      registry.observeSelectedWithAttachments handles tag i = .ok (some (receipt, attachments)) j ∧
      display cfg.destination requests history receipt = some builds ∧
      (builds.toList.map Build.selection).Perm selections.toList ∧
      capture tools.nix ⟨tools.nixStore, cfg.store⟩ ⟨cfg.destination, tag, tools.storeDir⟩
        receipt.roots (some expected) start = .ok receipt finish ∧
      Command tools.nix ⟨tools.nixStore, cfg.store⟩ #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      PublicationEvidence.Query tools.nix ⟨tools.nixStore, cfg.store⟩ ⟨cfg.destination, tag, tools.storeDir⟩
        receipt.roots live v finish ∧
      Set.range answer = {x | x ∈ receipt.roots} ∧ (∀ i, builds[index i].outputPath = some (answer i).path) ∧
      ∀ receiver : JobPublication.DestinationObservation Artifact String,
        (∀ p row, live[p]? = some row →
          receiver.resolve p = some (row.artifact p) ∧
            receiver.references (row.artifact p) = {address | address ∈ row.references}) →
        (∀ p ∈ receipt.table.toList.map Prod.fst, ∀ x, receiver.resolve p = some x → x ∈ receiver.accepted) →
        (∀ i, (builds[index i].outputPath.bind receiver.resolve) = some (answer i)) ∧
        ∀ (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact)) facts,
          answer ∈ JobPublication.directResults allowed (fun _ => none) drv [] names receiver facts ↔
          ∃ interpretation ∈ allowed facts, ∀ i,
            interpretation.output builds[index i].derivationPath builds[index i].selection.output =
              builds[index i].outputPath.bind receiver.resolve := by
  obtain ⟨registry, receipt, handles, tag, attachments, i, j, history, expected, start, u, v, finish,
    stdout, live, nix, client, dest, dir, location, read, inventory, displayed, size, rows, captured,
    verify, last, semantics⟩ := Destination.selected_capture opened run mem shown
  have bound (i : names) : (index i).val < receipt.roots.size := size ▸ (index i).isLt
  let answer := fun i => receipt.roots[(index i).val]'(bound i)
  have roots : Set.range answer = {x | x ∈ receipt.roots} := by
    ext x; refine ⟨fun ⟨i, h⟩ => h ▸ Array.getElem_mem (bound i), fun member => ?_⟩
    obtain ⟨j, h, rfl⟩ := Array.getElem_of_mem member
    obtain ⟨i, hi⟩ := index.surjective ⟨j, by rwa [size]⟩; exact ⟨i, by simp [answer, hi]⟩
  have paths (i) : builds[index i].outputPath = some (answer i).path := (rows _ (index i).isLt (bound i)).1
  refine ⟨receipt, answer, registry, handles, tag, attachments, i, j, history,
    expected, start, u, v, finish, stdout, live, nix, client, dest, dir,
    location, read, displayed, inventory, nix ▸ client ▸ captured, nix ▸ client ▸ verify,
    nix ▸ client ▸ last, roots, paths, fun receiver faithful accepted => ?_⟩
  obtain ⟨usable, resolves, _⟩ := semantics receiver faithful accepted
  have resolved (i) : builds[index i].outputPath.bind receiver.resolve = some (answer i) := by
    rw [paths]; exact resolves _ (Array.getElem_mem (bound i))
  refine ⟨resolved, fun allowed facts => ?_⟩
  change (answer ∈ Hydra.Realization.admissibleResults allowed (fun _ => none) drv [] names facts ∧
    AddressedClosure.usable receiver.references receiver.resolve receiver.accepted (Set.range answer)) ↔ _
  rw [roots, and_iff_left usable, Hydra.Realization.mem_admissibleResults_iff]
  simp only [Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq, exists_eq_left',
    fun i => (admitted i).1, fun i => (admitted i).2, resolved]

end Selected

section Http
open Lean Hydra.Store.PublicationEvidence Hydra.Web.Http.Observation
open Std.Http (URI)

/-- One visible path in a successful response identifies a joint capture
for all its rows. The selected endpoint and destination must be the ones
installed for this read. Delivery and continuity of authority are separate. -/
public theorem reserved_get {front : Jobset.Service} {service : RemoteService} {reserved : Hydra.Web.Jobsets.ReservedPublication}
    {req : Std.Http.Request Std.Http.Body.Stream} {p n epoch segment : String} {id : Nat}
    {path : URI.Path} {query : Option URI.Query} {ctx : Std.CancellationContext} {s a b : World}
    {tools : Tools} {cfg : Config} {bytes : ByteArray} (direct : RemoteService.scheduled service = none)
    (installed : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = some reserved)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service)
      (Hydra.Web.Jobsets.RemoteService.readRun service))
    (opened : openDestination tools cfg a = .ok (Hydra.Web.Jobsets.ReservedPublication.destination reserved) b)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode = some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (ok : ∃ response u, handleRequest front req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes) :
    ∃ (detail : Jobset.RunDetail), ∃ t rows r receipt requests c d,
      front.run p n epoch id s = .ok (some detail) t ∧
      bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
        else toJson detail).compress.toUTF8 ∧
      (RemoteService.durable service).inventoryPage (p,n) (id-1).toUInt64 1 s = .ok rows r ∧
      rows[0]? = some receipt ∧ receipt.binding.producer.historyEpoch = some epoch ∧ receipt.attempt.invocation.toNat = id ∧
      (∃ all u v store, (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
        List.Forall₂ (FromIntent store) (all.filter (·.1.origin.attempt == receipt.attempt)).toList requests.toList) ∧
      (Hydra.Web.Jobsets.ReservedPublication.destination reserved).readSelected (Hydra.Web.Jobsets.ReservedPublication.pool reserved)
        receipt.binding.selections requests c = .ok detail.run.builds d ∧
      ∀ build ∈ detail.run.builds, ∀ path, build.outputPath = some path →
        (∃ held tag expected start finish,
          capture tools.nix ⟨tools.nixStore, cfg.store⟩ ⟨cfg.destination, tag, tools.storeDir⟩
            held.roots (some expected) start = .ok held finish ∧ detail.run.builds.size = held.roots.size ∧
          ∀ (i : Nat) (h : i < detail.run.builds.size) (k : i < held.roots.size),
            detail.run.builds[i].outputPath = some held.roots[i].path ∧
            detail.run.builds[i].publication = some ⟨cfg.destination, true, none⟩) ∧
        ∀ q (r : Option (NamedResult.Result q)), q.build r ∉ detail.run.builds := by
  obtain ⟨_, _, answer, t, _, served, rendered⟩ :=
    (historical_body_iff front ctx s target method parts parsed bytes).mp ok
  have paired := served; rw [route] at paired
  obtain ⟨rows, r, receipt, _, all, u, v, _, _, store, _, _, _, requests, c, d,
      page, first, inv, epoch, _, _, inventory, _, _, _, ordered, selected⟩ :=
    selected_history direct installed paired
  refine ⟨answer.val, t, rows, r, receipt, requests, c, d, served, rendered, page, first, epoch,
    inv, ⟨all, u, v, store, inventory, ordered⟩, selected, fun build mem path shown => ?_⟩
  obtain ⟨_, held, _, tag, _, _, _, _, expected, start, _, _, finish, _, _,
      nix, client, _, _, _, _, _, _, sizes, ordered, captured, _⟩ :=
    Destination.selected_capture opened selected mem shown
  refine ⟨⟨held, tag, expected, start, finish, nix ▸ client ▸ captured, sizes, ordered⟩,
    fun q r conflicting => by
      obtain ⟨i, h, eq⟩ := Array.getElem_of_mem conflicting
      have yes := eq ▸ (ordered i h (by rwa [← sizes])).2; rw [(q.displayed r path).2.2.1] at yes; contradiction⟩
end Http

section Trigger
open Hydra.Controller Hydra.Evaluator DurableEvaluator IetsDurableEvaluator DurableService NativeAttribution Hydra.Web.Http.ReadRecovery Std.WP
open Hydra.Web.Http.Observation (browser_start)

variable {service : RemoteService} {run : DurableReceipt} {s t : World}

private theorem awaited {tasks : Array (Task (Except IO.Error Bool))}
    {evaluation : Except IO.Error Unit} {complete : Bool}
    (done : Hydra.Web.Jobsets.awaitBuilds tasks evaluation s = .ok complete t) :
    evaluation = .ok () := by
  unfold Hydra.Web.Jobsets.awaitBuilds at done
  obtain ⟨⟨_, _⟩, _, loop, finish⟩ := EIO.bind_ok done
  obtain ⟨_, _, valid, _⟩ := EIO.bind_ok finish; obtain ⟨rfl, _⟩ := IO.ofExcept_ok valid
  clear done finish valid; rw [← Array.forIn_toList] at loop
  generalize tasks.toList = xs at loop; generalize true = active at loop
  induction xs generalizing evaluation active s with
  | nil => rw [List.forIn_nil] at loop; exact congrArg Prod.fst (EIO.pure_ok loop).1
  | cons x xs ih =>
    rw [List.forIn_cons] at loop; obtain ⟨_, _, read, rest⟩ := EIO.bind_ok loop
    obtain ⟨answer, _, _, result⟩ := EIO.bind_ok read
    cases answer <;> obtain ⟨rfl, rfl⟩ := EIO.pure_ok result
    · cases ih _ rest
    · exact ih _ rest

/-- The initial IO state of the session call after opening a direct
resolver and allocating both local arrays and the consumption flag. -/
public def sessionStart (d : World) : World :=
  let tasks := IO.mkRef (#[] : Array (Task (Except IO.Error Bool))) d
  let confirmed := IO.mkRef (#[] : Array (RealizationHandoff.SelectedIntent × Completion.Key)) tasks.state
  (Std.Mutex.new true confirmed.state).state

private theorem tryCatch_bind_throw_ok {ε α β : Type} {x : EIO ε α} {cleanup : ε → EIO ε β}
    {a : α} {s t : World}
    (h : tryCatch x (fun err => cleanup err >>= fun _ => throw err) s = .ok a t) :
    x s = .ok a t := by
  have hwp := (Spec.tryCatch_MonadExcept_EIO x (fun err => cleanup err >>= fun _ => throw err)
    (fun r v => r = a → v = t → x s = .ok a t) (fun _ _ => True)).le_wp s ?_
  · rw [EIO.wp_apply_eq] at hwp
    change match tryCatch x (fun err => cleanup err >>= fun _ => throw err) s with
      | .ok r v => r = a → v = t → x s = .ok a t
      | .error _ _ => True at hwp
    rw [h] at hwp
    exact hwp rfl rfl
  · rw [EIO.wp_apply_eq]
    cases hxs : x s with
    | ok r v => intro hr hv; subst hr hv; exact rfl
    | error err u =>
      dsimp only
      refine EIO.instWPMonad.bind_le_wp_bind (cleanup err) (fun _ => throw err) _ _ u ?_
      rw [EIO.wp_apply_eq]
      cases cleanup err u with
      | ok _ v => exact (Spec.throw_EIO err _ _).le_wp v trivial
      | error _ _ => trivial

/-- Even when some realizations are unsettled, a successful controller
return requires the direct session to have returned a marker. -/
public theorem coordinated {complete}
    (done : Hydra.Web.Jobsets.RemoteService.coordinateSingle service run s = .ok complete t) :
    ∃ attached d callback marker w,
      (RemoteService.evaluator service).open run s = .ok attached d ∧
      attached.coordinate (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)) 32
        { maxIdlePolls := 1200, wait := IO.sleep 250 } callback (sessionStart d) = .ok (.ok marker) w := by
  unfold Hydra.Web.Jobsets.RemoteService.coordinateSingle at done
  obtain ⟨attached, d, connected, done⟩ := EIO.bind_ok done
  obtain ⟨_, _, a1, done⟩ := EIO.bind_ok done; obtain ⟨_, _, a2, done⟩ := EIO.bind_ok done
  obtain ⟨_, u, a3, done⟩ := EIO.bind_ok done; obtain ⟨consumed, _, tried, done⟩ := EIO.bind_ok done
  obtain ⟨_, _, _, done⟩ := EIO.bind_ok done
  obtain ⟨_, checked, _⟩ := EIO.tryFinally_ok tried
  obtain rfl := awaited (tryCatch_bind_throw_ok done)
  obtain ⟨answer, w, action, rest⟩ := EIO.bind_ok (EIO.lift_toBaseIO_ok checked)
  have hStart : sessionStart d = u := by
    simp only [sessionStart, EIO.lift_BaseIO_ok a1, EIO.lift_BaseIO_ok a2, EIO.lift_BaseIO_ok a3]
  cases answer with
  | ok marker => exact ⟨attached, d, _, marker, w, connected, hStart ▸ action⟩
  | error reason => exfalso; cases reason <;> first
    | exact EIO.throw_ok_absurd rest
    | (rename_i err; cases err <;> first
      | (obtain ⟨_, _, _, hthrow⟩ := EIO.bind_ok rest; exact EIO.throw_ok_absurd hthrow)
      | exact EIO.throw_ok_absurd rest)
open Lean (toJson)
open Std.Http (URI Header)
open Std.Async (ContextAsync EAsync)
open Hydra.Web.Http.Observation (handleRequest registered_reply)
open Hydra.Web.Jobsets.NativeAttribution (singleton)
open Hydra.Store.PublicationEvidence
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × JobsetRunRegistry.Run ByteArray ByteArray)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Journal.Attempt → Prop

/-- Primary and retained evaluator routes in gateway order. -/
public def directRoutes (remote : RemoteConfig) :=
  remote.evaluator.toList.toArray ++ remote.retainedEvaluators

/-- Follow a durable submission through direct recovery into the reserved
historical response. The GET reads from a descendant of the protection
point for the submission. Scheduling, request association and delivery are caller
obligations. A previously bound session can complete without Start. -/
public theorem trigger_capture {front : Jobset.Service} {current : Port}
    {p n token epoch segment : String} {body bytes : ByteArray}
    {post get : Std.Http.Request Std.Http.Body.Stream} {postPath getPath : URI.Path}
    {query₁ query₂ : Option URI.Query} {value : Header.Value} {id : Nat} {replayed complete : Bool}
    {ctx₁ ctx₂ : Std.CancellationContext} {c e g h i j : World} {issued : Issued} {before : Log} {late : View}
    {reserved : Hydra.Web.Jobsets.ReservedPublication} {tools : Tools} {cfg : Config}
    (start : @Jobset.Service.trigger front = (RemoteService.durable service).trigger
      (fun run => Hydra.Web.Jobsets.RemoteService.reconcile service run))
    (uses : (RemoteService.durable service).Uses current)
    (target : post.line.uri = .originForm postPath query₁) (method : post.line.method = .post)
    (parts : postPath.segments.mapM URI.EncodedSegment.decode = some #["api", "v1", "jobsets", p, n, "trigger"])
    (header : post.line.headers.get? (Header.Name.ofString! "content-type") = some value)
    (media : ((value.value.splitOn ";").headD "").trimAscii.toString.toLower = "application/json")
    (decoded : Http.Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (EAsync.lift (Http.Trigger.submit front p n body)) : ContextAsync _) ctx₁ s).val.get =
      .ok (Http.Trigger.reply (.registered id replayed)))
    (covered : Protects before (RemoteService.durable service) current p n token false replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) late) (direct : RemoteService.scheduled service = none)
    (configured : RemoteService.evaluator service =
      Resolver.combine ((directRoutes (RemoteService.remote service)).map fun route =>
        resolver route.authority route.endpoint none (fun job _ => WorkEvidence.encode job.drvPath job.outputs)
          (RemoteService.remote service).reconstructionBytes))
    (coordinator : ∀ run x, (RemoteService.durable service).register (p, n) token false s =
      .ok (.accepted run replayed) x → Hydra.Web.Jobsets.RemoteService.coordinateSingle service run c = .ok complete e ∧
      ∀ attached d, (RemoteService.evaluator service).open run c = .ok attached d →
        ∃ v, attached.observe (sessionStart d) = .ok (.ok .registered) v)
    (later : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 g =
      .ok (Protocol.JobsetRegistryRead.observe late (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) h)
    (installed : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = some reserved)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service)
      (Hydra.Web.Jobsets.RemoteService.readRun service))
    (opened : openDestination tools cfg i = .ok (Hydra.Web.Jobsets.ReservedPublication.destination reserved) j)
    (uri : get.line.uri = .originForm getPath query₂) (read : get.line.method = .get)
    (segments : getPath.segments.mapM URI.EncodedSegment.decode = some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (returned : ∃ response u, handleRequest front get ctx₂ g = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes) :
    ∃ run x raw attached callback marker v w route operation endpoint m d y z result,
      (RemoteService.durable service).register (p, n) token false s = .ok (.accepted run replayed) x ∧
      Hydra.Web.Jobsets.RemoteService.coordinateSingle service run c = .ok complete e ∧
      (RemoteService.evaluator service).open run c = .ok attached d ∧
      attached.observe (sessionStart d) = .ok (.ok .registered) v ∧
      attached.coordinate (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)) 32
        { maxIdlePolls := 1200, wait := IO.sleep 250 } callback (sessionStart d) = .ok (.ok marker) w ∧
      (liftM IO.checkCanceled : IO Bool) v = .ok false y ∧
      (RemoteService.durable service).Recorded current (p, n) token false replayed raw s x ∧
      run.scope = (p, n) ∧ run.triggerId = token ∧ run.force = false ∧ Decodes (p, n) token raw run ∧
      (Hydra.Web.Jobsets.RemoteService.reconcile service run false x).state =
        ((liftM (EAsync.lift (Http.Trigger.submit front p n body)) : ContextAsync _) ctx₁ s).state ∧
      run.attempt.invocation.toNat = id ∧ run.binding.producer.historyEpoch = some epoch ∧
      (directRoutes (RemoteService.remote service)).filter (fun r => r.authority == route.authority) = #[route] ∧
      run.binding.producer.authority = some route.authority ∧ run.binding.producer.operation = some operation ∧
      EvaluationAdmission.endpointFor route.authority route.endpoint
        (RemoteService.remote service).reconstructionBytes m = .ok endpoint d ∧
      endpoint.start ⟨run.attempt, run.binding.producer.profile⟩ run.binding.producer.journalSource
        operation y = .ok (.ok result) z ∧
      (RemoteService.durable service).inventoryPage (p,n) (id-1).toUInt64 1 g = .ok #[run] h ∧
      ∃ (detail : Jobset.RunDetail), ∃ t requests u v all l k store,
        front.run p n epoch id g = .ok (some detail) t ∧
        bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
          else toJson detail).compress.toUTF8 ∧
        (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe l = .ok all k ∧
        List.Forall₂ (FromIntent store) (all.filter (·.1.origin.attempt == run.attempt)).toList requests.toList ∧
        (Hydra.Web.Jobsets.ReservedPublication.destination reserved).readSelected (Hydra.Web.Jobsets.ReservedPublication.pool reserved)
          run.binding.selections requests u = .ok detail.run.builds v ∧
        ∀ build ∈ detail.run.builds, ∀ path, build.outputPath = some path →
          ∃ held tag expected first last,
            capture tools.nix ⟨tools.nixStore, cfg.store⟩ ⟨cfg.destination, tag, tools.storeDir⟩
              held.roots (some expected) first = .ok held last ∧ detail.run.builds.size = held.roots.size ∧
            ∀ (i : Nat) (h : i < detail.run.builds.size) (k : i < held.roots.size),
              detail.run.builds[i].outputPath = some held.roots[i].path ∧
              detail.run.builds[i].publication = some ⟨cfg.destination, true, none⟩ := by
  obtain ⟨_, paired⟩ := browser_start start uses target method parts header media
  obtain ⟨number, reused, equal, accepted⟩ := paired decoded taken
  cases registered_reply.mp (Prod.ext rfl equal : Http.Trigger.reply (.registered id replayed) = Http.Trigger.reply (.registered number reused))
  obtain ⟨num, flag, reply, submitted⟩ := Hydra.Web.Http.Observation.accepted_submission start decoded taken
  cases registered_reply.mp (Prod.ext rfl reply : Http.Trigger.reply (.registered id replayed) = Http.Trigger.reply (.registered num flag))
  obtain ⟨_, _, parsedPost, dispatched⟩ := Hydra.Web.Http.Observation.submit_registered_iff.mp submitted
  rw [decoded] at parsedPost; cases parsedPost
  obtain ⟨valid, call⟩ := Hydra.Web.Http.Observation.registration_iff.mp dispatched; rw [start] at call
  obtain ⟨⟨run, _⟩, x, registration, number, woke⟩ := (registered_iff valid).mp call
  obtain ⟨raw, stored, matched⟩ := register_recorded uses registration
  obtain ⟨done, unbound⟩ := coordinator _ _ registration
  obtain ⟨attached, d, callback, marker, w, connected, action⟩ := coordinated done
  obtain ⟨v₀, first⟩ := unbound _ _ connected; have linked := connected; rw [configured] at connected
  have hit := protected_page serving (covered raw x stored); rw [← matched.attempt, number] at hit
  have latePage := later; rw [hit] at latePage; have exactPage := singleton uses matched latePage
  obtain ⟨_, _, _, scope, key, force, decodedRun, _, _, _,
      evaluator, operation, endpoint, m, y, z, result, unique, auth, op, resolved, permitted, called⟩ :=
    accepted covered serving uses later exactPage (by simp : run ∈ #[run]) connected first action
  obtain ⟨detail, t, _, r, receipt, requests, u, v, answer, data, seen, head, epoch, id,
      ⟨all, l, k, store, observed, ordered⟩, selected, positive⟩ :=
    reserved_get direct installed route opened uri read segments parsed returned
  rw [exactPage] at seen; cases seen; cases head; rw [← decodedRun.attempt] at called
  exact ⟨run, x, raw, attached, callback, marker, v₀, w, evaluator, operation, endpoint, m, d, y, z, result,
    registration, done, linked, first, action, permitted, stored, scope, key, force,
    matched, woke, id, epoch, unique, auth, op, resolved, called, exactPage,
    detail, t, requests, u, v, all, l, k, store, answer, data, observed, ordered, selected,
    fun build mem path shown => (positive build mem path shown).1⟩
end Trigger
end Hydra.Web.Jobsets.Publication
