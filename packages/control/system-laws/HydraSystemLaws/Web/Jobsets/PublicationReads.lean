module

public import HydraWeb.Jobsets.Verdict
public import HydraWeb.Jobsets.PublicationPaths
public import HydraWebGatewayLaws.Jobsets.Verdict
public import HydraWebGatewayLaws.Jobsets.PublicationPaths
public import HydraNixApi.Report
public import HydraEvaluationLaws.Execution.JobPublication.Reads
public import HydraEvaluationLaws.Execution.JobPublication.Substitution
public import HydraEvaluationLaws.Execution.PublishedRelease
public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraFoundationProof.WP
import HydraSystemLaws.Store.PublicationRefinement.Joint.Interval
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraStore.PublicationEvidence
import all HydraSystemLaws.Store.PublicationRefinement
import all HydraWeb.Jobsets.Verdict
import all HydraWeb.Jobsets.PublicationPaths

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
  ⟨job.drvPath, [], ((run.binding.selections.toList.filter (·.name == name)).map
    Selection.output).toFinset⟩

variable {run : DurableReceipt} {name : List String} {job : Iets.Job}
    {evaluation : EvaluationStatus} {builds : Array Build}
    {accounting : DurableEvaluator.Accounting} {message : Option String}

private theorem selected_outputs
    (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    (name : List String) (job : Iets.Job) (output : String) :
    output ∈ (request run name job).names ↔
      ∃ b ∈ builds.toList.filter (·.selection.name == name), b.selection.output = output := by
  have inventory := ((displayRun_succeeded_iff ..).mp success).2.2.2
  simp only [request, List.mem_toFinset, List.mem_map, List.mem_filter, ← inventory.mem_iff]
  exact ⟨fun ⟨_, ⟨⟨b, m, rfl⟩, s⟩, o⟩ => ⟨b, ⟨m, s⟩, o⟩,
    fun ⟨b, ⟨m, s⟩, o⟩ => ⟨_, ⟨⟨b, m, rfl⟩, s⟩, o⟩⟩

private theorem resolves {receipt : Receipt}
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : Coherent receipt.table view.references view.resolve view.accepted)
    (a : Artifact) (member : a ∈ receipt.roots) : view.resolve a.path = some a :=
  ((Joint.present_of_coherent coherent).1 a
    ((Hydra.Availability.mem_referenceClosure ..).mpr ⟨a, member, .refl⟩)).1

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
  let output (b : {b // b ∈ rows}) : req.names :=
    ⟨b.val.selection.output, (inventory _).mpr ⟨_, b.property, rfl⟩⟩
  let answer := query.selected.result.output
  let replies := rows.attach.map fun b => (output b, answer (output b))
  have covers (n : req.names) (a : Artifact) : (n, a) ∈ replies ↔ a = answer n := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨b, _, same⟩ := List.mem_map.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj same; rfl
    · subst h; obtain ⟨b, h, eq⟩ := (inventory _).mp n.property
      exact List.mem_map.mpr ⟨⟨b, h⟩, List.mem_attach ..,
        congrArg (fun i => (i, answer i)) (Subtype.ext eq : output ⟨b, h⟩ = n)⟩
  refine ⟨replies, ?_, ?_, covers, ?_⟩
  · unfold replies
    rw [List.map_map, ← List.attach_map_val (l := rows), List.map_eq_map_iff]
    intro b _
    have path := (((matchesBundle_iff ..).mp checked) b.val b.property).2.1.trans
      (query.selected.terminalOutputs (output b))
    exact Prod.ext rfl path.symm
  · apply (JobPublication.mem_reads_iff _ _ replies).mpr
    have ok := Protocol.JointObservation.delivered_iff.mp delivered
    unfold Joint.check at ok
    have cited := query.selected.cited_publication history member Iets.Job.drvPath rfl
      allowed facts admitted _ (fun _ _ h => h) ok coherent
    refine ⟨answer, by dsimp only [source]; rw [shown.property.1, shown.property.2]; exact cited,
      fun row h => by obtain ⟨b, _, rfl⟩ := List.mem_map.mp h; rfl⟩
  · rw [Joint.roots_eq delivered]; ext x
    change x ∈ replies.map Prod.snd ↔ _; rw [List.mem_map]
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
    {run : DurableReceipt} {name : List String} {job : Iets.Job}
    {evaluation : EvaluationStatus} {builds : Array Build}
    {accounting : DurableEvaluator.Accounting} {message : Option String}
    (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    {history : History}
    (member : history.lookup run.attempt name =
      some (⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩, job))
    {transcript : Store.Realization.ChainObservation} {origin receiving : Receipt}
    (query : Joint.Query (request run name job) transcript origin)
    (checked : matchesBundle name job transcript.terminal.output? builds = true)
    {nix : System.FilePath} {client : Nix.Client} {s t : World}
    (namespaceEq : query.scope.storeDir = origin.scope.storeDir)
    (selector : client.store = query.selector)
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
  have equal := (capture_calls captured).2.2.2.1 origin.table (by simp)
  have same : sameMetadata origin.table receiving.table = true := decide_eq_true equal.symm
  have delivery := (Joint.capture_iff (q := query) captured).mpr
    ⟨rfl, rfl, rfl, namespaceEq, selector, roots, agreesOnRows_of_sameMetadata same⟩
  -- First recover the ordered graph for the transcript itself. The caller
  -- policy is quantified only after the receiving identities have been fixed.
  obtain ⟨replies, paths, observed, graph, covered⟩ := displayed_reads success member query checked
    (fun _ _ _ => {(exactView transcript.observed origin.table).outputs}) (∅ : Set Unit)
    (Set.mem_singleton _) delivery (view := view) coherent
  have present (row) (h : row ∈ replies) : view.resolve row.2.path = some row.2 :=
    resolves coherent _ (show row.2 ∈ {x | x ∈ receiving.roots} from covered ▸ List.mem_map_of_mem h)
  have nonempty : replies ≠ [] := fun empty => by
    have h := receiving.checked
    simp only [checkClosure, Bool.and_eq_true] at h
    have noRoots : receiving.roots = #[] := Array.ext' (List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
      have : x ∈ {x | x ∈ receiving.roots} := by simpa using hx
      simp [← covered, empty] at this)
    simp [noRoots] at h
  refine ⟨replies, nonempty, paths, graph, covered, fun allowed facts source => ?_⟩
  have cite : history.lookup run.attempt name = some (original, job) := by
    dsimp only [original]; rw [shown.property.1, shown.property.2]; exact member
  have cover (n : req.names) : ∃ a, (n, a) ∈ replies := ⟨_, (graph n _).mpr rfl⟩
  have useRows := JobPublication.published_reads_iff cite [] allowed Iets.Job.drvPath
    (exactView transcript.observed origin.table).asDerivation [] view facts source replies cover
  simp only [List.foldl_nil, Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq,
    exists_eq_left'] at useRows
  refine useRows.trans ⟨?_, ?_⟩
  · rintro ⟨sameSource, ⟨i, admitted, supplies⟩, _⟩
    refine ⟨sameSource, i, admitted, fun b hb => ?_⟩
    have occurs := List.mem_map_of_mem (f := fun b : Build => (b.selection.output, b.outputPath)) hb
    rw [← paths] at occurs
    obtain ⟨r, hr, pair⟩ := List.mem_map.mp occurs
    rw [← (Prod.mk.inj pair).1, ← (Prod.mk.inj pair).2, Option.bind_some, present r hr]
    exact supplies _ hr
  · rintro ⟨sameSource, i, admitted, supplies⟩
    refine ⟨sameSource, ⟨i, admitted, fun r hr => ?_⟩, fun r hr => ?_⟩
    · have occurs := List.mem_map_of_mem (f := fun r : req.names × Artifact => (r.1.val, some r.2.path)) hr
      rw [paths] at occurs
      obtain ⟨b, hb, pair⟩ := List.mem_map.mp occurs
      have answer := supplies b hb
      rwa [(Prod.mk.inj pair).1, (Prod.mk.inj pair).2, Option.bind_some, present r hr] at answer
    · exact ((JobPublication.published_reads_iff cite [] (fun _ _ _ =>
        {(exactView transcript.observed origin.table).outputs}) Iets.Job.drvPath
        (exactView transcript.observed origin.table).asDerivation [] view (∅ : Set Unit)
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
    simp [checkClosure, List.all_eq_true, resolve, Metadata.artifact,
      root, table, Std.TreeMap.getElem?_insert, Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    intro _ _ row; split_ifs at row <;> cases row <;> simp
  refine ⟨closed _, closed _, Bool.eq_false_iff.mpr fun equal => ?_⟩
  have conflict := agreesOnRows_lookup equal (by simp [table] : (table "new")["/dep"]? = some ⟨"new", 1, #[]⟩)
  simp [table] at conflict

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
    (source : result.source =
      ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩)
    (job : List String → Iets.Job)
    (member : ∀ n : registeredJobs run, result.discovery.lookup n.val = .present (job n.val))
    {transcript : registeredJobs run → Store.Realization.ChainObservation}
    {origin receiving : registeredJobs run → Receipt}
    (query : ∀ n : registeredJobs run, Joint.Query (request run n.val (job n.val))
      (transcript n) (origin n))
    (checked : ∀ n, matchesBundle n.val (job n.val) (transcript n).terminal.output? builds = true)
    (delivered : ∀ n, Protocol.JointObservation.Delivered Joint.check (query n) (receiving n))
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : ∀ n, Coherent (receiving n).table view.references view.resolve view.accepted) :
    let chosen := fun n => (query n).selected.result.output
    let names := fun name => ((request run name (job name)).names : Set String)
    let rows := fun name => builds.toList.filter (·.selection.name == name)
    let original : Input :=
      ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
    AddressedClosure.usable view.references view.resolve view.accepted
      (⋃ n, Set.range (chosen n)) ∧
    (∀ (n : registeredJobs run) (k : names n.val),
      view.resolve (chosen n k).path = some (chosen n k) ∧
      ∀ drv path, (∃ b ∈ rows n.val, b.selection.output = k.val ∧
        b.derivationPath = drv ∧ b.outputPath = path) ↔
        drv = (job n.val).drvPath ∧ path = some (chosen n k).path) ∧
    ∀ (inventory : Set (List String)) (fatal : List String → Iets.Diagnostic → Prop)
      (allowed : Input → Iets.Job →
        Demand Fact (Hydra.Realization.Interpretation String String Artifact))
      (facts : Set Fact),
    chosen ∈ (Release.published history run.attempt result inventory fatal allowed Iets.Job.drvPath
      (fun _ => none) (fun _ => []) names view facts recorded).eligible (registeredJobs run) ↔
      (↑(registeredJobs run) : Set (List String)) = inventory ∧
      (∀ name d, result.discovery.report name = some (.error d) → ¬ fatal name d) ∧
      ∀ n : registeredJobs run, ∃ i ∈ allowed original (job n.val) facts, ∀ b ∈ rows n.val,
        i.output (job n.val).drvPath b.selection.output = b.outputPath.bind view.resolve := by
  intro chosen names rows original
  have usable : AddressedClosure.usable view.references view.resolve view.accepted
      (⋃ n, Set.range (chosen n)) := by
    apply (Release.usable_iUnion view _).mpr
    intro n
    have ok := Protocol.JointObservation.delivered_iff.mp (delivered n)
    unfold Joint.check at ok
    exact checkDestination_usable (query n).selected ok (coherent n)
  have resolved (n : registeredJobs run) (k : names n.val) :
      view.resolve (chosen n k).path = some (chosen n k) :=
    resolves (coherent n) _ (by change chosen n k ∈ {a | a ∈ (receiving n).roots}; rw [Joint.roots_eq (delivered n)]; exact Set.mem_range_self k)
  have paths (n : registeredJobs run) (b : Build) (hb : b ∈ rows n.val) (k : names n.val)
      (same : b.selection.output = k.val) :
      b.derivationPath = (job n.val).drvPath ∧ b.outputPath = some (chosen n k).path :=
    ⟨((matchesBundle_iff ..).mp (checked n) b hb).1,
      ((matchesBundle_iff ..).mp (checked n) b hb).2.1.trans (by rw [same]; exact (query n).selected.terminalOutputs k)⟩
  refine ⟨usable, fun n k => ⟨resolved n k, fun drv path => ⟨?_, ?_⟩⟩, ?_⟩
  · rintro ⟨b, hb, same, rfl, rfl⟩; exact paths n b hb k same
  · rintro ⟨rfl, rfl⟩; obtain ⟨b, hb, same⟩ := (selected_outputs success n.val (job n.val) _).mp k.property
    exact ⟨b, hb, same, paths n b hb k same⟩
  intro inventory fatal allowed facts
  rw [Release.mem_published_iff, and_iff_left usable]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun n => ?_
  have outputs := selected_outputs success n.val (job n.val)
  rw [member n]
  simp only [Evaluation.Outcome.present.injEq, exists_eq_left', source,
    Hydra.Realization.mem_admissibleResults_iff, Hydra.Realization.Interpretation.resolveChain_nil,
    Option.some.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, admitted, supplies⟩; refine ⟨i, admitted, fun b hb => ?_⟩
    let k : names n.val := ⟨b.selection.output, (outputs _).mpr ⟨b, hb, rfl⟩⟩
    rw [(paths n b hb k rfl).2, Option.bind_some, resolved n k]; exact supplies k
  · rintro ⟨i, admitted, supplies⟩; refine ⟨i, admitted, fun k => ?_⟩
    obtain ⟨b, hb, same⟩ := (outputs _).mp k.property
    have answer := supplies b hb
    rwa [same, (paths n b hb k same).2, Option.bind_some, resolved n k] at answer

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
  let output (b : {b // b ∈ rows}) : names :=
    ⟨b.val.selection.output, (inventory _).mpr ⟨_, b.property, rfl⟩⟩
  refine ⟨rows.attach.map output, ?_, fun replacement original source =>
    covering_reads_iff _ _ _ _ fun n => ?_⟩
  · rw [List.map_map]
    exact List.attach_map_val (l := rows) (f := fun b : Build => b.selection.output)
  · obtain ⟨b, member, same⟩ := (inventory _).mp n.property
    exact List.mem_map.mpr ⟨⟨b, member⟩, List.mem_attach .., Subtype.ext same⟩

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
  constructor
  · intro refines answer admissible next possible usable
    have valid : (input, answer) ∈ results history replacement :=
      ⟨job, member, next, possible, admissible, usable⟩
    obtain ⟨other, kept, agrees⟩ := (reads_subset_iff ..).mp
      (refines input names.attach.toList) answer valid
    have equal : other = answer := funext fun n => agrees n (by simp)
    subst other
    obtain ⟨_, _, prev, permitted, _, accepted⟩ := kept
    exact ⟨prev, permitted, (usable_range_iff ..).mp accepted⟩
  · intro keep source queries
    apply (reads_subset_iff ..).mpr
    rintro answer ⟨j, bound, next, possible, admissible, usable⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (bound.symm.trans member))
    obtain ⟨prev, permitted, accepted⟩ := keep answer admissible next possible usable
    exact ⟨answer, ⟨_, member, prev, permitted, admissible, (usable_range_iff ..).mpr accepted⟩,
      by simp⟩

end Substitution

end Hydra.Web.Jobsets.PublicationReads
