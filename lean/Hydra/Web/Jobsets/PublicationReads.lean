module

public import Hydra.Web.Jobsets.Verdict
public import Hydra.Evaluator.Iets
public import Hydra.Denotation.JobPublication.Reads
public import Hydra.Store.PublicationRefinement.Joint
import all Hydra.Web.Jobsets.Verdict

/-! A separate evidence check for one job in a successful durable display.
Use the original registration, a single terminal Nix bundle, and a joint
receiving capture. A historical verdict alone checks none of the paths. -/

namespace Hydra.Web.Jobsets.PublicationReads

open Hydra.Jobset Hydra.Evaluator Hydra.Store
open PublicationEvidence PublicationRefinement

/-- Query the direct outputs of the cited job that the original trigger
requested. Output names are local to the full segmented job name. -/
public def request (run : DurableReceipt) (name : List String) (job : Iets.Job) :
    Capabilities.Request String String :=
  ⟨job.drvPath, [], ((run.binding.selections.toList.filter (·.name == name)).map
    Selection.output).toFinset⟩

/-- Check each displayed realization path for this job against the same
terminal bundle. A missing path or a reported path alone cannot pass. -/
public def matchesBundle (name : List String) (job : Iets.Job)
    (terminal : String → Option String) (builds : Array Build) : Bool :=
  (builds.toList.filter (·.selection.name == name)).all fun b =>
    b.derivationPath == job.drvPath &&
    b.outputPath == terminal b.selection.output &&
    match b.outputPath, (job.outputs.filter (·.1 == b.selection.output)).toList.map Prod.snd with
    | some path, [expected] => expected.all (· == path)
    | _, _ => false

/-- Each row uses the cited derivation and a single declaration of its
output. A known literal path must agree with the realized path. -/
public theorem matchesBundle_iff (name : List String) (job : Iets.Job)
    (terminal : String → Option String) (builds : Array Build) :
    matchesBundle name job terminal builds = true ↔
      ∀ b ∈ builds.toList.filter (·.selection.name == name),
        b.derivationPath = job.drvPath ∧ b.outputPath = terminal b.selection.output ∧
        ∃ path expected, b.outputPath = some path ∧
          (job.outputs.filter (·.1 == b.selection.output)).toList.map Prod.snd = [expected] ∧
          ∀ literal ∈ expected, literal = path := by
  rw [matchesBundle, List.all_eq_true]
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  generalize (job.outputs.filter (·.1 == b.selection.output)).toList.map Prod.snd = paths
  cases paths with
  | nil => cases b.outputPath <;> simp
  | cons expected rest =>
    cases rest <;> cases b.outputPath <;> cases expected <;> simp [and_assoc]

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
  constructor
  · rintro ⟨_, ⟨⟨b, member, rfl⟩, same⟩, out⟩
    exact ⟨b, ⟨member, same⟩, out⟩
  · rintro ⟨b, ⟨member, same⟩, out⟩
    exact ⟨_, ⟨⟨b, member, rfl⟩, same⟩, out⟩

local notation "Input" => Evaluation.InputObservation Nat String (Array String)
local notation "History" => Evaluation.MembershipHistory Journal.Attempt Nat String (Array String)
  (List String) Iets.Job Iets.Diagnostic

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
    constructor
    · intro occurs
      obtain ⟨b, _, same⟩ := List.mem_map.mp occurs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      rfl
    · rintro rfl
      obtain ⟨b, h, eq⟩ := (inventory _).mp n.property
      exact List.mem_map.mpr ⟨⟨b, h⟩, List.mem_attach ..,
        congrArg (fun i => (i, answer i)) (Subtype.ext eq : output ⟨b, h⟩ = n)⟩
  refine ⟨replies, ?_, ?_, covers, ?_⟩
  · unfold replies
    rw [List.map_map, ← List.attach_map_val (l := rows), List.map_eq_map_iff]
    intro b _
    have same := ((matchesBundle_iff ..).mp checked) b.val b.property
    have path := same.2.1.trans
      (query.selected.terminalOutputs (output b))
    exact Prod.ext rfl path.symm
  · apply (JobPublication.mem_reads_iff _ _ replies).mpr
    have ok := Protocol.JointObservation.delivered_iff.mp delivered
    unfold Joint.check at ok
    have cited := query.selected.cited_publication history member Iets.Job.drvPath rfl
      allowed facts admitted _ (fun _ _ h => h) ok coherent
    refine ⟨answer, ?_, ?_⟩
    · dsimp only [source]
      rw [shown.property.1, shown.property.2]
      exact cited
    · intro row occurs
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp occurs
      rfl
  · rw [Joint.roots_eq delivered]
    ext x
    change x ∈ replies.map Prod.snd ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨n, a⟩, valid, rfl⟩
      exact ⟨n, ((covers n a).mp valid).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, (covers n _).mpr rfl, rfl⟩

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
  have same : exactSelections #[out, dev] rows = true :=
    (exactSelections_iff ..).mpr (.refl _)
  refine ⟨?_, List.Perm.swap _ _ [], ?_⟩
  · simp [verdict, same, rows, build]
  · simp [matchesBundle, rows, build, out, dev, terminal, job]

end Hydra.Web.Jobsets.PublicationReads
