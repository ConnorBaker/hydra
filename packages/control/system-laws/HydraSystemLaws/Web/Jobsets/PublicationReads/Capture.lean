module

public import HydraSystemLaws.Web.Jobsets.PublicationReads
import all HydraStore.PublicationEvidence
import all HydraSystemLaws.Store.PublicationRefinement
public import HydraFoundationProof.WP

/-! Interpret the paths shown for one registered job at one receiving
observation. The origin capture here covers precisely the selected roots.
The caller still supplies report attribution and destination coherence. -/

namespace Hydra.Web.Jobsets.PublicationReads

open Hydra.Jobset Hydra.Evaluator Hydra.Store
open PublicationEvidence PublicationRefinement Hydra.WP

local notation "Input" => Evaluation.InputObservation Nat String (Array String)
local notation "History" => Evaluation.MembershipHistory Journal.Attempt Nat String (Array String)
  (List String) Iets.Job Iets.Diagnostic

private theorem resolves {receipt : Receipt}
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : Coherent receipt.table view.references view.resolve view.accepted)
    (a : Artifact) (member : a ∈ receipt.roots) : view.resolve a.path = some a := by
  have rows := receipt.checked
  simp only [checkClosure, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at rows
  have exactRoot : resolve receipt.table a.path = some a := of_decide_eq_true (rows.1.2 a member)
  unfold resolve at exactRoot
  obtain ⟨m, row, same⟩ := Option.map_eq_some_iff.mp exactRoot
  exact (coherent row).1.trans (congrArg some same)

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
  have present (row) (h : row ∈ replies) : view.resolve row.2.path = some row.2 := by
    apply resolves (receipt := receiving) coherent
    change row.2 ∈ {x | x ∈ receiving.roots}
    rw [← covered]
    exact List.mem_map_of_mem h
  have nonempty : replies ≠ [] := by
    intro empty
    have h := receiving.checked
    simp only [checkClosure, Bool.and_eq_true] at h
    have noRoots : receiving.roots = #[] := by
      apply Array.ext'
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      have hx : x ∈ {x | x ∈ receiving.roots} := by simpa using hx
      rw [← covered, empty] at hx
      simp at hx
    simp [noRoots] at h
  refine ⟨replies, nonempty, paths, graph, covered, ?_⟩
  intro allowed facts source
  have cite : history.lookup run.attempt name = some (original, job) := by
    dsimp only [original]
    rw [shown.property.1, shown.property.2]
    exact member
  have cover (n : req.names) : ∃ a, (n, a) ∈ replies := ⟨_, (graph n _).mpr rfl⟩
  have useRows := JobPublication.published_reads_iff cite [] allowed Iets.Job.drvPath
    (exactView transcript.observed origin.table).asDerivation [] view facts source replies cover
  simp only [List.foldl_nil, Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq,
    exists_eq_left'] at useRows
  refine useRows.trans ?_
  constructor
  · rintro ⟨sameSource, ⟨i, admitted, supplies⟩, _⟩
    refine ⟨sameSource, i, admitted, ?_⟩
    intro b hb
    have occurs := List.mem_map_of_mem (f := fun b : Build => (b.selection.output, b.outputPath)) hb
    rw [← paths] at occurs
    obtain ⟨r, hr, pair⟩ := List.mem_map.mp occurs
    rw [← (Prod.mk.inj pair).1, ← (Prod.mk.inj pair).2, Option.bind_some, present r hr]
    exact supplies _ hr
  · rintro ⟨sameSource, i, admitted, supplies⟩
    refine ⟨sameSource, ⟨i, admitted, ?_⟩, ?_⟩
    · intro r hr
      have occurs := List.mem_map_of_mem (f := fun r : req.names × Artifact => (r.1.val, some r.2.path)) hr
      rw [paths] at occurs
      obtain ⟨b, hb, pair⟩ := List.mem_map.mp occurs
      have answer := supplies b hb
      rw [(Prod.mk.inj pair).1, (Prod.mk.inj pair).2, Option.bind_some, present r hr] at answer
      exact answer
    · intro r hr
      exact ((JobPublication.published_reads_iff cite [] (fun _ _ _ =>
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
    intro address metadata row
    split_ifs at row <;> cases row <;> simp
  refine ⟨closed _, closed _, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro equal
  have row : (table "new")["/dep"]? = some ⟨"new", 1, #[]⟩ := by simp [table]
  have conflict := agreesOnRows_lookup equal row
  simp [table] at conflict

end Hydra.Web.Jobsets.PublicationReads
