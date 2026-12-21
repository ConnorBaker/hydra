module

public import HydraEvaluationNixCache.ManagedIets.JoinReceipt
public import HydraEvaluationNixCache.DerivationPublication.Repair
public import HydraEvaluationNixCache.IetsJournal
public import HydraEvaluationNixCache.IetsInventoryProfile.Manifest
public import HydraEvaluation.IetsJournal.Reader
public import HydraEvaluation.ManagedIets.Descriptor
public import HydraEvaluationApi.JournalAuthority
public import HydraFoundationProof.WP
import HydraEvaluation.IetsInventoryJournal.Reader
import all HydraEvaluationNixCache.ManagedIets.JoinReceipt
import all HydraEvaluationNixCache.DerivationPublication.Repair
import all HydraEvaluationNixCache.IetsJournal
import all HydraEvaluationNixCache.IetsInventoryProfile.Manifest

namespace Hydra.Evaluator.ManagedIets.JoinReceipt

open Lean (Json toJson)
open Hydra.WP

section
set_option experimental.vcgen true

/-- Every positive observation reads the canonical bytes from the address
validated for this claim. A missing file cannot justify confirmation. -/
public theorem Claim.confirmed_read {claim : Claim} {directory : System.FilePath}
    {s t : World}
    (accepted : claim.confirmed directory s = .ok true t) :
    ∃ file, claim.path directory = .ok file ∧ IO.FS.readFile file s = .ok claim.encode t := by
  apply Hydra.WP.Triple.of_ok accepted
  unfold confirmed read?
  vcgen <;> grind

end

end Hydra.Evaluator.ManagedIets.JoinReceipt

namespace Hydra.Evaluator.DerivationPublication.Repair

/-- The same decoded fields cannot supply evidence for distinct authorities.
Two independent journals may still contain identical report bytes. -/
public theorem Valid.authority_unique {left right : JournalAuthority.Id} {data : Fields}
    (first : Valid left data) (second : Valid right data) : left = right :=
  Subtype.ext (first.1.symm.trans second.1)

end Hydra.Evaluator.DerivationPublication.Repair

namespace Hydra.Evaluator.IetsJournal

/-- A process error supplies no terminal evidence about whether a launch took place. -/
public theorem observeTerminal_process_error (cause : IO.Error) :
    observeTerminal (.error (.processFailed cause)) = none := by
  simp [observeTerminal]

end Hydra.Evaluator.IetsJournal

namespace Hydra.Evaluator.IetsInventoryProfile.Manifest

open Lean IetsInventoryJournal

variable {geometry : ShardPlanner.Geometry}
variable {expected : Invocation geometry} {stock root : String} {pin wire : ByteArray}
  {sealed : Sealed geometry} {row : Row geometry}

private theorem checked (ok : check expected stock root pin wire sealed = some row) :
    wire = pin ∧ geometry.count = 1 ∧ ∃ rows p, entries pin = some rows ∧
      encode stock root expected rows = pin ∧
      sealed.requireClosure expected [root] (requirements rows) = some p ∧
      (∀ entry ∈ rows, agrees p entry = true) ∧ p.reportAt [root] = some row := by
  unfold check at ok; simp only [Option.bind_eq_some_iff, Bind.bind] at ok
  obtain ⟨_, guardOk, rows, parsed, _, bound, p, complete, _, matchAll, hit⟩ := ok
  simp [guard, List.all_eq_true] at guardOk bound matchAll
  exact ⟨guardOk.1, guardOk.2, rows, p, guardOk.1 ▸ parsed, bound, complete, matchAll, hit⟩

private theorem matched {p : Projection geometry} {entry : Declared}
    (projected : sealed.project = .ok p) (same : agrees p entry = true) :
    ∃ job r, p.reportAt [entry.name] = some r ∧ sealed.Cites r ∧
      r.event = .report ⟨[entry.name], .ok job⟩ ∧
      job.drvPath = entry.drv ∧ job.outputs = #[("out", some entry.output)] := by
  unfold agrees at same; split at same
  case h_2 => cases same
  rename_i job answer
  obtain ⟨r, found, event⟩ := Projection.answer_row answer
  exact ⟨job, r, found, Sealed.project_replay projected ▸ Projection.report_cited found, event, by simpa using same⟩

/-- The returned ordinal and bytes belong to the very journal checked
for the supplied invocation. A stock enumeration index is never substituted. -/
public theorem check_cited
    (ok : check expected stock root pin wire sealed = some row) :
    wire = pin ∧ geometry.count = 1 ∧ sealed.invocation.producer = expected.producer ∧
      sealed.invocation.chunk = expected.chunk ∧ sealed.Cites row ∧
      ∃ rows p, encode stock root expected rows = pin ∧
        sealed.requireClosure expected [root] (requirements rows) = some p ∧
        ∃ entry ∈ rows, entry.name = root ∧ ∃ job,
          row.event = .report ⟨[root], .ok job⟩ ∧
          job.drvPath = entry.drv ∧ job.outputs = #[("out", some entry.output)] := by
  obtain ⟨wireEq, count, rows, p, _, bound, complete, matchAll, hit⟩ := checked ok
  have closure := complete; simp only [Sealed.requireClosure] at closure
  split at closure
  case isFalse => cases closure
  rename_i h; obtain ⟨producer, chunk, _, member, _⟩ := h
  simp [requirements] at member; obtain ⟨entry, listed, name⟩ := member
  obtain ⟨projected, _⟩ := Sealed.requireJobs_cited closure
  obtain ⟨job, r, found, _, event, paths⟩ := matched projected (matchAll entry listed)
  rw [name, hit] at found; cases found
  exact ⟨wireEq, count, producer, chunk, Sealed.project_replay projected ▸ Projection.report_cited hit,
    rows, p, bound, complete, entry, listed, name, job, name ▸ event, paths⟩

/-- Every independently pinned declaration has its own positive report
in this completed projection. Reading the pin fixes the rows without
assuming injectivity of JSON serialization. -/
public theorem check_members {rows : List Declared}
    (ok : check expected stock root pin wire sealed = some row)
    (earlier : entries pin = some rows) :
    ∃ p, sealed.project = .ok p ∧ p.reportAt [root] = some row ∧
      sealed.requireClosure expected [root] (requirements rows) = some p ∧
      ∀ entry ∈ rows, ∃ r, p.reportAt [entry.name] = some r ∧ sealed.Cites r ∧
        r.event = .report ⟨[entry.name], .ok entry.job⟩ := by
  obtain ⟨_, _, parsed, p, source, _, complete, matchAll, hit⟩ := checked ok
  cases Option.some.inj (source.symm.trans earlier)
  have projected : sealed.project = .ok p := by
    simp only [Sealed.requireClosure] at complete
    split at complete
    · exact (Sealed.requireJobs_cited complete).1
    · cases complete
  refine ⟨p, projected, hit, complete, fun entry listed => ?_⟩
  obtain ⟨job, r, found, cited, event, drv, outputs⟩ := matched projected (matchAll entry listed)
  have eq : job = entry.job := congrArg₂ Iets.Job.mk drv outputs
  exact ⟨r, found, cited, eq ▸ event⟩

/-- A caller chooses the requested paths and actual dependency relation
independently of the replay. If stock declarations include every direct
edge and give the actual jobs at the requested names, discovery
agrees on the whole request, with physical witnesses for every job. -/
public theorem check_discovery {rows : List Declared}
    (ok : check expected stock root pin wire sealed = some row)
    (earlier : entries pin = some rows)
    (requested : List (List String)) (edge : List String → List String → Prop)
    (actual : List String → Option Iets.Job)
    (needed : ∀ path ∈ requested, Relation.ReflTransGen edge [root] path)
    (complete : ∀ entry ∈ rows, ∀ child, edge [entry.name] child → child ∈ entry.members.map ([·]))
    (stockJobs : ∀ entry ∈ rows, [entry.name] ∈ requested → actual [entry.name] = some entry.job) :
    ∃ p, sealed.project = .ok p ∧ p.reportAt [root] = some row ∧
      sealed.cover requested = some p ∧
      Set.EqOn p.discovery.lookup (fun path => (actual path).elim .absent .present)
        {path | path ∈ requested} ∧
      ∀ path ∈ requested, ∃ entry ∈ rows, path = [entry.name] ∧ actual path = some entry.job ∧
        ∃ r, p.reportAt path = some r ∧ sealed.Cites r ∧ r.event = .report ⟨path, .ok entry.job⟩ := by
  obtain ⟨p, projected, hit, closure, members⟩ := check_members ok earlier
  have covers : ∀ req ∈ requirements rows, ∀ child, edge req.target child → child ∈ req.members := by
    intro req listed; obtain ⟨entry, member, rfl⟩ := List.mem_map.mp listed; exact complete entry member
  have listed : ∀ path ∈ requested, ∃ entry ∈ rows, [entry.name] = path := fun path req => by
    simpa [requirements] using Sealed.requireClosure_listed closure edge covers path (needed path req)
  have agree : Set.EqOn p.discovery.lookup (fun path => (actual path).elim .absent .present)
      {path | path ∈ requested} := by
    intro path req; obtain ⟨entry, member, rfl⟩ := listed path req
    obtain ⟨r, found, _, event⟩ := members entry member
    dsimp only; rw [stockJobs entry member req]
    exact (Hydra.Evaluation.Discovery.lookup_present_iff _ _ _).mpr (by
      simp [Projection.discovery, Projection.answer, found, event])
  exact ⟨p, projected, hit, Sealed.cover_of_eqOn projected agree, agree, fun path req => by
    obtain ⟨entry, member, rfl⟩ := listed path req
    exact ⟨entry, member, rfl, stockJobs entry member req, members entry member⟩⟩

end Hydra.Evaluator.IetsInventoryProfile.Manifest
