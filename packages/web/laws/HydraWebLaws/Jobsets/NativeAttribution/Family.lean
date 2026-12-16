import Batteries.Tactic.OpenPrivate
import HydraWebLaws.Jobsets.NativeAttribution.Inventory
import HydraWebLaws.Jobsets.NativeAttribution.Display
import HydraDeliveryLaws.NativePublication
import HydraStoreLaws.PublicationRefinement.Joint.Retention
import HydraExecutionLaws.JobPublication.Capabilities

/-! Invert the native family check on historical reads. -/

namespace Hydra.Web.Jobsets.NativeFamily

open Hydra.Controller Hydra.Jobset NativePublication
open Hydra.Store Hydra.Store.PublicationEvidence
open Hydra.Store.PublicationRefinement Hydra.Store.PublicationRefinement.Joint
open private recorded_coherent from HydraStoreLaws.PublicationTransfer
open Hydra.JobPublication Hydra.Availability
open private groups in unavailable
open private aligned in observe

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Names" => Std.HashSet (List String)

private theorem grouped (name : α → List String) (xs : Array α) (job : List String) :
    (groups name xs).getD job #[] = xs.filter (fun x => name x == job) := by
  have inv : ∀ i m, m = groups name xs → i = xs.size →
      m.getD job #[] = (xs.extract 0 i).filter (fun x => name x == job) := by
    rintro _ _ rfl rfl
    unfold groups
    apply Array.foldl_induction (fun i (m : Std.HashMap (List String) (Array α)) =>
      m.getD job #[] = (xs.extract 0 i).filter (fun x => name x == job))
    · simp
    intro i m ih
    rw [Std.HashMap.getD_insert, Array.extract_succ_right (by omega) i.isLt, Array.filter_push]
    split
    · rename_i same
      erw [ite_eq_left same]
      rw [beq_iff_eq.mp same, ih]
      rfl
    · rename_i different
      erw [ite_eq_right different]
      exact ih
  simpa using inv _ _ rfl rfl

private theorem checked {target : Destination} {inventory : Std.HashMap (List String) (Array Row)}
    {job : List String} {selections : Array Selection} {s t : Token} {initial withheld : Names}
    {requests : List (List String × Array Selection)}
    (many : 1 < selections.size)
    (h : (requests.foldlM (fun blocked (name, chosen) => do
      if chosen.size ≤ 1 then return blocked
      if ← observe target chosen (inventory.getD name #[]) then return blocked
      return blocked.insert name) initial : IO Names) s = .ok withheld t)
    (shown : job ∉ withheld) :
    job ∉ initial ∧ ((job, selections) ∈ requests →
      ∃ a b, observe target selections (inventory.getD job #[]) a = .ok true b) := by
  induction requests generalizing initial s with
  | nil => cases h; exact ⟨shown, by simp⟩
  | cons pair tail ih =>
    rcases pair with ⟨name, chosen⟩
    rw [List.foldlM_cons] at h
    obtain ⟨next, _, step, rest⟩ := Hydra.EST.bind_ok.mp h
    obtain ⟨clear, later⟩ := ih rest
    dsimp only at step
    split at step
    · cases step
      refine ⟨clear, ?_⟩
      intro mem
      rcases List.mem_cons.mp mem with eq | inTail
      · cases eq; omega
      · exact later inTail
    obtain ⟨answer, _, call, result⟩ := Hydra.EST.bind_ok.mp step
    cases answer <;> cases result
    · simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at clear
      refine ⟨clear.2, ?_⟩
      intro mem
      rcases List.mem_cons.mp mem with eq | inTail
      · cases eq; exact (clear.1 rfl).elim
      · exact later inTail
    · refine ⟨clear, ?_⟩
      intro mem
      rcases List.mem_cons.mp mem with eq | inTail
      · cases eq; exact ⟨_, _, call⟩
      · exact later inTail

variable {target : Destination} {s t : Token} {rows : Array Row} {requested : Array Selection}

/-- A retained path for a job with several requested outputs requires
one successful check of exactly that job's rows, in inventory order. -/
theorem displayed {withheld : Names} {build : Build} {info : Jobset.Publication} {path : String}
    (h : unavailable (some target) requested rows s = .ok withheld t)
    (many : 1 < (requested.filter (·.name == build.selection.name)).size)
    (retained : (display withheld build).publication = some info) (live : info.retained = true)
    (shown : (display withheld build).outputPath = some path) :
    ∃ a b, observe target (requested.filter (·.name == build.selection.name))
      (rows.filter (·.build.selection.name == build.selection.name)) a = .ok true b := by
  have clear : build.selection.name ∉ withheld := by
    intro blocked
    unfold display at retained shown
    split at retained
    · rename_i prior was
      rw [was] at shown
      cases present : prior.retained <;> simp [present, blocked] at retained shown
      cases Option.some.inj (was.symm.trans retained)
      exact Bool.false_ne_true (present.symm.trans live)
    · rename_i was
      change build.publication = some info at retained
      rw [was] at retained
      cases retained
  unfold unavailable at h
  dsimp only at h
  rw [← grouped (·.name) requested] at many
  rw [← grouped (·.name) requested, ← grouped (·.build.selection.name) rows]
  apply (checked many h clear).2
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
  rw [Std.HashMap.getD_eq_getD_getElem?] at many ⊢
  cases eq : (groups Selection.name requested)[build.selection.name]? with
  | none => rw [eq] at many; cases many
  | some => rfl

/-- Each row keeps its original dispatch key, output name and path. The
selected family permits a permutation of the caller's output order. -/
theorem observe_exact (h : observe target requested rows s = .ok true t) :
    (rows.toList.map (fun row => row.build.selection)).Perm requested.toList ∧
    (∀ row ∈ rows, ∃ member, row.member = some member ∧ row.key = member.result.handle.key ∧
      row.build.selection.output = member.result.receipt.result.outputName ∧
      row.build.outputPath = some member.result.receipt.result.path) ∧
    ∃ receipt, target.observeFamily (rows.filterMap (·.member)) s = .ok (some receipt) t := by
  unfold observe at h
  cases first : rows[0]?
  · rw [first] at h; cases h
  rw [first] at h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i valid
  simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at valid
  refine ⟨?_, ?_, ?_⟩
  · simpa [Function.comp_def] using (exactSelections_iff ..).mp valid.1.1.1
  · intro row mem
    have ok := valid.2 row mem
    unfold aligned at ok
    cases eq : row.member with
    | none => simp [eq] at ok
    | some member =>
      simp [eq] at ok
      have key : ∀ x y : Completion.Key, (x == y) = true → x = y := by
        intro x y
        change (x.request == y.request && x.generation == y.generation) = true → _
        cases x; cases y; simp
      exact ⟨member, rfl, key _ _ ok.1.1.1.1.1.1.2, ok.1.1.1.2, ok.1.2⟩
  · obtain ⟨answer, _, read, done⟩ := Hydra.EST.bind_ok.mp h
    change EST.Out.ok ((target.observeFamily (rows.filterMap (·.member))).toBaseIO s).val
      ((target.observeFamily (rows.filterMap (·.member))).toBaseIO s).state = _ at read
    unfold EIO.toBaseIO at read
    cases call : target.observeFamily (rows.filterMap (·.member)) s with
    | error => rw [call] at read; cases read; cases done
    | ok receipt =>
      rw [call] at read
      cases read
      cases receipt with
      | none => cases done
      | some result => cases done; exact ⟨result, rfl⟩

/-- If any selected sibling lacks a checked handle, even an individually
retained result loses its path. Its worker, outcome and selection survive. -/
theorem missing_member {withheld : Names} {build : Build} {info : Jobset.Publication}
    {path : String} {sibling : Row}
    (h : unavailable (some target) requested rows s = .ok withheld t)
    (many : 1 < (requested.filter (·.name == build.selection.name)).size)
    (retained : build.publication = some info) (live : info.retained = true)
    (single : build.outputPath = some path)
    (present : sibling ∈ rows) (same : sibling.build.selection.name = build.selection.name)
    (missing : sibling.member = none) :
    let result := display withheld build
    result.outputPath = none ∧ result.status = build.status ∧ result.worker = build.worker ∧
      result.selection = build.selection ∧ result.publication.any (·.retained) = false := by
  have blocked : build.selection.name ∈ withheld := by
    by_contra clear
    have unchanged : display withheld build = build := by simp [display, retained, clear]
    obtain ⟨_, _, call⟩ := displayed h many (info := info) (by rw [unchanged, retained])
      live (by rw [unchanged, single])
    obtain ⟨_, found, _⟩ := observe_exact call
    obtain ⟨_, checked, _⟩ := found sibling (Array.mem_filter.mpr ⟨present, by simp [same]⟩)
    rw [missing] at checked
    cases checked
  simp [display, retained, live, blocked]

open private RemoteService.readRun in Hydra.Web.Jobsets.openScheduledService
open private readNative RunObservation in RemoteService.readRun
open private NativeWorker.Pool.store NativeWorker.Pool.publication NativeWorker.Pool.completed
  NativeWorker.Publication.destination NativeWorker.Publication.journal in NativeWorker.Pool.inspect

/-- Read back the actual member passed to the joint registry call. A
winner sharing the same path cannot replace this journal observation. -/
theorem member_read {pool : NativeWorker.Pool} {observed : Option RunObservation}
    {registration : RealizationHandoff.SelectedIntent × Completion.Key}
    {row : Row} {member : NativePublication.Member}
    (call : readNative pool.observer observed registration s = .ok row t)
    (live : row.member = some member) :
    ∃ evidence store publication result u v current,
      WorkEvidence.decode registration.1 s = .ok evidence u ∧
      NativeWorker.Pool.store pool = .inr store ∧ NativeWorker.Pool.publication pool = some publication ∧
      NativeWorker.Pool.completed pool store registration.2
        ⟨evidence.derivationPath, evidence.outputs⟩ registration.1.origin.selection u =
          .ok (.terminal .succeeded, some result) v ∧
      NativePublication.observe (NativeWorker.Publication.journal publication)
        (NativeWorker.Publication.destination publication) result v = .ok (some current) t ∧
      member = ⟨NativeWorker.Publication.destination publication, result, current⟩ := by
  unfold readNative at call
  obtain ⟨evidence, _, decoded, call⟩ := Hydra.EST.bind_ok.mp call
  obtain ⟨⟨⟨_, _, _⟩, kept⟩, _, checked, done⟩ := Hydra.EST.bind_ok.mp call
  cases done
  change kept = some member at live
  subst kept
  obtain ⟨store, pub, result, v, current, installed, policy, completed, read, same, _⟩ :=
    NativeAttribution.inspected_member (pool := pool) checked (.inl rfl)
  exact ⟨evidence, store, pub, result, _, v, current, decoded, installed, policy,
    completed, read, Option.some.inj same⟩

/-- In one receiving view that faithfully interprets the final recursive
query and accepts the verified objects, the reachable union for every
paired output is usable. This grants no lifetime beyond that observation. -/
theorem family_at_destination (positive : observe target requested rows s = .ok true t) :
    let members := rows.filterMap (·.member)
    let artifact := fun i : Fin members.size => members[i].result.receipt.result.artifact
    ∃ registry tag attachments a c d e stdout live receipt,
      (∀ m ∈ members, target.targets m.result registry m.current.retained.handle.key) ∧
      registry.observeSelectedWithAttachments (members.map (·.current.retained.handle)) tag a =
        .ok (some (receipt, attachments)) t ∧
      receipt.roots = members.map (·.result.receipt.result.artifact) ∧
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout c d ∧
      PublicationEvidence.Query registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ receipt.roots live d e ∧
      (∀ view : DestinationObservation Artifact String,
        let recorded := recordedView receipt.table
        (∀ x ∈ referenceClosure recorded.resolved.refersTo (Set.range artifact),
          recorded.references x = view.references x ∧
          ∀ p ∈ recorded.references x, recorded.resolve p = view.resolve p) →
        (AddressedClosure.usable view.references view.resolve view.accepted (Set.range artifact) ↔
          (⋃ i, referenceClosure recorded.resolved.refersTo {artifact i}) ⊆ view.accepted)) ∧
      ∀ view : DestinationObservation Artifact String,
        (∀ path row, live[path]? = some row →
          view.resolve path = some (row.artifact path) ∧
          view.references (row.artifact path) = {x | x ∈ row.references}) →
        (∀ path ∈ receipt.table.toList.map Prod.fst, ∀ value,
          view.resolve path = some value → value ∈ view.accepted) →
        AddressedClosure.usable view.references view.resolve view.accepted (Set.range artifact) ∧
        (⋃ i, referenceClosure view.resolved.refersTo {artifact i}) ⊆ view.accepted := by
  intro members artifact
  obtain ⟨_, _, receipt, call⟩ := observe_exact positive
  obtain ⟨roots, registry, tag, attachments, a, configured, read⟩ := Destination.family_read call
  obtain ⟨_, expected, _, e, captured⟩ := selected_capture read
  obtain ⟨_, _, _, _, c, d, stdout, _, live, _, _, verify, last, same⟩ := capture_calls captured
  have range : {x | x ∈ receipt.roots} = Set.range artifact := by
    rw [roots]
    ext x
    change x ∈ members.map (·.result.receipt.result.artifact) ↔ _
    simp only [Array.mem_iff_getElem, Array.size_map, Array.getElem_map, Set.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨_, i.isLt, h⟩⟩
  refine ⟨registry, tag, attachments, a, c, d, e, stdout, live, receipt, configured, read,
    roots, verify, last, ?_, ?_⟩
  · intro view recorded agree
    have usable := receipt.usable (recorded_coherent _)
    rw [range] at usable
    rw [← family_closure]
    exact usable_at_cut_iff (recorded := recorded) (receiver := view) usable agree
  intro view registered accepted
  have usable := receipt.usable (verified_rows (receiver := view) same registered accepted)
  rw [range] at usable
  refine ⟨usable, ?_⟩
  rw [← family_closure]
  exact (usable_iff ..).mp ((AddressedClosure.usable_iff_resolved_usable_and_total
    _ _ _ _ view.resolved.refersTo (fun _ _ => Iff.rfl)).mp usable).1

end Hydra.Web.Jobsets.NativeFamily
