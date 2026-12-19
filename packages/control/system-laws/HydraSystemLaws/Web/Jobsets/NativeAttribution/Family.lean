module

public import HydraWeb.Jobsets.Remote
public import HydraWeb.Jobsets.NativeWorker
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Inventory
import HydraWebLocalLaws.Jobsets.Inventory
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Display
public import HydraSystemLaws.Delivery.NativePublication
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
public import HydraEvaluationLaws.Execution.JobPublication.Capabilities
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.NativeWorker
import all HydraWeb.Jobsets.NativeFamily
import all HydraCompletionApi.Completion
import all HydraSystemLaws.Store.PublicationTransfer
import HydraFoundationProof.WP


/-! Invert the native family check on historical reads. -/

namespace Hydra.Web.Jobsets.NativeFamily

open Hydra.Controller Hydra.Jobset NativePublication
open Hydra.Store Hydra.Store.PublicationEvidence
open Hydra.Store.PublicationRefinement Hydra.Store.PublicationRefinement.Joint
open Hydra.JobPublication Hydra.Availability
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Names" => Std.HashSet (List String)

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  exact ⟨_, _, by assumption, by assumption⟩

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_toBaseIO_eq {ε α : Type} {x : EIO ε α} {r : Except ε α} {s t : Token}
    (h : (liftM x.toBaseIO : IO (Except ε α)) s = .ok r t) :
    (match r with | .ok a => x s = .ok a t | .error e => x s = .error e t) := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  · subst_vars; assumption
  · subst_vars; assumption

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
  | nil => obtain ⟨rfl, rfl⟩ := eio_pure_ok h; exact ⟨shown, by simp⟩
  | cons pair tail ih =>
    rcases pair with ⟨name, chosen⟩
    rw [List.foldlM_cons] at h
    obtain ⟨next, _, step, rest⟩ := eio_bind_ok h
    obtain ⟨clear, later⟩ := ih rest
    dsimp only at step
    split at step
    · obtain ⟨rfl, rfl⟩ := eio_pure_ok step
      refine ⟨clear, ?_⟩
      intro mem
      rcases List.mem_cons.mp mem with eq | inTail
      · cases eq; omega
      · exact later inTail
    obtain ⟨answer, _, call, result⟩ := eio_bind_ok step
    cases answer
    · obtain ⟨rfl, rfl⟩ := eio_pure_ok result
      simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at clear
      refine ⟨clear.2, ?_⟩
      intro mem
      rcases List.mem_cons.mp mem with eq | inTail
      · cases eq; exact (clear.1 rfl).elim
      · exact later inTail
    · obtain ⟨rfl, rfl⟩ := eio_pure_ok result
      refine ⟨clear, ?_⟩
      intro mem
      rcases List.mem_cons.mp mem with eq | inTail
      · cases eq; exact ⟨_, _, call⟩
      · exact later inTail

variable {target : Destination} {s t : Token} {rows : Array Row} {requested : Array Selection}

/-- A retained path for a job with several requested outputs requires
one successful check of exactly that job's rows, in inventory order. -/
public theorem displayed {withheld : Names} {build : Build} {info : Jobset.Publication} {path : String}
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
public theorem observe_exact (h : observe target requested rows s = .ok true t) :
    (rows.toList.map (fun row => row.build.selection)).Perm requested.toList ∧
    (∀ row ∈ rows, ∃ member, row.member = some member ∧ row.key = member.result.handle.key ∧
      row.build.selection.output = member.result.receipt.result.outputName ∧
      row.build.outputPath = some member.result.receipt.result.path) ∧
    ∃ receipt, target.observeFamily (rows.filterMap (·.member)) s = .ok (some receipt) t := by
  unfold observe at h
  cases first : rows[0]?
  · rw [first] at h; exact (Bool.false_ne_true (eio_pure_ok h).1).elim
  rw [first] at h
  dsimp only at h
  split at h
  case isFalse => exact (Bool.false_ne_true (eio_pure_ok h).1).elim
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
      exact ⟨member, rfl, ok.1.1.1.1.1.1.2, ok.1.1.1.2, ok.1.2⟩
  · obtain ⟨answer, _, read, done⟩ := eio_bind_ok h
    have obs := eio_toBaseIO_eq read
    cases answer with
    | error => cases (eio_pure_ok done).1
    | ok receipt =>
      cases receipt with
      | none => cases (eio_pure_ok done).1
      | some result =>
        obtain ⟨_, rfl⟩ := eio_pure_ok done
        exact ⟨result, obs⟩

/-- If any selected sibling lacks a checked handle, even an individually
retained result loses its path. Its worker, outcome and selection survive. -/
public theorem missing_member {withheld : Names} {build : Build} {info : Jobset.Publication}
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


/-- Read back the actual member passed to the joint registry call. A
winner sharing the same path cannot replace this journal observation. -/
public theorem member_read {pool : NativeWorker.Pool} {observed : Option RunObservation}
    {registration : RealizationHandoff.SelectedIntent × Completion.Key}
    {row : Row} {member : NativePublication.Member}
    (call : Hydra.Web.Jobsets.readNative pool.observer observed registration s = .ok row t)
    (live : row.member = some member) :
    ∃ evidence store publication result u v current,
      WorkEvidence.decode registration.1 s = .ok evidence u ∧
      Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store ∧ Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some publication ∧
      Hydra.Web.Jobsets.NativeWorker.Pool.completed pool store registration.2
        ⟨evidence.derivationPath, evidence.outputs⟩ registration.1.origin.selection u =
          .ok (.terminal .succeeded, some result) v ∧
      NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal publication)
        (Hydra.Web.Jobsets.NativeWorker.Publication.destination publication) result v = .ok (some current) t ∧
      member = ⟨Hydra.Web.Jobsets.NativeWorker.Publication.destination publication, result, current⟩ := by
  unfold Hydra.Web.Jobsets.readNative at call
  obtain ⟨evidence, _, decoded, call⟩ := eio_bind_ok call
  obtain ⟨⟨⟨_, _, _⟩, kept⟩, _, checked, done⟩ := eio_bind_ok call
  obtain ⟨rfl, rfl⟩ := eio_pure_ok done
  change kept = some member at live
  subst kept
  obtain ⟨store, pub, result, v, current, installed, policy, completed, read, same, _⟩ :=
    NativeAttribution.inspected_member (pool := pool) checked (.inl rfl)
  exact ⟨evidence, store, pub, result, _, v, current, decoded, installed, policy,
    completed, read, Option.some.inj same⟩

/-- In one receiving view that faithfully interprets the final recursive
query and accepts the verified objects, the reachable union for every
paired output is usable. This grants no lifetime beyond that observation. -/
public theorem family_at_destination (positive : observe target requested rows s = .ok true t) :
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
