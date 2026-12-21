module

import HydraWorkerSession.Protocol.WorkerControl.Joint
public import HydraSessions.JointObservation
public import HydraStoreNixLaws.PublicationEvidence.Capture
public import HydraSystemLaws.Store.PublicationRefinement
public import HydraFoundationProof.WP
public import HydraStore.Retention
public import HydraStoreNixLaws.Retention
public import HydraStoreLaws.Execution.PublicationRetention
import HydraEvaluationLaws.Execution.JobPublication.Reads
import HydraStoreLaws.Execution.PublicationCompletion
import all HydraSystemLaws.Store.PublicationRefinement
import all HydraSystemLaws.Store.NamedReceipt.Guard
import all HydraStore.Retention
import all HydraStore.PublicationEvidence
import all HydraStoreLaws.Execution.StoreObservation
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Checking the destination for one complete selection

The caller retains one selected answer, including its assignment of names
to exact artifacts. The receiving check concerns the set of those artifacts.
The deployment binds the selector to the intended destination and supplies
one coherent interpretation of each table. Tags alone cannot do this.
-/

namespace Hydra.Store.PublicationRefinement.Joint

open PublicationEvidence JobPublication
open Hydra.Protocol JointObservation
open Hydra.WP Std.WP

/-- A request to observe all the roots selected from one terminal bundle.
The transcript and origin index the caller's evidence for the selection. -/
public structure Query (request : Capabilities.Request String String)
    (transcript : Realization.ChainObservation) (origin : Receipt) where
  /-- Exact artifact for each requested name. -/
  selected : Selected request transcript origin
  /-- Intended receiving destination, observation label and path namespace. -/
  scope : Scope
  /-- Store selector expected for the receiving capture. -/
  selector : String

variable {request : Capabilities.Request String String}
  {transcript : Realization.ChainObservation} {origin : Receipt}
  {q : Query request transcript origin} {receiving : Receipt}

/-- A single receiving capture must answer the entire query. -/
@[expose] public def check (query : Query request transcript origin) (receipt : Receipt) : Bool :=
  checkDestination query.selected query.scope query.selector receipt

/-- For a successful Nix capture, delivery checks the actual scope, selector
and root arguments. All receiving rows, including dependencies, must agree
with the caller's original table. -/
public theorem capture_iff
    {nix : System.FilePath} {client : Nix.Client} {scope : Scope} {roots : Array Artifact}
    {expected : Option Table} {s t : Hydra.WP.World}
    (ok : capture nix client scope roots expected s = .ok receiving t) :
    Delivered check q receiving ↔
      scope.destination = q.scope.destination ∧ scope.observation = q.scope.observation ∧
      scope.storeDir = q.scope.storeDir ∧ scope.storeDir = origin.scope.storeDir ∧
      client.store = q.selector ∧ roots.toList.toFinset = q.selected.result.roots ∧
      agreesOnRows origin.table receiving.table = true := by
  obtain ⟨address, selector, captured⟩ := capture_result ok; rw [delivered_iff]
  simp only [check, checkDestination, address, selector, captured, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, and_assoc]

/-- The roots are exactly the range of the caller's named selection. Two
names may denote one artifact, and order in the receipt is irrelevant. -/
public theorem roots_eq (delivery : Delivered check q receiving) :
    {x | x ∈ receiving.roots} = Set.range q.selected.result.output := by
  have roots := covered delivery (required := fun q => q.selected.result.roots)
    (present := fun r => r.roots.toList.toFinset) fun _ _ acc => by
      simp only [check, checkDestination, Bool.and_eq_true, decide_eq_true_eq] at acc; exact acc.1.2
  rw [← q.selected.result.coe_roots, ← roots]; ext x; simp

/-- A receipt missing any selected artifact cannot finish this session,
even if another successful call supplied it at the same advertised tag. -/
public theorem missing (i : request.names) (absent : q.selected.result.output i ∉ receiving.roots) :
    ¬ Delivered check q receiving := by
  intro delivery; apply absent; change q.selected.result.output i ∈ {x | x ∈ receiving.roots}
  rw [roots_eq delivery]; exact Set.mem_range_self i

/-- A delivered receipt interpreted at one receiving observation transfers
the entire named selection, with exact resolution of its dependencies. -/
public theorem transfer {worker receiver : DestinationObservation Artifact String}
    (delivery : Delivered check q receiving)
    (source : Coherent origin.table worker.references worker.resolve worker.accepted)
    (target : Coherent receiving.table receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver (Set.range q.selected.result.output) := by
  have d : checkDestination q.selected q.scope q.selector receiving = true := by
    simpa [check] using delivered_iff.mp delivery
  have rows := (checkDestination_scope q.selected d).2.2.2.2
  rw [← roots_eq delivery]; exact transfer_of_receipt receiving rows source target

/-! ## Projections of a joint receiving capture -/

/-- Two bindings that disagree even on a dependency cannot both be included
in a single expected table. -/
public theorem conflicting_rows {left right : Table} {path : String} {a b : Metadata}
    (first : left[path]? = some a) (second : right[path]? = some b) (different : a ≠ b) :
    ¬ ∃ merged, agreesOnRows merged left = true ∧ agreesOnRows merged right = true := by
  rintro ⟨_, l, r⟩
  exact different (Option.some.inj ((agreesOnRows_lookup l first).symm.trans (agreesOnRows_lookup r second)))

private theorem closed_union {Name : Type} [Nonempty Name] {selected : Name → Artifact}
    {binding : Name → Table} {table : Table} {roots : Array Artifact}
    (closed : ∀ k, checkClosure (binding k) #[selected k] = true)
    (rows : ∀ (path : String) (m : Metadata), table[path]? = some m ↔ ∃ k, (binding k)[path]? = some m)
    (covered : ∀ a, a ∈ roots ↔ a ∈ Set.range selected) :
    checkClosure table roots = true := by
  simp only [checkClosure, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    List.all_eq_true, Bool.not_eq_true', Array.isEmpty_eq_false_iff] at closed ⊢
  refine ⟨⟨fun h => by obtain ⟨k⟩ := ‹Nonempty Name›; have := (covered _).mpr (Set.mem_range_self k); simp [h] at this,
    fun a ha => ?_⟩, fun ⟨path, m⟩ found address ref => ?_⟩
  · obtain ⟨k, rfl⟩ := (covered a).mp ha
    obtain ⟨m, found, same⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true ((closed k).1.2 (selected k) (by simp)))
    exact decide_eq_true (Option.map_eq_some_iff.mpr ⟨m, (rows _ _).mpr ⟨k, found⟩, same⟩)
  · obtain ⟨k, row⟩ := (rows _ _).mp (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found)
    obtain ⟨a, resolved⟩ := Option.isSome_iff_exists.mp
      ((closed k).2 (path, m) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row) address ref)
    obtain ⟨metadata, lookup, same⟩ := Option.map_eq_some_iff.mp resolved
    exact Option.isSome_iff_exists.mpr ⟨a, Option.map_eq_some_iff.mpr ⟨metadata, (rows _ _).mpr ⟨k, lookup⟩, same⟩⟩

/-- One capture against a merged table supplies all the receiving premises
for a run. Each selected name contributes a closed binding whose rows
occur both in the merge and at its job's origin. Other jobs need not share
that origin. The caller identifies the bindings, scopes and selectors and
supplies one live interpretation of the captured table. -/
public theorem capture_projections {Job : Type*}
    {request : Job → Capabilities.Request String String}
    {transcript : Job → Realization.ChainObservation} {origin : Job → Receipt}
    (query : ∀ n, Query (request n) (transcript n) (origin n))
    {nix : System.FilePath} {client : Nix.Client} {scope : Scope} {roots : Array Artifact}
    {expected : Table} {s t : Hydra.WP.World} {whole : Receipt}
    (captured : capture nix client scope roots (some expected) s = .ok whole t)
    (target : ∀ n, (query n).scope = scope ∧ (query n).selector = client.store ∧
      (origin n).scope.storeDir = scope.storeDir)
    (nonempty : ∀ n, (request n).names.Nonempty)
    (coverage : {a | a ∈ roots} = ⋃ n, Set.range (query n).selected.result.output)
    (binding : ∀ n, (request n).names → Table)
    (closed : ∀ n k, checkClosure (binding n k) #[(query n).selected.result.output k] = true)
    (merged : ∀ n k, agreesOnRows expected (binding n k) = true)
    (original : ∀ n k, agreesOnRows (origin n).table (binding n k) = true)
    {view : DestinationObservation Artifact String}
    (coherent : Coherent whole.table view.references view.resolve view.accepted) :
    ∃ receiving : Job → Receipt,
      (∀ n, Delivered check (query n) (receiving n)) ∧
      (∀ n, Coherent (receiving n).table view.references view.resolve view.accepted) ∧
      (∀ n, (receiving n).roots = whole.roots.filter
        (fun a => decide (a ∈ (query n).selected.result.roots))) ∧
      (∀ n, agreesOnRows whole.table (receiving n).table = true) ∧
      ∀ n (path : String) (m : Metadata), (receiving n).table[path]? = some m ↔
        ∃ k, (binding n k)[path]? = some m := by
  classical
  obtain ⟨address, selector, asked, equal, _⟩ := capture_calls captured
  have same : sameMetadata whole.table expected = true := decide_eq_true (equal expected (by simp))
  let part (n : Job) := whole.table.filter fun path m => decide (∃ k, (binding n k)[path]? = some m)
  have rows (n : Job) (path : String) (m : Metadata) : (part n)[path]? = some m ↔ ∃ k, (binding n k)[path]? = some m := by
    simp only [part, Std.TreeMap.getElem?_filter', Option.filter_eq_some_iff, decide_eq_true_eq]
    exact and_iff_right_of_imp fun ⟨k, found⟩ => (sameMetadata_lookup same).trans (agreesOnRows_lookup (merged n k) found)
  let selected (n : Job) := whole.roots.filter (fun a => decide (a ∈ (query n).selected.result.roots))
  have covered (n : Job) (a : Artifact) : a ∈ selected n ↔ a ∈ Set.range (query n).selected.result.output := by
    simp only [selected, Array.mem_filter, decide_eq_true_eq, asked, ← Finset.mem_coe, (query n).selected.result.coe_roots]
    exact and_iff_right_of_imp fun member => by
      change a ∈ {x | x ∈ roots}; rw [coverage]; exact Set.mem_iUnion_of_mem n member
  have valid (n : Job) : checkClosure (part n) (selected n) = true := by
    obtain ⟨k, hk⟩ := nonempty n; let : Nonempty (request n).names := ⟨⟨k, hk⟩⟩
    exact closed_union (closed n) (rows n) (covered n)
  let receiving (n : Job) : Receipt := ⟨whole.scope, whole.selector, part n, selected n, valid n⟩
  have included (n : Job) : agreesOnRows whole.table (part n) = true := List.all_eq_true.mpr fun ⟨path, m⟩ found => by
    have row := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found
    simp only [part, Std.TreeMap.getElem?_filter', Option.filter_eq_some_iff] at row; exact decide_eq_true row.1
  refine ⟨receiving, fun n => ?_, fun n path m found => coherent (agreesOnRows_lookup (included n) found),
    fun _ => rfl, included, rows⟩
  have exactRoots : (selected n).toList.toFinset = (query n).selected.result.roots := by
    ext a; rw [List.mem_toFinset, Array.mem_toList_iff, covered, ← (query n).selected.result.coe_roots]; rfl
  have agree : agreesOnRows (origin n).table (part n) = true := List.all_eq_true.mpr fun ⟨path, m⟩ found =>
    let ⟨k, row⟩ := (rows n path m).mp (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found)
    decide_eq_true (agreesOnRows_lookup (original n k) row)
  obtain ⟨label, store, directory⟩ := target n
  rw [delivered_iff]; simp [check, checkDestination, receiving, address, selector, label, store, directory, exactRoots, agree]

/-! ## Reading retained outputs at a receiving store -/

variable {registry : Retention.Registry} {handles : Array Retention.Handle}
  {tag : String} {s t : World} {attachments : Array (Option String)}

/-- The ordered handles supplied the roots, attachments and merged metadata
checked by the registry. -/
public def SelectedBindings (registry : Retention.Registry) (handles : Array Retention.Handle)
    (roots : Array Artifact) (attachments : Array (Option String)) (table : Table) (s t : World) : Prop :=
  Retention.selectedBindings (handles.map fun handle => (registry, handle)) s =
    .ok (some (roots, attachments, table)) t

/-- The same registry lock encloses the capture and synchronous consumer. -/
public theorem selected_observation {act : Receipt → Array (Option String) → IO α} {answer : α}
    (observed : registry.withSelectedObservation handles tag act s = .ok (some answer) t) :
    handles.isEmpty = false ∧
      ∃ lock opened held before received used expected receipt attachments,
        IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock opened ∧
        lock.lock true opened = .ok () held ∧
        SelectedBindings registry handles receipt.roots attachments expected held before ∧
        capture registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
          receipt.roots (some expected) before = .ok receipt received ∧
        act receipt attachments received = .ok answer used ∧
        lock.unlock used = .ok () t := by
  apply Triple.of_ok observed; unfold Retention.Registry.withSelectedObservation
  set_option experimental.vcgen true in vcgen <;> simp_all
  cases ‹PUnit›; obtain ⟨_, _, same⟩ := capture_result ‹capture _ _ _ _ _ _ = _›
  unfold SelectedBindings
  have hsb := ‹Retention.selectedBindings _ _ = _›; have hcap := ‹capture _ _ _ _ _ _ = _›
  rw [← same] at hsb hcap
  exact ⟨_, _, _, _, _, _, hsb, hcap, ‹act _ _ _ = _›, ‹IO.FS.Handle.unlock _ _ = _›⟩

/-- Recover the one receiving capture used by the registry, including the
actual scope and the expected merged metadata. -/
public theorem selected_capture
    (observed : registry.observeSelectedWithAttachments handles tag s =
      .ok (some (receiving, attachments)) t) :
    handles.isEmpty = false ∧
      ∃ expected a b, capture registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ receiving.roots (some expected) a =
          .ok receiving b := by
  unfold Retention.Registry.observeSelectedWithAttachments at observed
  obtain ⟨nonempty, _, _, _, _, _, _, expected, receipt, extra, _, _, _, captured, acted, _⟩ :=
    selected_observation observed
  exact ⟨nonempty, expected, _, _, (Prod.mk.inj (EIO.pure_ok acted).1).1 ▸ captured⟩

/-- A row of the retained table has a live counterpart with the same exact
artifact and reference set. Order and repeated references may differ. -/
public theorem live_row {table live : Table} (same : sameObservation table live = true)
    {path : String} {row : Metadata} (found : table[path]? = some row) :
    ∃ current, live[path]? = some current ∧ current.artifact path = row.artifact path ∧
      ∀ address, address ∈ current.references ↔ address ∈ row.references := by
  have matched := (sameObservation_iff ..).mp same path; rw [found, Option.map_some] at matched
  obtain ⟨current, present, equal⟩ := Option.map_eq_some_iff.mp matched.symm
  obtain ⟨hash, size, refs⟩ := (Metadata.normalized_eq_iff ..).mp equal
  exact ⟨current, present, by simp [Metadata.artifact, hash, size], refs⟩

/-- If the first recursive read differs from the retained binding on even
one edge, this capture cannot succeed. The changed row need not be a root. -/
public theorem changed_reference {nix : System.FilePath} {client : Nix.Client}
    {scope : Scope} {roots : Array Artifact} {expected before : Table}
    {path address : String} {old current : Metadata}
    (read : PublicationEvidence.Query nix client scope roots before s t)
    (saved : expected[path]? = some old) (now : before[path]? = some current)
    (changed : ¬ (address ∈ current.references ↔ address ∈ old.references)) :
    ¬ ∃ receipt finish, capture nix client scope roots (some expected) s = .ok receipt finish := by
  rintro ⟨receipt, finish, ok⟩
  obtain ⟨_, _, _, expectedEq, _, _, _, _, _, first, left, _, _, _⟩ := capture_calls ok
  obtain ⟨_, ⟨_, process, _, rfl⟩, parsed⟩ := read; obtain ⟨_, ⟨_, actual, _, rfl⟩, decoded⟩ := first
  rw [process] at actual; cases actual; rw [parsed] at decoded; cases decoded
  obtain ⟨row, found, _, refs⟩ := live_row left now
  have equal := Option.some.inj (found.symm.trans ((sameMetadata_lookup (decide_eq_true (expectedEq _ (by simp)))).trans saved))
  exact changed (equal ▸ (refs address).symm)

/-- Interpret the final live query and the paths sent to verification in
the same view. The first assumption supplies complete address resolution
and direct references. The second supplies acceptance of the resolved
objects under the caller's content and trust policy at that observation. -/
public theorem verified_rows {table live : Table} {receiver : DestinationObservation Artifact String}
    (same : sameObservation table live = true)
    (registration : ∀ path row, live[path]? = some row →
      receiver.resolve path = some (row.artifact path) ∧
        receiver.references (row.artifact path) = {a | a ∈ row.references})
    (trusted : ∀ path ∈ table.toList.map Prod.fst, ∀ artifact,
      receiver.resolve path = some artifact → artifact ∈ receiver.accepted) :
    Coherent table receiver.references receiver.resolve receiver.accepted := by
  intro path row found
  obtain ⟨current, present, identity, refs⟩ := live_row same found
  obtain ⟨resolved, direct⟩ := registration path current present; rw [identity] at resolved direct
  exact ⟨resolved, trusted path (List.mem_map.mpr ⟨(path, row),
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩) _ resolved, direct.trans (Set.ext refs)⟩

/-- The registry's positive joint read followed by a checked selection
identifies the receiver, the exact verification input and both recursive
queries. A coherent origin, faithful final registrations and acceptance
of those verified paths in one view suffice for the whole transfer. -/
public theorem selected_transfer {request : Capabilities.Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt} {q : Query request transcript origin}
    (observed : registry.observeSelectedWithAttachments handles tag s = .ok (some (receiving, attachments)) t)
    (delivery : Delivered check q receiving) :
    registry.destination = q.scope.destination ∧ tag = q.scope.observation ∧
    registry.storeDir = q.scope.storeDir ∧ registry.client.store = q.selector ∧
    {a | a ∈ receiving.roots} = Set.range q.selected.result.output ∧
    ∃ a u v b stdout before after,
      PublicationEvidence.Query registry.nix registry.client q.scope receiving.roots before a u ∧
      sameObservation before receiving.table = true ∧
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receiving.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      PublicationEvidence.Query registry.nix registry.client q.scope receiving.roots after v b ∧
      sameObservation receiving.table after = true ∧
      ∀ worker receiver : DestinationObservation Artifact String,
        Coherent origin.table worker.references worker.resolve worker.accepted →
        (∀ path row, after[path]? = some row →
          receiver.resolve path = some (row.artifact path) ∧
            receiver.references (row.artifact path) = {p | p ∈ row.references}) →
        (∀ path ∈ receiving.table.toList.map Prod.fst, ∀ artifact,
          receiver.resolve path = some artifact → artifact ∈ receiver.accepted) →
        Transfer worker receiver (Set.range q.selected.result.output) := by
  obtain ⟨_, _, _, _, ok⟩ := selected_capture observed
  obtain ⟨dest, label, dir, _, selector, _⟩ := (capture_iff ok).mp delivery
  have scope : (⟨registry.destination, tag, registry.storeDir⟩ : Scope) = q.scope := by
    dsimp only at dest label dir; rw [dest, label, dir]
  rw [scope] at ok
  obtain ⟨_, _, _, _, u, v, stdout, before, after, first, left, verify, last, right⟩ := capture_calls ok
  exact ⟨dest, label, dir, selector, roots_eq delivery, _, u, v, _, stdout, before, after,
    first, left, verify, last, right, fun _ _ s r t => transfer delivery s (verified_rows right r t)⟩

/-- Fresh reference order and duplicate edges are invisible in the
recorded view. Every resolved identity and direct edge remains visible. -/
public theorem recordedView_eq {table live : Table} (same : sameObservation table live = true) :
    recordedView table = recordedView live := by
  have res : resolve table = resolve live := funext fun p => by
    have rows := (sameObservation_iff ..).mp same p
    cases h : table[p]? <;> cases k : live[p]? <;> simp [h, k, Metadata.normalized_eq_iff] at rows
    · simp [resolve, h, k]
    · simp [resolve, h, k, Metadata.artifact, rows.1, rows.2.1]
  unfold recordedView; rw [res]; congr 1; funext x; ext address
  have rows := (sameObservation_iff ..).mp same x.path
  cases h : table[x.path]? <;> cases k : live[x.path]? <;> simp [h, k, Metadata.normalized_eq_iff] at rows
  · simp
  · simp [Metadata.artifact, rows.1, rows.2.1, rows.2.2 address]

open Availability

/-- The final recursive query of the retained capture determines the exact
reachable set. Its accepted identities require a faithful interpretation
of the query and verification together at that receiving observation. -/
@[expose] public def VerifiedRead (registry : Retention.Registry) (tag : String)
    (pin : Retention.Retained) (t : World) : Prop :=
    ∃ u v stdout live,
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (pin.observation.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      PublicationEvidence.Query registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ pin.observation.roots live v t ∧
      recordedView pin.original = recordedView live ∧
      ∀ receiver : DestinationObservation Artifact String,
        (∀ path row, live[path]? = some row → receiver.resolve path = some (row.artifact path) ∧
          receiver.references (row.artifact path) = {a | a ∈ row.references}) →
        (∀ path ∈ pin.observation.table.toList.map Prod.fst, ∀ artifact,
          receiver.resolve path = some artifact → artifact ∈ receiver.accepted) →
        let roots := {a | a ∈ pin.observation.roots}
        referenceClosure receiver.resolved.refersTo roots =
          referenceClosure (recordedView live).resolved.refersTo roots ∧
        referenceClosure (recordedView live).resolved.refersTo roots ⊆ receiver.accepted

/-- A successful capture for the retained binding supplies this verification
trace and closure at the end of the final query. -/
public theorem retained_read {pin : Retention.Retained}
    (captured : capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ pin.observation.roots
      (some pin.original) s = .ok pin.observation t) :
    VerifiedRead registry tag pin t := by
  obtain ⟨_, _, _, _, _, _, _, _, after, _, _, verify, last, right⟩ := capture_calls captured
  have views : recordedView pin.original = recordedView after := recordedView_eq
    ((sameObservation_iff ..).mpr fun p => by rw [sameMetadata_lookup pin.exactMetadata]; exact (sameObservation_iff ..).mp right p)
  exact ⟨_, _, _, _, verify, last, views, fun r reg tr => views ▸ retained_closure pin (verified_rows right reg tr)⟩

/-- The two external promises about one particular verification and final
recursive read. The daemon reports each row's complete reference set and
the verified paths remain acceptable at that final observation. -/
public def Interprets (registry : Retention.Registry) (tag : String) (pin : Retention.Retained)
    (t : World) (view : DestinationObservation Artifact String) : Prop :=
  ∀ u v stdout live,
    Command registry.nix registry.client #["store", "verify", "--stdin"]
      (some (String.intercalate "\n" (pin.observation.table.toList.map Prod.fst) ++ "\n")) stdout u v →
    PublicationEvidence.Query registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ pin.observation.roots live v t →
    (∀ path row, live[path]? = some row → view.resolve path = some (row.artifact path) ∧
      view.references (row.artifact path) = {a | a ∈ row.references}) ∧
    (∀ path ∈ pin.observation.table.toList.map Prod.fst, ∀ artifact,
      view.resolve path = some artifact → artifact ∈ view.accepted)

variable {pin : Retention.Retained} {view : DestinationObservation Artifact String}

/-- Interpret the verification and final query of the retained read at
one view. The original and observed tables agree at every address. -/
public theorem VerifiedRead.coherent
    (read : VerifiedRead registry tag pin t)
    (meaning : Interprets registry tag pin t view) :
    Coherent pin.observation.table view.references view.resolve view.accepted := by
  obtain ⟨_, _, _, live, verify, query, recorded, _⟩ := read
  obtain ⟨rows, trusted⟩ := meaning _ _ _ _ verify query
  intro path metadata found
  have actual : pin.original[path]? = some metadata := (sameMetadata_lookup pin.exactMetadata).trans found
  have look : resolve live path = some (metadata.artifact path) := by
    change (recordedView live).resolve _ = _; rw [← recorded]; simp [recordedView, resolve, actual]
  obtain ⟨row, entry, same⟩ := Option.map_eq_some_iff.mp look
  obtain ⟨resolved, references⟩ := rows path row entry; rw [same] at resolved references
  refine ⟨resolved, trusted _ (List.mem_map.mpr
    ⟨(path, metadata), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩) _ resolved, references.trans ?_⟩
  have refs := congrArg (fun r => r.references (metadata.artifact path)) recorded
  change (recordedView pin.original).references _ = (recordedView live).references _ at refs
  have first : (recordedView pin.original).references (metadata.artifact path) = {a | a ∈ metadata.references} := by
    simp [recordedView, Metadata.artifact, actual]
  have second : (recordedView live).references (metadata.artifact path) = {a | a ∈ row.references} := by
    rw [← same]; simp [recordedView, Metadata.artifact, entry]
  exact second.symm.trans (refs.symm.trans first)

/-- Either a first read or a replay, including a replay after the worker
disappeared, certifies the exact saved reachable set in the receiving view.
The statement applies to a verification trace from any transfer provider. -/
public theorem VerifiedRead.closure (read : VerifiedRead registry tag pin t)
    (meaning : Interprets registry tag pin t view) :
    let roots := {a | a ∈ pin.observation.roots}
    referenceClosure view.resolved.refersTo roots =
      referenceClosure (recordedView pin.original).resolved.refersTo roots ∧
    referenceClosure (recordedView pin.original).resolved.refersTo roots ⊆ view.accepted := by
  obtain ⟨u, v, stdout, live, verified, last, same, result⟩ := read
  obtain ⟨rows, trusted⟩ := meaning u v stdout live verified last
  rw [same]; exact result view rows trusted

/-- The two reads need not coincide. Equal roots and metadata
fix the reachable set even across different handles. Model loss by
removing accepted objects at the later view with fixed references. -/
public theorem VerifiedRead.replay {old : Retention.Retained}
    {previous : DestinationObservation Artifact String} {earlier : String} {a : World}
    (first : VerifiedRead registry earlier old a)
    (history : Interprets registry earlier old a previous)
    (again : VerifiedRead registry tag pin t)
    (fresh : Interprets registry tag pin t view)
    (roots : pin.observation.roots = old.observation.roots)
    (binding : sameMetadata pin.original old.original = true)
    (lost : Set Artifact) :
    let selected := {x | x ∈ old.observation.roots}
    referenceClosure view.resolved.refersTo selected =
      referenceClosure previous.resolved.refersTo selected ∧
    (usable view.resolved.refersTo (view.accepted \ lost) selected ↔
      Disjoint (referenceClosure previous.resolved.refersTo selected) lost) := by
  intro selected; obtain ⟨before, _⟩ := first.closure history; obtain ⟨after, accepted⟩ := again.closure fresh
  have same : recordedView pin.original = recordedView old.original :=
    recordedView_eq ((sameObservation_iff ..).mpr fun p => by rw [sameMetadata_lookup binding])
  rw [roots, same] at after accepted
  have equal := after.trans before.symm
  refine ⟨equal, by rw [usable_iff, equal, Set.subset_sdiff, and_iff_right]; exact before.symm ▸ accepted⟩

/-- Recover the same decoded handle, the actual receiving selector and two
verification traces from rechecking the same named claim. No assumption of
equal bytes between arbitrary stores can produce these observations. -/
public theorem named_replay {claim : NamedReceipt.Claim}
    {old current : NamedReceipt.Confirmed claim} {reference : String} {a b : World}
    (first : NamedReceipt.observe claim registry reference a = .ok old b)
    (again : NamedReceipt.observe claim registry reference s = .ok current t) :
    old.retained.handle = current.retained.handle ∧
    old.retained.observation.selector = registry.client.store ∧
    current.retained.observation.selector = registry.client.store ∧
    ∃ earlier later u v,
      VerifiedRead registry earlier old.retained u ∧
      VerifiedRead registry later current.retained v ∧
      ∀ (previous view : DestinationObservation Artifact String),
        Interprets registry earlier old.retained u previous →
        Interprets registry later current.retained v view →
        referenceClosure view.resolved.refersTo {claim.root} =
          referenceClosure previous.resolved.refersTo {claim.root} ∧
        ∀ lost, usable view.resolved.refersTo (view.accepted \ lost) {claim.root} ↔
          Disjoint (referenceClosure previous.resolved.refersTo {claim.root}) lost := by
  obtain ⟨_, _, earlier, _, _, before, _⟩ := NamedReceipt.Handoff.observe_active first
  obtain ⟨_, _, later, _, _, after, _⟩ := NamedReceipt.Handoff.observe_active again
  obtain ⟨left, _, u, original⟩ := NamedReceipt.Handoff.active_capture before
  obtain ⟨right, _, v, live⟩ := NamedReceipt.Handoff.active_capture after
  have start := retained_read (pin := old.retained) original
  have finish := retained_read (pin := current.retained) live
  refine ⟨Except.ok.inj (left.symm.trans right), (capture_result original).2.1,
    (capture_result live).2.1, earlier, later, u, v, start, finish, fun previous view history fresh => ?_⟩
  have binding : sameMetadata current.retained.original old.retained.original = true := decide_eq_true <|
    (of_decide_eq_true current.retained.exactMetadata).trans ((of_decide_eq_true current.exactMetadata).symm.trans
      ((of_decide_eq_true old.exactMetadata).trans (of_decide_eq_true old.retained.exactMetadata).symm))
  have result := fun lost => start.replay history finish fresh (current.roots.trans old.roots.symm) binding lost
  simp only [old.roots, Array.mem_singleton, Set.ofPred_eq_eq_singleton] at result
  exact ⟨(result ∅).1, fun lost => (result lost).2⟩

/-- A joint read for a different configured store cannot answer this
request, even if the entire table and every selected artifact match. -/
public theorem wrong_store
    {request : Capabilities.Request String String} {transcript : Realization.ChainObservation}
    {origin : Receipt} {q : Query request transcript origin}
    (observed : registry.observeSelectedWithAttachments handles tag s =
      .ok (some (receiving, attachments)) t)
    (different : registry.destination ≠ q.scope.destination ∨
      registry.storeDir ≠ q.scope.storeDir ∨ registry.client.store ≠ q.selector) :
    ¬ Delivered check q receiving := by
  intro answered
  obtain ⟨owner, _, dir, selector, _⟩ := selected_transfer observed answered
  exact different.elim (· owner) fun mismatch => mismatch.elim (· dir) (· selector)

open Retention (FamilyMember FamilySource Retained)

variable {key : String} {members : Array FamilyMember} {source : FamilySource} {attachment : Option String}

/-- The check made inside the common registry lock. Installation uses the
selected members in request order. A retry can instead find the ordered
references and all independent registrations of the existing family. -/
public def FamilyCheck (registry : Retention.Registry) (key : String) (members : Array FamilyMember)
    (tag : String) (attachment : Option String) (pin : Retained) (source : FamilySource) : Prop :=
  match source with
  | .members => ∃ x y z attachments table, ∃ binding : Retention.Binding,
      Retention.selectedBindings (members.map fun m => (m.registry, m.handle)) x =
        .ok (some (members.map (·.root), attachments, table)) y ∧
      binding.attachment? = attachment ∧
      binding.family?.map (·.map String.toUTF8) = some (members.map fun m => m.handle.reference) ∧
      Retention.prepareLocked registry key binding table tag
        (fun b before => Retention.finish registry b.handle b before) y = .ok pin z
  | .existing => ∃ x y z w old,
      Retention.readBinding registry key x = .ok (some old) y ∧ old.handle = pin.handle ∧
      old.attachment? = attachment ∧
      old.family?.map (·.map String.toUTF8) = some (members.map fun m => m.handle.reference) ∧
      old.roots y = .ok (members.map (·.root)) z ∧ Retention.rootsRegistered registry old z = .ok true w

private theorem installed
    (ok : Retention.installFamily registry key members tag attachment s = .ok (some (pin, source)) t) :
    FamilyCheck registry key members tag attachment pin source ∧ ∃ b, VerifiedRead registry tag pin b := by
  apply Triple.of_ok ok; unfold Retention.installFamily; set_option experimental.vcgen true in vcgen
  · obtain ⟨rfl, rfl⟩ := by simpa only [Option.some.injEq, Prod.mk.injEq] using ‹some (_, _) = some (pin, source)›
    subst_vars
    refine ⟨s, _, _, _, _, _, ‹Retention.selectedBindings _ s = _›, rfl, ?_,
      ‹Retention.prepareLocked _ _ _ _ _ _ _ = _›⟩
    simp [binding, Retention.sources, Retention.Handle.reference, Function.comp_def]
  · obtain ⟨rfl, rfl⟩ := by simpa only [Option.some.injEq, Prod.mk.injEq] using ‹some (_, _) = some (pin, source)›
    rcases NamedReceipt.Handoff.prepared_capture ‹Retention.prepareLocked _ _ _ _ _ _ _ = _› with ⟨_, _, cap⟩
    exact ⟨_, retained_read cap⟩
  all_goals cases ‹none = some (pin, source)›

private theorem checked_family
    (ok : Retention.familyLocked registry key members tag attachment s = .ok (some (pin, source)) t) :
    FamilyCheck registry key members tag attachment pin source ∧ ∃ b, VerifiedRead registry tag pin b := by
  apply Triple.of_ok ok; unfold Retention.familyLocked Retention.receipt
  set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true, beq_iff_eq]
  · obtain ⟨rfl, rfl⟩ := ‹_ = pin ∧ _ = source›
    obtain ⟨hfam, hatt⟩ := ‹Retention.Binding.family? _ = _ ∧ _›
    exact ⟨_, _, _, _, _, ‹Retention.readBinding _ _ _ = _›, rfl, hatt,
      by rw [hfam]; simp [Retention.sources, Retention.Handle.reference, Function.comp_def],
      ‹Retention.Binding.roots _ _ = _›, ‹Retention.rootsRegistered _ _ _ = _›⟩
  · obtain ⟨rfl, rfl⟩ := ‹_ = pin ∧ _ = source›
    rcases NamedReceipt.Handoff.capture_scope ‹Retention.capture _ _ _ _ = _› with ⟨_, _, cap⟩
    exact ⟨_, retained_read cap⟩
  all_goals first | exact (installed ‹_›).1 | exact (installed ‹_›).2

/-- Successful retention uses the supplied registry and exact output
order. The capture is fresh even when all original bindings have retired
and only the independently registered family remains. -/
public theorem retainFamily_read
    (ok : registry.retainFamily key members tag attachment s = .ok (some (pin, source)) t) :
    members.isEmpty = false ∧ (∀ m ∈ members, m.colocated registry = true) ∧
    pin.handle.key = key ∧ pin.handle.directory = registry.directory.toString ∧
    pin.handle.destination = registry.destination ∧ pin.observation.roots = members.map (·.root) ∧
    FamilyCheck registry key members tag attachment pin source ∧
    ∃ b, VerifiedRead registry tag pin b := by
  apply Triple.of_ok ok; unfold Retention.Registry.retainFamily
  set_option experimental.vcgen true in vcgen <;> simp_all
  · obtain ⟨i, hi, hmem⟩ := Array.mem_iff_getElem.mp ‹_ ∈ members›
    rw [← hmem]; exact ‹∀ (i : ℕ) (x : i < members.size), members[i].colocated registry = true› i hi
  all_goals have ran := ‹Retention.familyLocked _ _ _ _ _ _ = _›; first | exact (checked_family ran).1 | exact (checked_family ran).2

/-- Given the authenticated order of all requested names and the meaning
of this one verification, only a common allowed realization remains. -/
public theorem retainFamily_direct {Fact : Type*}
    (ok : registry.retainFamily key members tag attachment s = .ok (some (pin, source)) t)
    (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (drv : String) (names : Set String) (answer : names → Artifact)
    (order : Array names) (covered : ∀ i, i ∈ order)
    (aligned : members.map (·.root) = order.map answer) :
    ∃ b, VerifiedRead registry tag pin b ∧
      ∀ receiver, Interprets registry tag pin b receiver →
        (answer ∈ directResults allowed (fun _ => none) drv [] names receiver facts ↔
          ∃ interpretation ∈ allowed facts, ∀ i,
            interpretation.output drv i.val = some (answer i)) := by
  obtain ⟨_, _, _, _, _, roots, _, b, read⟩ := retainFamily_read ok
  refine ⟨b, read, fun receiver meaning => ?_⟩
  have exactRoots : {a | a ∈ pin.observation.roots} = Set.range answer := by
    ext a; simp only [roots, aligned, Set.mem_ofPred_eq, Array.mem_map, covered, true_and, Set.mem_range]
  have usable := pin.observation.usable (read.coherent meaning); rw [exactRoots] at usable
  rw [mem_directResults_iff, ← AddressedClosure.usable_iff_exists_closed_subset, and_iff_left usable]
  simp only [Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq, exists_eq_left']

/-! ## Interval tracking of a multi-root receipt -/

section Interval

open RetentionRelease
local notation "View" => DestinationObservation Artifact String

/-- Artifacts reachable from the requested roots, excluding any unrelated
rows in a closed upper bound. -/
@[expose] public def required (receipt : Receipt) : Set Artifact :=
  referenceClosure (recordedView receipt.table).resolved.refersTo {a | a ∈ receipt.roots}

/-- Exact registration and complete outgoing addresses at the selected
objects. Other objects and trust policy can vary independently. -/
@[expose] public def Present (receipt : Receipt) (view : View) : Prop :=
  ∀ a ∈ required receipt, view.resolve a.path = some a ∧
    (recordedView receipt.table).references a = view.references a

variable {receipt : Receipt} {view : View}

private theorem recorded (receipt : Receipt) :
    Transfer (recordedView receipt.table) (recordedView receipt.table)
      {a | a ∈ receipt.roots} :=
  transfer_of_receipt receipt (agreesOnRows_of_sameMetadata (by simp [sameMetadata]))
    (recorded_coherent _) (recorded_coherent _)

/-- A coherent receiving read initializes both registration and trust. -/
public theorem present_of_coherent
    (coherent : Coherent receipt.table view.references view.resolve view.accepted) :
    Present receipt view ∧ required receipt ⊆ view.accepted := by
  have exactRows := recorded_coherent receipt.table
  have subset := (recorded receipt).exact.2.2
  have each (a : Artifact) (member : a ∈ required receipt) :
      view.resolve a.path = some a ∧ a ∈ view.accepted ∧
        (recordedView receipt.table).references a = view.references a := by
    obtain ⟨row, entry, same⟩ := Option.map_eq_some_iff.mp (subset member : resolve receipt.table a.path = some a)
    obtain ⟨resolved, accepted, refs⟩ := coherent entry; rw [same] at resolved accepted refs
    have source := (exactRows entry).2.2; rw [same] at source; exact ⟨resolved, accepted, source.trans refs.symm⟩
  exact ⟨fun a ha => ⟨(each a ha).1, (each a ha).2.2⟩, fun a ha => (each a ha).2.1⟩

/-- Restrict the recorded transfer certificate to its actual reachable
objects and transport all resolutions to a later view. -/
public theorem Present.transfer (present : Present receipt view) :
    Transfer (recordedView receipt.table) {view with accepted := required receipt}
      {a | a ∈ receipt.roots} := by
  obtain ⟨objects, roots, _, closed⟩ := recorded receipt
  have inside : required receipt ⊆ objects := fun a member => by
    obtain ⟨root, selected, reachable⟩ := (mem_referenceClosure ..).mp member
    clear member; induction reachable with
    | refl => exact roots selected
    | tail _ edge ih =>
      obtain ⟨p, declared, resolves⟩ := edge
      obtain ⟨_, found, same, _⟩ := (closed _ ih).2 p declared
      exact Option.some.inj (same.symm.trans resolves) ▸ found
  refine ⟨required receipt, fun r hr => (mem_referenceClosure ..).mpr ⟨r, hr, .refl⟩,
    Set.Subset.rfl, fun a member => ⟨(present a member).2, fun address declared => ?_⟩⟩
  obtain ⟨child, _, resolved, _⟩ := (closed a (inside member)).2 address declared
  obtain ⟨r, hr, reaches⟩ := (mem_referenceClosure ..).mp member
  have next : child ∈ required receipt := (mem_referenceClosure ..).mpr ⟨r, hr, reaches.tail ⟨address, declared, resolved⟩⟩
  have registered := (present child next).1; rw [resolve_path resolved] at registered
  exact ⟨child, next, resolved, registered⟩

/-- With the recorded graph present, acceptance of the exact closure
is sufficient for an address-total transfer in the actual receiving view.
An unresolved reference cannot disappear by dropping unsuccessful lookups. -/
public theorem Present.transfer_iff (present : Present receipt view) :
    Transfer (recordedView receipt.table) view {a | a ∈ receipt.roots} ↔
      required receipt ⊆ view.accepted := by
  refine ⟨fun t => t.exact.2.2, fun accepted =>
    let ⟨objects, covers, subset, closed⟩ := present.transfer; ⟨objects, covers, subset.trans accepted, closed⟩⟩

/-- The protection needed between adjacent cuts. A selected root can
be protected by a different, still registered ancestor. Preserve the exact
registration and direct addresses of what the active roots protect. -/
public structure Protected (roots active : Set Artifact) (before after : View) : Prop where
  /-- Every selected root has coverage before a possible collection. -/
  covered : roots ⊆ referenceClosure before.resolved.refersTo active
  /-- No removal, substitution or change of outgoing references under a live root. -/
  preserve : ∀ a ∈ referenceClosure before.resolved.refersTo active,
    before.resolve a.path = some a →
    after.resolve a.path = some a ∧ before.references a = after.references a

/-- Coverage of the roots propagates registration through the entire
selected closure, with no assumption about the next acceptance policy. -/
public theorem Present.next {after : View} {active : Set Artifact}
    (present : Present receipt view)
    (protection : Protected {a | a ∈ receipt.roots} active view after) :
    Present receipt after := by
  intro a member
  have hreq : referenceClosure view.resolved.refersTo {a | a ∈ receipt.roots} = required receipt :=
    present.transfer.exact.2.1
  obtain ⟨root, selected, reaches⟩ := (mem_referenceClosure ..).mp (hreq.symm ▸ member)
  obtain ⟨pin, held, path⟩ := (mem_referenceClosure ..).mp (protection.covered selected)
  obtain ⟨read, declared⟩ := present a member
  obtain ⟨retained, agrees⟩ := protection.preserve a ((mem_referenceClosure ..).mpr ⟨pin, held, path.trans reaches⟩) read
  exact ⟨retained, declared.trans agrees⟩

/-- A fixed destination owes the exact captured closure through the
inclusive last cut. Time zero is the final receiving observation. -/
@[expose] public def promise (receipt : Receipt) (last : Nat) : Promise Nat String Artifact :=
  ⟨{a | a ∈ receipt.roots}, {i | i ≤ last}, fun _ route => route = receipt.scope.destination,
    some (required receipt)⟩

/-- Loss of acceptance at a reachable identity, even temporarily, is
the remaining obstruction under uninterrupted physical protection. -/
public theorem kept_iff (views : String → Nat → View) (last : Nat) (active : Nat → Set Artifact)
    (coherent : let first := views receipt.scope.destination 0
      Coherent receipt.table first.references first.resolve first.accepted)
    (protect : let atCut := views receipt.scope.destination
      ∀ i < last, Protected {a | a ∈ receipt.roots} (active i) (atCut i) (atCut (i+1))) :
    let atCut := views receipt.scope.destination
    (∀ i ≤ last, Present receipt (atCut i)) ∧
      ((promise receipt last).kept (fun dest i => (views dest i).resolved) ↔
        ∀ i < last, ∀ a ∈ required receipt, a ∈ (atCut i).accepted → a ∈ (atCut (i+1)).accepted) := by
  intro atCut
  obtain ⟨start, accepted⟩ := present_of_coherent (receipt := receipt) (view := atCut 0) coherent
  have allCuts : ∀ i ≤ last, Present receipt (atCut i) := fun i h => by
    induction i with | zero => exact start | succ i ih => exact (ih (Nat.le_of_succ_le h)).next (protect i h)
  refine ⟨allCuts, ?_⟩; unfold promise; rw [kept_iff_exact]
  refine ⟨fun kept i h a ha _ => (kept (i+1) h).2 ha, fun trust i h => ⟨(allCuts i h).transfer.exact.2.1, fun a ha => ?_⟩⟩
  change i ≤ last at h
  induction i with | zero => exact accepted ha | succ i ih => exact trust i h a ha (ih (Nat.le_of_succ_le h))

/-- Carry the recorded roots to one receiving view through zero or more
changes of protection. The caller identifies these views with actual
observations. This relation alone does not date them or promise acceptance
between them. -/
@[expose] public def ProtectedUntil (receipt : Receipt) : View → View → Prop :=
  Relation.ReflTransGen fun before after =>
    ∃ active, Protected {a | a ∈ receipt.roots} active before after

/-- Each handoff preserves the registered closure, including its direct references. -/
public theorem ProtectedUntil.present {receipt first last}
    (steps : ProtectedUntil receipt first last) (initial : Present receipt first) :
    Present receipt last := by
  induction steps with
  | refl => exact initial
  | tail _ step ih => obtain ⟨_, p⟩ := step; exact ih.next p

/-- The caller identifies all endpoint views with the same physical
receiving observation. One interpretation must explain all names.
Acceptance is needed exactly on the union of reachable closures. -/
public theorem protected_direct_iff {Fact : Type*}
    (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (drv : String) (names : Set String)
    (answer : names → Artifact) (receipts : names → Receipt) (view : View)
    (reads : ∀ i, (receipts i).roots = #[answer i] ∧
      ∃ first, Present (receipts i) first ∧ ProtectedUntil (receipts i) first view) :
    answer ∈ directResults allowed (fun _ => none) drv [] names view facts ↔
    (∃ interpretation ∈ allowed facts, ∀ i, interpretation.output drv i.val = some (answer i)) ∧
      (⋃ i, required (receipts i)) ⊆ view.accepted := by
  rw [mem_directResults_iff, ← AddressedClosure.usable_iff_exists_closed_subset, usable_range_iff, Set.iUnion_subset_iff]
  refine and_congr (by simp only [Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq, exists_eq_left'])
    (forall_congr' fun i => ?_)
  obtain ⟨one, _, initial, steps⟩ := reads i
  have present := steps.present initial
  have roots : {a | a ∈ (receipts i).roots} = ({answer i} : Set Artifact) := by ext a; simp [one]
  rw [← roots]
  refine ⟨fun u => ?_, fun acc => (present.transfer_iff.mpr acc).exact.1⟩
  have resolved := ((AddressedClosure.usable_iff_resolved_usable_and_total _ _ _ _ view.resolved.refersTo (fun _ _ => Iff.rfl)).mp u).1
  have hreq : referenceClosure view.resolved.refersTo {a | a ∈ (receipts i).roots} = required (receipts i) :=
    present.transfer.exact.2.1
  rw [Availability.usable_iff, hreq] at resolved; exact resolved

/-- Recover the selected registry capture and its actual verification
and final query. Pair their interpretation with the initial cut. The
lock supplies no evidence about subsequent protection or trust. -/
public theorem selected_interval {registry : Retention.Registry} {handles : Array Retention.Handle}
    {tag : String} {s t : World} {attachments : Array (Option String)}
    (observed : registry.observeSelectedWithAttachments handles tag s =
      .ok (some (receipt, attachments)) t) :
    receipt.scope = ⟨registry.destination, tag, registry.storeDir⟩ ∧
    receipt.selector = registry.client.store ∧
    ∃ u v b stdout live,
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      PublicationEvidence.Query registry.nix registry.client receipt.scope receipt.roots live v b ∧
      ∀ (views : String → Nat → View) (last : Nat) (active : Nat → Set Artifact),
        let atCut := views receipt.scope.destination
        (∀ path row, live[path]? = some row →
          (atCut 0).resolve path = some (row.artifact path) ∧
          (atCut 0).references (row.artifact path) = {a | a ∈ row.references}) →
        (∀ path ∈ receipt.table.toList.map Prod.fst, ∀ artifact,
          (atCut 0).resolve path = some artifact → artifact ∈ (atCut 0).accepted) →
        (∀ i < last, Protected {a | a ∈ receipt.roots} (active i) (atCut i) (atCut (i+1))) →
        ((promise receipt last).kept (fun dest i => (views dest i).resolved) ↔
          ∀ i < last, ∀ a ∈ required receipt, a ∈ (atCut i).accepted → a ∈ (atCut (i+1)).accepted) := by
  obtain ⟨_, _, _, b, captured⟩ := selected_capture observed
  obtain ⟨scope, selector, _, _, u, v, stdout, _, live, _, _, verify, lastRead, same⟩ := capture_calls captured
  exact ⟨scope, selector, u, v, b, stdout, live, verify, by rw [scope]; exact lastRead,
    fun views last active rows trusted protection => (kept_iff (receipt := receipt) views last active
      (verified_rows (receiver := views receipt.scope.destination 0) same rows trusted) protection).2⟩

/-- A single temporary policy change defeats the interval promise, even
with every root continuously protected and identical endpoint views.
The omitted object can be a dependency rather than a selected root. -/
public theorem temporary_loss {object : Artifact} (needed : object ∈ required receipt)
    (coherent : Coherent receipt.table view.references view.resolve view.accepted) :
    let atCut := fun i : Nat =>
      {view with accepted := if i = 1 then view.accepted \ {object} else view.accepted}
    let roots := {a | a ∈ receipt.roots}
    atCut 0 = view ∧ atCut 2 = view ∧
    (∀ i < 2, Protected roots roots (atCut i) (atCut (i+1))) ∧
    ¬ (promise receipt 2).kept (fun _ i => (atCut i).resolved) := by
  intro atCut roots
  have protect : ∀ i < 2, Protected roots roots (atCut i) (atCut (i+1)) := fun i _ =>
    ⟨fun a ha => (mem_referenceClosure ..).mpr ⟨a, ha, .refl⟩, fun _ _ r => ⟨r, rfl⟩⟩
  refine ⟨rfl, rfl, protect, fun kept => ((kept_iff (receipt := receipt) (fun _ => atCut) 2 (fun _ => roots)
    coherent protect).2.mp kept 0 (by decide) object needed
      ((present_of_coherent (receipt := receipt) (view := view) coherent).2 needed)).2 rfl⟩

end Interval

end Hydra.Store.PublicationRefinement.Joint
