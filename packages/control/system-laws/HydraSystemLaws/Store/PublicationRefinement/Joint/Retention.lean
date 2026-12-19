module

public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraStore.Retention
public import HydraStoreNixLaws.Retention
import all HydraSystemLaws.Store.NamedReceipt.Recovery
import all HydraSystemLaws.Store.NamedReceipt.Guard
import all HydraStore.Retention
import all HydraStore.PublicationEvidence
public import HydraFoundationProof.WP

/-!
# Reading retained outputs at a receiving store

The registry reads all selected bindings under its lock and asks one Nix
client to verify the merged closure. The final metadata read must describe
one receiving view. Acceptance of the verified paths in that view requires
the caller's trust policy and a guarantee against intervening replacement.
-/

namespace Hydra.Store.PublicationRefinement.Joint

open PublicationEvidence JobPublication
open Hydra.Protocol.JointObservation
open Hydra.WP Std.WP

variable {registry : Retention.Registry} {handles : Array Retention.Handle}
  {tag : String} {s t : World} {receiving : Receipt} {attachments : Array (Option String)}

private structure SelectedObservationWitness {α : Type} (registry : Retention.Registry)
    (handles : Array Retention.Handle) (tag : String) (s t : World)
    (act : Receipt → Array (Option String) → IO α) (answer : α) where
  nonempty : handles.isEmpty = false
  lock : IO.FS.Handle
  opened : World
  held : World
  before : World
  received : World
  used : World
  expected : Table
  receipt : Receipt
  attachments : Array (Option String)
  openLock : IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock opened
  locked : lock.lock true opened = .ok () held
  selected : Retention.selectedBindings (handles.map fun handle => (registry, handle)) held =
    .ok (some (receipt.roots, attachments, expected)) before
  captured : capture registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
    receipt.roots (some expected) before = .ok receipt received
  acted : act receipt attachments received = .ok answer used
  unlocked : lock.unlock used = .ok () t

private structure CaptureCallsWitness (nix : System.FilePath) (client : Nix.Client)
    (scope : Scope) (roots : Array Artifact) (expected : Option Table)
    (receipt : Receipt) (s t : World) where
  scopeEq : receipt.scope = scope
  selectorEq : receipt.selector = client.store
  rootsEq : receipt.roots = roots
  expectedEq : ∀ table ∈ expected, receipt.table.toList = table.toList
  u : World
  v : World
  stdout : String
  before : Table
  after : Table
  first : PublicationEvidence.Query nix client scope roots before s u
  left : sameObservation before receipt.table = true
  verify : Command nix client #["store", "verify", "--stdin"]
    (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v
  last : PublicationEvidence.Query nix client scope roots after v t
  right : sameObservation receipt.table after = true

private theorem captureCallsWitness {nix : System.FilePath} {client : Nix.Client}
    {scope : Scope} {roots : Array Artifact} {expected : Option Table}
    {receipt : Receipt} {s t : World}
    (h : capture nix client scope roots expected s = .ok receipt t) :
    Nonempty (CaptureCallsWitness nix client scope roots expected receipt s t) := by
  obtain ⟨scopeEq, selectorEq, rootsEq, expectedEq, u, v, stdout, before, after,
    first, left, verify, last, right⟩ := capture_calls h
  exact ⟨⟨scopeEq, selectorEq, rootsEq, expectedEq, u, v, stdout, before, after,
    first, left, verify, last, right⟩⟩

/-- The ordered handles supplied the roots, attachments and merged metadata
checked by the registry. -/
public def SelectedBindings (registry : Retention.Registry) (handles : Array Retention.Handle)
    (roots : Array Artifact) (attachments : Array (Option String)) (table : Table) (s t : World) : Prop :=
  Retention.selectedBindings (handles.map fun handle => (registry, handle)) s =
    .ok (some (roots, attachments, table)) t

private theorem selectedObservationWitness {act : Receipt → Array (Option String) → IO α} {answer : α}
    (observed : registry.withSelectedObservation handles tag act s = .ok (some answer) t) :
    Nonempty (SelectedObservationWitness registry handles tag s t act answer) := by
  unfold Retention.Registry.withSelectedObservation at observed
  split at observed
  · cases (EIO.pure_ok observed).1
  rename_i nonempty
  obtain ⟨_, _, _, _, opened, enter, ran, leave⟩ := Retention.lock_ok observed
  obtain ⟨bounds, _, selected, rest⟩ := EIO.bind_ok ran
  rcases bounds with _ | ⟨roots, extra, expected⟩
  · cases (EIO.pure_ok rest).1
  obtain ⟨receipt, _, ok, next⟩ := EIO.bind_ok rest
  obtain ⟨value, _, consumed, out⟩ := EIO.bind_ok next
  obtain ⟨heq, rfl⟩ := EIO.pure_ok out
  cases heq
  obtain ⟨_, _, same⟩ := capture_result ok
  exact ⟨⟨by simpa using nonempty, _, _, _, _, _, _, expected, receipt, extra,
    opened, enter, by rw [same]; exact selected, by rw [same]; exact ok, consumed, leave⟩⟩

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
  obtain ⟨w⟩ := selectedObservationWitness observed
  exact ⟨w.nonempty, w.lock, w.opened, w.held, w.before, w.received, w.used,
    w.expected, w.receipt, w.attachments, w.openLock, w.locked, w.selected,
    w.captured, w.acted, w.unlocked⟩

/-- Recover the one receiving capture used by the registry, including the
actual scope and the expected merged metadata. -/
public theorem selected_capture
    (observed : registry.observeSelectedWithAttachments handles tag s =
      .ok (some (receiving, attachments)) t) :
    handles.isEmpty = false ∧
      ∃ expected a b, capture registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ receiving.roots (some expected) a =
          .ok receiving b := by
  obtain ⟨w⟩ := selectedObservationWitness observed
  obtain ⟨heq, _⟩ := EIO.pure_ok w.acted
  exact ⟨w.nonempty, w.expected, _, _, (Prod.mk.inj heq).1 ▸ w.captured⟩

/-- A row of the retained table has a live counterpart with the same exact
artifact and reference set. Order and repeated references may differ. -/
public theorem live_row {table live : Table} (same : sameObservation table live = true)
    {path : String} {row : Metadata} (found : table[path]? = some row) :
    ∃ current, live[path]? = some current ∧ current.artifact path = row.artifact path ∧
      ∀ address, address ∈ current.references ↔ address ∈ row.references := by
  have matched := (sameObservation_iff ..).mp same path
  rw [found, Option.map_some] at matched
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
  obtain ⟨w⟩ := captureCallsWitness ok
  obtain ⟨_, ⟨_, process, _, rfl⟩, parsed⟩ := read
  obtain ⟨_, ⟨_, actual, _, rfl⟩, decoded⟩ := w.first
  rw [process] at actual
  cases actual
  rw [parsed] at decoded
  cases decoded
  have exactRows : sameMetadata receipt.table expected = true :=
    decide_eq_true (w.expectedEq _ (by simp))
  obtain ⟨row, found, _, refs⟩ := live_row w.left now
  have equal := Option.some.inj (found.symm.trans ((sameMetadata_lookup exactRows).trans saved))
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
  obtain ⟨resolved, direct⟩ := registration path current present
  rw [identity] at resolved direct
  have sent : path ∈ table.toList.map Prod.fst :=
    List.mem_map.mpr ⟨(path, row), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩
  exact ⟨resolved, trusted path sent _ resolved, direct.trans (Set.ext refs)⟩

/-- The registry's positive joint read followed by a checked selection
identifies the receiver, the exact verification input and both recursive
queries. A coherent origin, faithful final registrations and acceptance
of those verified paths in one view suffice for the whole transfer. -/
public theorem selected_transfer
    {request : Capabilities.Request String String} {transcript : Realization.ChainObservation}
    {origin : Receipt} {q : Query request transcript origin}
    (observed : registry.observeSelectedWithAttachments handles tag s =
      .ok (some (receiving, attachments)) t)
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
    dsimp only at dest label dir
    rw [dest, label, dir]
  rw [scope] at ok
  obtain ⟨w⟩ := captureCallsWitness ok
  refine ⟨dest, label, dir, selector, roots_eq delivery, _, _, _, _, _, _, _,
    w.first, w.left, w.verify, w.last, w.right, ?_⟩
  intro worker receiver source registration trusted
  exact transfer delivery source (verified_rows w.right registration trusted)

/-- Fresh reference order and duplicate edges are invisible in the
recorded view. Every resolved identity and direct edge remains visible. -/
public theorem recordedView_eq {table live : Table} (same : sameObservation table live = true) :
    recordedView table = recordedView live := by
  have resolution : resolve table = resolve live := by
    funext p
    have rows := (sameObservation_iff ..).mp same p
    cases h : table[p]? <;> cases k : live[p]? <;>
      simp [h, k, Metadata.normalized_eq_iff] at rows
    · simp [resolve, h, k]
    · simp [resolve, h, k, Metadata.artifact, rows.1, rows.2.1]
  unfold recordedView
  rw [resolution]
  congr 1
  funext x
  ext address
  have rows := (sameObservation_iff ..).mp same x.path
  cases h : table[x.path]? <;> cases k : live[x.path]? <;>
    simp [h, k, Metadata.normalized_eq_iff] at rows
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
        (∀ path row, live[path]? = some row →
          receiver.resolve path = some (row.artifact path) ∧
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
  obtain ⟨w⟩ := captureCallsWitness captured
  have views : recordedView pin.original = recordedView w.after := recordedView_eq
    ((sameObservation_iff ..).mpr fun p => by
      rw [sameMetadata_lookup pin.exactMetadata]
      exact (sameObservation_iff ..).mp w.right p)
  refine ⟨_, _, _, _, w.verify, w.last, views, ?_⟩
  intro receiver registered trusted
  rw [← views]
  exact retained_closure pin (verified_rows w.right registered trusted)


/-- The two external promises about one particular verification and final
recursive read. The daemon reports each row's complete reference set and
the verified paths remain acceptable at that final observation. -/
public def Interprets (registry : Retention.Registry) (tag : String)
    (pin : Retention.Retained) (t : World)
    (view : DestinationObservation Artifact String) : Prop :=
  ∀ u v stdout live,
    Command registry.nix registry.client #["store", "verify", "--stdin"]
      (some (String.intercalate "\n" (pin.observation.table.toList.map Prod.fst) ++ "\n")) stdout u v →
    PublicationEvidence.Query registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ pin.observation.roots live v t →
    (∀ path row, live[path]? = some row →
      view.resolve path = some (row.artifact path) ∧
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
  have actual : pin.original[path]? = some metadata :=
    (sameMetadata_lookup pin.exactMetadata).trans found
  have look : resolve live path = some (metadata.artifact path) := by
    change (recordedView live).resolve _ = _
    rw [← recorded]
    simp [recordedView, resolve, actual]
  unfold resolve at look
  obtain ⟨row, entry, same⟩ := Option.map_eq_some_iff.mp look
  obtain ⟨resolved, references⟩ := rows path row entry
  rw [same] at resolved references
  have member : path ∈ pin.observation.table.toList.map Prod.fst := List.mem_map.mpr
    ⟨(path, metadata), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩
  refine ⟨resolved, trusted _ member _ resolved, references.trans ?_⟩
  have refs := congrArg (fun r => r.references (metadata.artifact path)) recorded
  change (recordedView pin.original).references _ = (recordedView live).references _ at refs
  have first : (recordedView pin.original).references (metadata.artifact path) =
      {a | a ∈ metadata.references} := by simp [recordedView, Metadata.artifact, actual]
  have second : (recordedView live).references (metadata.artifact path) =
      {a | a ∈ row.references} := by rw [← same]; simp [recordedView, Metadata.artifact, entry]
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
  rw [same]
  exact result view rows trusted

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
  intro selected
  obtain ⟨before, _⟩ := first.closure history
  obtain ⟨after, accepted⟩ := again.closure fresh
  have same : recordedView pin.original = recordedView old.original :=
    recordedView_eq ((sameObservation_iff ..).mpr fun p => by rw [sameMetadata_lookup binding])
  rw [roots, same] at after accepted
  have equal := after.trans before.symm
  refine ⟨equal, ?_⟩
  rw [usable_iff, equal, Set.subset_sdiff, and_iff_right]
  exact before.symm ▸ accepted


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
    (capture_result live).2.1, earlier, later, u, v, start, finish, ?_⟩
  intro previous view history fresh
  have binding : sameMetadata current.retained.original old.retained.original = true := by
    apply decide_eq_true
    exact (of_decide_eq_true current.retained.exactMetadata).trans
      ((of_decide_eq_true current.exactMetadata).symm.trans
        ((of_decide_eq_true old.exactMetadata).trans (of_decide_eq_true old.retained.exactMetadata).symm))
  have result := fun lost => start.replay history finish fresh
    (current.roots.trans old.roots.symm) binding lost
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
public def FamilyCheck (registry : Retention.Registry) (key : String)
    (members : Array FamilyMember) (tag : String) (attachment : Option String)
    (pin : Retained) (source : FamilySource) : Prop :=
  match source with
  | .members => ∃ x y z attachments table, ∃ binding : Retention.Binding,
      Retention.selectedBindings (members.map fun m => (m.registry, m.handle)) x =
        .ok (some (members.map (·.root), attachments, table)) y ∧
      binding.attachment? = attachment ∧
      binding.family?.map (·.map String.toUTF8) = some (members.map fun m => m.handle.reference) ∧
      Retention.prepareLocked registry key binding table tag
        (fun b before => Retention.finish registry b.handle b before) y = .ok pin z
  | .existing => ∃ x y z w old,
      Retention.readBinding registry key x = .ok (some old) y ∧
      old.handle = pin.handle ∧
      old.attachment? = attachment ∧
      old.family?.map (·.map String.toUTF8) = some (members.map fun m => m.handle.reference) ∧
      old.roots y = .ok (members.map (·.root)) z ∧
      Retention.rootsRegistered registry old z = .ok true w

private theorem installed
    (ok : Retention.installFamily registry key members tag attachment s = .ok (some (pin, source)) t) :
    FamilyCheck registry key members tag attachment pin source ∧ ∃ b, VerifiedRead registry tag pin b := by
  unfold Retention.installFamily at ok
  obtain ⟨chosen, u, selected, ok⟩ := EIO.bind_ok ok
  cases chosen
  · cases (EIO.pure_ok ok).1
  rename_i result
  obtain ⟨roots, attachments, table⟩ := result
  dsimp only at ok
  split at ok
  case isFalse => cases (EIO.pure_ok ok).1
  rename_i eq
  obtain ⟨_, _, ran, done⟩ := EIO.bind_ok ok
  obtain ⟨heq, rfl⟩ := EIO.pure_ok done
  cases heq
  obtain ⟨_, _, captured⟩ := NamedReceipt.Handoff.prepared_capture ran
  refine ⟨⟨s, u, _, attachments, table, _, by rwa [← eq], rfl, ?_, ran⟩, _, retained_read captured⟩
  simp [Retention.sources, Retention.Handle.reference, Function.comp_def]

private theorem checked_family
    (ok : Retention.familyLocked registry key members tag attachment s = .ok (some (pin, source)) t) :
    FamilyCheck registry key members tag attachment pin source ∧ ∃ b, VerifiedRead registry tag pin b := by
  unfold Retention.familyLocked at ok
  obtain ⟨retired, x, _, ok⟩ := EIO.bind_ok ok
  cases retired
  case true =>
    dsimp only at ok
    simp only [↓reduceIte] at ok
    cases (EIO.pure_ok ok).1
  obtain ⟨existing, y, read, ok⟩ := EIO.bind_ok ok
  cases existing
  · exact installed ok
  rename_i old
  dsimp only at ok
  split at ok
  case isFalse => cases (EIO.pure_ok ok).1
  rename_i same
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨_, z, roots, ok⟩ := EIO.bind_ok ok
  split at ok
  case isFalse => cases (EIO.pure_ok ok).1
  rename_i order
  obtain ⟨active, w, registered, ok⟩ := EIO.bind_ok ok
  cases active
  · exact installed ok
  obtain ⟨_, _, fresh, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, _, result, done⟩ := EIO.bind_ok ok
  obtain ⟨heq, rfl⟩ := EIO.pure_ok done
  cases heq
  unfold Retention.receipt at result
  split at result
  case isFalse => exact (EIO.throw_ok_absurd result).elim
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok result
  obtain ⟨_, _, captured⟩ := NamedReceipt.Handoff.capture_scope fresh
  refine ⟨⟨x, y, z, w, old, read, rfl, same.2, ?_, by rwa [← order], registered⟩,
    _, retained_read captured⟩
  rw [same.1]
  simp [Retention.sources, Retention.Handle.reference, Function.comp_def]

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
  unfold Retention.Registry.retainFamily at ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  split at ok
  case isTrue => cases (EIO.pure_ok ok).1
  rename_i nonempty
  split at ok
  case isFalse => cases (EIO.pure_ok ok).1
  rename_i localMembers
  obtain ⟨reply, _, locked, done⟩ := EIO.bind_ok ok
  cases reply
  · cases (EIO.pure_ok done).1
  rename_i reply
  obtain ⟨actual, route⟩ := reply
  dsimp +zetaHave only at done
  split at done
  case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok done; exact (EIO.throw_ok_absurd bad).elim
  rename_i selected
  obtain ⟨heq, rfl⟩ := EIO.pure_ok done
  cases heq
  obtain ⟨_, _, ran⟩ := NamedReceipt.Handoff.locked_inv locked
  exact ⟨by simpa using nonempty, Array.all_eq_true_iff_forall_mem.mp localMembers,
    selected.1, selected.2.1, selected.2.2.1, selected.2.2.2, checked_family ran⟩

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
  refine ⟨b, read, ?_⟩
  intro receiver meaning
  have exactRoots : {a | a ∈ pin.observation.roots} = Set.range answer := by
    ext a
    simp only [roots, aligned, Set.mem_ofPred_eq, Array.mem_map, covered, true_and, Set.mem_range]
  have usable := pin.observation.usable (read.coherent meaning)
  rw [exactRoots] at usable
  rw [mem_directResults_iff, ← AddressedClosure.usable_iff_exists_closed_subset, and_iff_left usable]
  simp only [Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq, exists_eq_left']

end Hydra.Store.PublicationRefinement.Joint
