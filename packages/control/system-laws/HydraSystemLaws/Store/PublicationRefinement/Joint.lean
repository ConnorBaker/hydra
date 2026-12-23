module

public import HydraSessions.JointObservation
public import HydraStoreNixLaws.PublicationEvidence
public import HydraSystemLaws.Store.PublicationRefinement
public import HydraFoundationProof.WP
public import HydraStore.Retention
public import HydraStoreNixLaws.Retention
public import HydraStoreLaws.Execution.RetentionRelease
public import HydraStore.DestinationReader
public import HydraStoreNixLaws.ArtifactTransfer
public import HydraStore.MutablePublication
public import HydraSemantics.FencedCell
import HydraEvaluationLaws.Execution.JobPublication.Reads
import all HydraSystemLaws.Store.PublicationRefinement
import all HydraStore.DestinationReader
import all HydraStore.MutablePublication
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Core
import all HydraSystemLaws.Store.PublicationRefinement.Joint.Core

/-!
# The evidence returned by the retained destination capability

A single physical observation must account for the receiving registrations,
verified identities and all direct queries. The selection audit supplies
the exact closure without any recursive traversal assumption.
-/

namespace Hydra.Store.Retention

open PublicationEvidence PublicationRefinement Capabilities JobPublication
open Hydra.WP Std.WP
local notation "View" => DestinationObservation Artifact String

variable {context : ReadContext} {destination : String} {roots : Finset Artifact}
  {answer : CertifiedView destination Receipt Artifact String roots} {s t : World}

/-- Invert a successful joint read through its capture and audit under
the same directory lock. -/
private theorem destinationReader_result
    (ok : destinationReader.read context destination roots s = .ok (.ok answer) t) :
    let receipt := answer.view.revision
    context.registry.destination = destination ∧
    {a | a ∈ receipt.roots} = (roots : Set Artifact) ∧
    answer.view.declared = (recordedView receipt.table).references ∧
    answer.view.resolve = (recordedView receipt.table).resolve ∧
    answer.view.accepted = (recordedView receipt.table).accepted ∧
    answer.artifacts = answer.view.accepted ∧
    (∀ x ∈ receipt.table.keys, (Nix.pathName? receipt.scope.storeDir x).isSome) ∧
    ∃ lock opened held before received audited expected attachments,
      IO.FS.Handle.mk (context.registry.directory / ".lock") .append s = .ok lock opened ∧
      lock.lock true opened = .ok () held ∧
      Joint.SelectedBindings context.registry context.handles
        receipt.roots attachments expected held before ∧
      PublicationEvidence.capture context.registry.nix context.registry.client
        ⟨context.registry.destination, context.observation, context.registry.storeDir⟩
        receipt.roots (some expected) before = .ok receipt received ∧
      receipt.auditSelection context.registry.client received = .ok () audited ∧
      lock.unlock audited = .ok () t := by
  have hobs : ∃ expected receipt attachments lock opened held before received audited, ∃ same : receipt.roots.toList.toFinset = roots,
      context.registry.destination = destination ∧ ((Std.TreeMap.keys receipt.table).all fun p => (Nix.pathName? receipt.scope.storeDir p).isSome) = true ∧
      IO.FS.Handle.mk (context.registry.directory / ".lock") .append s = .ok lock opened ∧ lock.lock true opened = .ok () held ∧
      Joint.SelectedBindings context.registry context.handles receipt.roots attachments expected held before ∧
      PublicationEvidence.capture context.registry.nix context.registry.client ⟨context.registry.destination, context.observation, context.registry.storeDir⟩ receipt.roots (some expected) before = .ok receipt received ∧
      receipt.auditSelection context.registry.client received = .ok () audited ∧ lock.unlock audited = .ok () t ∧ answer = certificate receipt destination roots same := by
    apply Triple.of_ok ok; unfold destinationReader; set_option experimental.vcgen true in vcgen
    all_goals try cases (by assumption : Except.error (Capabilities.Failure.refused ReadFailure.wrongDestination) = Except.ok answer)
    cases ‹Option _›; · cases (by assumption : Except.error (Capabilities.Failure.uncertain ReadFailure.noJointBinding) = Except.ok answer)
    dsimp only [Option.getD] at *; cases ‹_ = Except.ok answer›; cases ‹_ = t›
    obtain ⟨_, _, _, _, _, received, used, expected, receipt, attachments, hmk, hlock, bindings, captured, acted, leave⟩ :=
      Joint.selected_observation ‹Retention.Registry.withSelectedObservation _ _ _ _ _ = _›
    apply Triple.of_ok acted; set_option experimental.vcgen true in vcgen
    all_goals try cases (by assumption : Except.error (Capabilities.Failure.uncertain ReadFailure.invalidAddress) = Except.ok answer)
    all_goals try cases (by assumption : Except.error (Capabilities.Failure.uncertain ReadFailure.differentRoots) = Except.ok answer)
    obtain ⟨⟩ := (by assumption : PUnit)
    have hcert : answer = certificate receipt destination roots ‹_› := by cases Except.ok.inj (by assumption : Except.ok (certificate receipt destination roots _) = Except.ok answer); rfl
    exact ⟨expected, receipt, attachments, _, _, _, _, received, _, ‹_›, ‹context.registry.destination = destination›,
      ‹_ = true›, hmk, hlock, bindings, captured, ‹Receipt.auditSelection _ _ _ = _›, ‹_ = used› ▸ leave, hcert⟩
  obtain ⟨expected, receipt, attachments, lock, opened, held, before, received, audited, same, hdest, canonical, hmk, hlock, hbind, hcap, haud, hunlock, rfl⟩ := hobs
  exact ⟨hdest, by ext a; simp [certificate, ← same], rfl, rfl, rfl, rfl, List.all_eq_true.mp canonical,
    lock, opened, held, before, received, audited, expected, attachments, hmk, hlock, hbind, hcap, haud, hunlock⟩

/-- An outgoing address is an edge of the artifact actually registered at
the source path in this physical store observation. -/
@[expose] public def outgoing (view : View) (path address : String) : Prop :=
  ∃ a, view.resolve path = some a ∧ address ∈ view.references a

/-- Interpret all the direct queries at the same receiving cut as the
verified objects and the final observed registrations. The direct calls
supply completeness of outgoing edges. -/
public theorem destinationReader_transfer
    (ok : destinationReader.read context destination roots s = .ok (.ok answer) t) :
    let receipt := answer.view.revision
    let registry := context.registry
    receipt.scope = ⟨destination, context.observation, registry.storeDir⟩ ∧
    receipt.selector = registry.client.store ∧
    ∃ u v w stdout live b audited during, ∃ lock : IO.FS.Handle,
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      Query registry.nix registry.client receipt.scope receipt.roots live v w ∧
      sameObservation receipt.table live = true ∧
      Nix.RequisiteCalls registry.client receipt.table receipt.roots.toList w b ∧
      Nix.DirectCalls registry.client receipt.table receipt.table.keys b audited during ∧
      lock.unlock audited = .ok () t ∧
      ∀ receiver : View,
        (∀ p row, live[p]? = some row → receiver.resolve p = some (row.artifact p)) →
        (∀ p ∈ receipt.table.toList.map Prod.fst, ∀ artifact,
          receiver.resolve p = some artifact → artifact ∈ receiver.accepted) →
        Nix.DirectObservation registry.client receipt.scope.storeDir (outgoing receiver) during →
        Coherent receipt.table receiver.references receiver.resolve receiver.accepted ∧
        ∀ (worker : View) (origin : Receipt),
          sameObservation receipt.table origin.table = true →
          Coherent origin.table worker.references worker.resolve worker.accepted →
          Transfer worker receiver (roots : Set Artifact) := by
  obtain ⟨dest, exactRoots, _, _, _, _, canonical, _, _, _, _, _, _, _, _, _, _, _, captured, audited, leave⟩ := destinationReader_result ok
  obtain ⟨scope, selector, _, _, _, _, _, _, live, _, _, verify, last, same⟩ := capture_calls captured
  obtain ⟨_, _, _, _, during, recursive, direct⟩ := Nix.auditSelection_calls audited; rw [← scope] at last
  refine ⟨by rw [scope, dest], selector, _, _, _, _, live, _, _, during, _, verify, last, same, recursive, direct, leave, fun receiver registered trusted faithful => ?_⟩
  have refs := direct.references faithful canonical; let receipt := answer.view.revision
  have target : Coherent receipt.table receiver.references receiver.resolve receiver.accepted := fun path row found => by
    obtain ⟨current, present, identity, _⟩ := Joint.live_row same found; have resolved := registered path current present; rw [identity] at resolved
    refine ⟨resolved, trusted path (List.mem_map.mpr ⟨(path, row), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩) _ resolved, ?_⟩
    ext address; have hmem := (refs path (Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))) address).symm
    dsimp only [receipt] at found; simpa [referencesAt, receipt, outgoing, resolved, found] using hmem
  refine ⟨target, fun worker origin matchesOrigin source => ?_⟩
  have initial : Coherent receipt.table worker.references worker.resolve worker.accepted := fun path row found => by
    obtain ⟨_, present, identity, refs⟩ := Joint.live_row matchesOrigin found
    obtain ⟨resolved, accepted, edges⟩ := source present; rw [identity] at resolved accepted edges; exact ⟨resolved, accepted, edges.trans (Set.ext refs)⟩
  rw [← exactRoots]; exact transfer_of_receipt receipt (agreesOnRows_of_sameMetadata (by simp [sameMetadata])) initial target

end Hydra.Store.Retention

namespace Hydra.Store.MutablePublication

open Hydra.Store Hydra.Store.Retention Hydra.Fencing
open Hydra.Semantics.FencedCell (Cell)
open Hydra.WP Std.WP

variable {registry : Registry} {id : Destination} {q : Update Release} {retained : Retained}
  {s t : World}

/-- The protected serving file, complete incumbent and final capture
associated with the exact rename. -/
public def Commit (registry : Registry) (id : Destination) (q : Update Release)
    (retained : Retained) (s t : World) : Prop :=
  ∃ (before : Cell (Option Release)) (live : PublicationEvidence.Receipt),
    ∃ u v w,
      IO.FS.readFile (file registry id.name) s = .ok (encode registry id before) u ∧
      q.destination = id ∧ q.epoch = before.epoch ∧ q.incumbent = before.observation ∧
      (∀ old, before.observation = some old → old.rank < q.next.rank) ∧
      PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, id.history, registry.storeDir⟩
        retained.observation.roots (some retained.original) u = .ok live v ∧
      live.roots = retained.observation.roots ∧
      IO.FS.writeFile ((file registry id.name).toString ++ ".new")
        (encode registry id ⟨before.epoch, some q.next⟩) v = .ok () w ∧
      IO.FS.rename ((file registry id.name).toString ++ ".new") (file registry id.name) w = .ok () t

private theorem read_exact {state : Cell (Option Release)}
    (ok : readLocked registry id s = .ok state t) :
    IO.FS.readFile (file registry id.name) s = .ok (encode registry id state) t := by
  apply Triple.of_ok ok; unfold readLocked; set_option experimental.vcgen true in vcgen; simp_all [beq_iff_eq]

private theorem commit_exact (ok : commit registry id q retained s = .ok () t) :
    Commit registry id q retained s t := by
  apply Triple.of_ok ok; unfold commit writeRecord; set_option experimental.vcgen true in vcgen; simp_all
  have gate : q.accept id Release.rank _ := ‹_›; obtain ⟨destination, epoch, incumbent, newer⟩ := (Update.accept_iff ..).mp gate
  have hcap := ‹PublicationEvidence.capture _ _ _ _ _ _ = _›
  refine ⟨_, _, _, _, _, read_exact ‹readLocked _ _ _ = _›, destination, epoch, incumbent, newer,
    hcap, (PublicationEvidence.capture_result hcap).2.2, ?_, ‹IO.FS.rename _ _ _ = _›⟩
  rw [← (Update.committed gate).1]; exact ‹IO.FS.writeFile _ _ _ = _›

/-- A successful reply identifies both the immutable pin and the ordered
commit inside the protected interval. No precheck outside this interval
can authorize the rename. -/
public theorem published (ok : publish registry id q retained s = .ok () t) :
    q.next = releaseOf q.next.rank retained ∧ q.next.reference.toUTF8 = retained.handle.reference ∧ q.next.roots ≠ #[] ∧
    GuardedBy registry retained.handle.key retained (Commit registry id q retained) s t := by
  unfold publish at ok; dsimp +zetaHave only at ok; split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
  obtain ⟨_, guard⟩ := Registry.withRetained_guarded ok
  have valid : q.next = releaseOf q.next.rank retained ∧ q.next.reference.toUTF8 = retained.handle.reference ∧ q.next.roots ≠ #[] := by assumption
  exact ⟨valid.1, valid.2.1, valid.2.2, GuardedBy.map guard fun _ _ => commit_exact⟩

open PublicationEvidence

/-- Observe canonical bytes during a successful locked read. The result
contains no claim that the release is still protected. -/
public def Observed (registry : Registry) (id : Destination) (raw : String) (s t : World) : Prop :=
  ∃ lock u v w,
    IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock u ∧
    lock.lock true u = .ok () v ∧ IO.FS.readFile (file registry id.name) v = .ok raw w ∧
    lock.unlock w = .ok () t

/-- A successful adapter read returns the head represented by the
canonical record read under this registry's lock. -/
public theorem observed {head : Cell (Option Release)}
    (ok : read registry id s = .ok head t) :
    Observed registry id (encode registry id head) s t := by
  apply Triple.of_ok ok; unfold read Registry.withLock; rw [IO.FS.withFile_eq]
  set_option experimental.vcgen true in vcgen
  cases ‹_ = head›; cases ‹_ = t›; cases ‹PUnit›; exact ⟨_, _, _, _, ‹_›, ‹_›, read_exact ‹_›, ‹_›⟩

/-- The installation effect ends at rename, even if unlock or delivery
of the acknowledgement subsequently fails. -/
public def Installed (registry : Registry) (id : Destination) (epoch : Nat)
    (before : Cell (Option Release)) (s t : World) : Prop :=
  ∃ u v, IO.FS.readFile (file registry id.name) s = .ok (encode registry id before) u ∧
    IO.FS.writeFile ((file registry id.name).toString ++ ".new")
      (encode registry id (before.install epoch)) u = .ok () v ∧
    IO.FS.rename ((file registry id.name).toString ++ ".new") (file registry id.name) v = .ok () t

/-- Invert an actual installation, including its lock and staged write. -/
public theorem installed {epoch : Nat} (ok : install registry id epoch s = .ok () t) :
    ∃ lock u v w before,
      IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock u ∧
      lock.lock true u = .ok () v ∧ Installed registry id epoch before v w ∧
      lock.unlock w = .ok () t := by
  apply Triple.of_ok ok; unfold install writeRecord Registry.withLock; rw [IO.FS.withFile_eq]
  set_option experimental.vcgen true in vcgen
  cases ‹_ = t›; cases ‹PUnit›; cases ‹PUnit›; exact ⟨_, _, _, _, _, ‹_›, ‹_›, ⟨_, _, read_exact ‹_›, ‹_›, ‹_›⟩, ‹_›⟩

/-- One protected name's file at consecutive rename points. Capture
the effect even when no reply was delivered. The caller must establish
that the rename installed the bytes staged here and that its input was
the previous head, without intervening writers or rollback. -/
public inductive Renamed (registry : Registry) (id : Destination) : String → String → Prop where
  /-- The endpoint of the installation body extracted by `installed`. -/
  | installation {epoch : Nat} {before : Cell (Option Release)} {s t : World} (effect : Installed registry id epoch before s t) :
      Renamed registry id (encode registry id before) (encode registry id (before.install epoch))
  /-- The endpoint of the publication body extracted by `published`. -/
  | publication {q : Update Release} {retained : Retained} {s t : World} (effect : Commit registry id q retained s t) :
      Renamed registry id (encode registry id ⟨q.epoch, q.incumbent⟩)
        (encode registry id ⟨q.epoch, some q.next⟩)

/-- Epoch can advance without changing a release. An occupied head stays
occupied, retaining the entire value unless the rank strictly increases. -/
public def Ordered (before after : Cell (Option Release)) : Prop :=
  before.epoch ≤ after.epoch ∧ ∀ old, before.observation = some old →
    ∃ next, after.observation = some next ∧ (old = next ∨ old.rank < next.rank)

private theorem ordered_trans {a b c} (ab : Ordered a b) (bc : Ordered b c) : Ordered a c := by
  refine ⟨ab.1.trans bc.1, fun old present => ?_⟩; obtain ⟨mid, visible, left⟩ := ab.2 old present; obtain ⟨next, final, right⟩ := bc.2 mid visible
  refine ⟨next, final, ?_⟩; rcases left with rfl | less; exact right; rcases right with rfl | more; exact .inr less; exact .inr (less.trans more)

/-- At a publication rename, the compared incumbent and epoch are
exactly those encoded in the serving file that the publisher read. -/
public theorem Commit.compared (effect : Commit registry id q retained s t) :
    (∃ u, IO.FS.readFile (file registry id.name) s =
      .ok (encode registry id ⟨q.epoch, q.incumbent⟩) u) ∧
    ∀ old, q.incumbent = some old → old.rank < q.next.rank := by
  obtain ⟨⟨epoch, visible⟩, _, u, _, _, got, _, same, incumbent, later, _⟩ := effect
  exact ⟨⟨u, by rw [same, incumbent]; exact got⟩, by rw [incumbent]; exact later⟩

private theorem reached (faithful : Function.Injective (encode registry id))
    {before : Cell (Option Release)} {raw}
    (steps : Relation.ReflTransGen (Renamed registry id) (encode registry id before) raw) :
    ∃ after, raw = encode registry id after ∧ Ordered before after := by
  induction steps with
  | refl => exact ⟨before, rfl, le_rfl, fun old present => ⟨old, present, .inl rfl⟩⟩
  | tail _ edge ih =>
    obtain ⟨prior, same, previous⟩ := ih
    cases edge with
    | installation _ =>
      obtain rfl := faithful same
      exact ⟨_, rfl, ordered_trans previous (by rw [Cell.install_eq]; exact ⟨Nat.le_max_left .., fun old present => ⟨old, present, .inl rfl⟩⟩)⟩
    | publication effect =>
      obtain rfl := faithful same
      exact ⟨_, rfl, ordered_trans previous ⟨le_rfl, fun old present => ⟨_, rfl, .inr (effect.compared.2 old present)⟩⟩⟩

/-- At a later publication rename on the same history, the installed
epoch still fences older writers. A previously visible release must be
strictly outranked, even after intervening installations or publications. -/
public theorem Installed.fences {epoch : Nat} {before : Cell (Option Release)} {u v : World}
    (installation : Installed registry id epoch before s t)
    (publication : Commit registry id q retained u v)
    (faithful : Function.Injective (encode registry id))
    (between : Relation.ReflTransGen (Renamed registry id)
      (encode registry id (before.install epoch)) (encode registry id ⟨q.epoch, q.incumbent⟩)) :
    epoch ≤ q.epoch ∧ ∀ old, before.observation = some old → old.rank < q.next.rank := by
  obtain ⟨_, same, order⟩ := reached faithful (Relation.ReflTransGen.head (Renamed.installation installation) between); obtain rfl := faithful same
  obtain ⟨_, last, since⟩ := reached faithful between; obtain rfl := faithful last; rw [Cell.install_eq] at since
  refine ⟨(Nat.le_max_right ..).trans since.1, fun old visible => ?_⟩
  obtain ⟨mid, present, prior⟩ := order.2 old visible; have next := publication.compared.2 mid present
  rcases prior with rfl | less; exact next; exact less.trans next

/-- The two operations on a provisioned name. Creation starts a new history. -/
public inductive Change where
  /-- Advance the fence without changing the visible release. -/
  | install (epoch : Nat)
  /-- Replace the incumbent with the release selected from one retained binding. -/
  | publish (update : Update Release) (retained : Retained)

private def lockedBody (registry : Registry) (id : Destination) : Change → IO Unit
  | .install epoch => do
    let current ← readLocked registry id
    writeRecord (file registry id.name) (encode registry id (current.install epoch))
  | .publish q retained => do
    let key := retained.handle.key
    let some binding ← readForHandle registry retained.handle
      | throw (IO.userError "missing exact retention binding")
    if ← released registry key then throw (IO.userError "retention key has been released")
    unless (← binding.roots) == retained.observation.roots &&
        sameMetadata binding.table retained.original && (← rootsRegistered registry binding) do
      throw (IO.userError "retention is no longer active for this closure")
    commit registry id q retained

/-- Factor out the finalizer so that a successful body can be studied
independently of unlock. The two identities below check this against the
actual adapter definitions. -/
public def Change.runWith (change : Change) (registry : Registry) (id : Destination)
    (finish : IO.FS.Handle → IO Unit → IO Unit) : IO Unit :=
  let run := IO.FS.withFile (registry.directory / ".lock") .append fun lock => do
    lock.lock
    finish lock (lockedBody registry id change)
  match change with
  | .install _ => run
  | .publish q retained => do
    unless q.next = releaseOf q.next.rank retained ∧
        q.next.reference.toUTF8 = retained.handle.reference ∧ q.next.roots ≠ #[] do
      throw (IO.userError "publication differs from the selected retained release")
    registry.checkHandle retained.handle
    -- The adapter passes the handle’s own key to the generic handoff guard.
    unless retained.handle.key == retained.handle.key do throw (IO.userError "retention operation changed")
    run

/-- The installation uses the factored body with an unconditional unlock finalizer. -/
public theorem install_run (registry : Registry) (id : Destination) (epoch : Nat) :
    install registry id epoch =
      (Change.install epoch).runWith registry id (fun lock body => tryFinally body lock.unlock) := by
  rfl

/-- The publication uses the factored body with an unconditional unlock finalizer. -/
public theorem publish_run (registry : Registry) (id : Destination) (q : Update Release)
    (retained : Retained) :
    publish registry id q retained =
      (Change.publish q retained).runWith registry id (fun lock body => tryFinally body lock.unlock) := by
  rfl

/-- A prefix of the call ending at the effect. The raw IO tokens locate
the calls in the program. The authoritative file and store observations
must be supplied by the deployment for this occurrence. -/
public def Change.Occurs (change : Change) (registry : Registry) (id : Destination)
    (s t : World) : Prop :=
  change.runWith registry id (fun _ body => body) s = .ok () t

/-- Every positive local return includes a completed prefix, ending
before the successful unlock. A recipient need never see that return. -/
public theorem Change.replied {change : Change}
    (ok : change.runWith registry id (fun lock body => tryFinally body lock.unlock) s = .ok () t) :
    ∃ a, change.Occurs registry id s a ∧ ∃ lock : IO.FS.Handle, lock.unlock a = .ok () t := by
  apply Triple.of_ok ok; unfold runWith; rw [Hydra.WP.IO.FS.withFile_eq]; cases change <;> set_option experimental.vcgen true in (vcgen; simp_all only [beq_iff_eq])
  · refine ⟨_, ?_, _, ‹IO.FS.Handle.unlock _ _ = _›⟩; unfold Occurs runWith; rw [Hydra.WP.IO.FS.withFile_eq]
    exact (EIO.bind_of_ok _ ‹IO.FS.Handle.mk _ _ _ = _›).trans <| (EIO.bind_of_ok _ ‹IO.FS.Handle.lock _ _ _ = _›).trans ‹lockedBody _ _ _ _ = _›
  · refine ⟨_, ?_, _, ‹IO.FS.Handle.unlock _ _ = _›⟩; unfold Occurs runWith; rw [Hydra.WP.IO.FS.withFile_eq]; dsimp only
    rw [ite_eq_left (by simpa using ‹Update.next _ = _ ∧ _›), EIO.bind_of_ok _ ‹Registry.checkHandle _ _ _ = _›, ite_eq_left (by simp)]
    exact (EIO.bind_of_ok _ ‹IO.FS.Handle.mk _ _ _ = _›).trans <| (EIO.bind_of_ok _ ‹IO.FS.Handle.lock _ _ _ = _›).trans ‹lockedBody _ _ _ _ = _›

open PublicationRefinement JobPublication
local notation "View" => DestinationObservation Artifact String

/-- Interpret the final metadata read and verification in one view.
Preserving coverage and each protected registration and reference set
to the rename leaves acceptance there as the exact transfer condition. -/
public theorem Commit.at_rename (effect : Commit registry id q retained s t) :
    ∃ (live : PublicationEvidence.Receipt) (rows : Table), ∃ a b c d stdout,
      live.roots = retained.observation.roots ∧ live.table.toList = retained.original.toList ∧
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (live.table.toList.map Prod.fst) ++ "\n")) stdout a b ∧
      Query registry.nix registry.client ⟨registry.destination, id.history, registry.storeDir⟩ retained.observation.roots rows b c ∧
      IO.FS.writeFile ((file registry id.name).toString ++ ".new") (encode registry id ⟨q.epoch, some q.next⟩) c = .ok () d ∧
      IO.FS.rename ((file registry id.name).toString ++ ".new") (file registry id.name) d = .ok () t ∧
      ∀ (checked visible : View) active,
        (∀ path row, rows[path]? = some row → checked.resolve path = some (row.artifact path) ∧ checked.references (row.artifact path) = {p | p ∈ row.references}) →
        (∀ path ∈ live.table.toList.map Prod.fst, ∀ artifact, checked.resolve path = some artifact → artifact ∈ checked.accepted) →
        Joint.Protected {a | a ∈ retained.observation.roots} active checked visible →
        Joint.Present live visible ∧
        (AddressedClosure.usable visible.references visible.resolve visible.accepted {a | a ∈ retained.observation.roots} ↔ Joint.required live ⊆ visible.accepted) ∧
        (JobPublication.Transfer (recordedView live.table) visible {a | a ∈ retained.observation.roots} ↔ Joint.required live ⊆ visible.accepted) := by
  obtain ⟨before, live, _, _, _, _, _, epoch, _, _, captured, roots, staged, renamed⟩ := effect
  obtain ⟨_, _, _, original, a, b, stdout, _, rows, _, _, verify, last, same⟩ := capture_calls captured
  refine ⟨live, rows, a, b, _, _, stdout, roots, original _ rfl, verify, last, by rw [epoch]; exact staged, renamed,
    fun checked visible active registration trusted protection => ?_⟩
  have start := (Joint.present_of_coherent (receipt := live) (view := checked) (Joint.verified_rows same registration trusted)).1
  rw [← roots] at protection ⊢; have present := start.next protection
  exact ⟨present, ⟨Joint.required_of_usable present rfl, fun acc => (present.transfer_iff.mpr acc).exact.1⟩, present.transfer_iff⟩

/-- Those checks made under the registry lock before running the final
comparison, capture and write. This ends at rename, before unlock. -/
public def Held (registry : Registry) (id : Destination) (q : Update Release) (retained : Retained) (s t : World) : Prop :=
  ∃ start lock u v w x y z binding,
    registry.checkHandle retained.handle s = .ok () start ∧ IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧ readBinding registry retained.handle.key v = .ok (some binding) w ∧ binding.handle = retained.handle ∧
    released registry retained.handle.key w = .ok false x ∧ binding.roots x = .ok retained.observation.roots y ∧
    sameMetadata binding.table retained.original = true ∧ rootsRegistered registry binding y = .ok true z ∧ Commit registry id q retained z t

/-- A single local transition, indexed by its call and exact prefix. -/
@[expose] public def Change.Effect (change : Change) (registry : Registry) (id : Destination) (s t : World) (before after : Cell (Option Release)) : Prop :=
  match change with
  | .install epoch =>
    after = before.install epoch ∧ ∃ lock u v,
      IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock u ∧ lock.lock true u = .ok () v ∧ Installed registry id epoch before v t
  | .publish q retained =>
    before = ⟨q.epoch, q.incumbent⟩ ∧ q.accept id Release.rank before ∧ after = q.apply id Release.rank before ∧
    q.next = releaseOf q.next.rank retained ∧ q.next.reference.toUTF8 = retained.handle.reference ∧ q.next.roots ≠ #[] ∧ Held registry id q retained s t

/-- Both operations contribute an ordered edge on the protected file.
For publication the guard and the commit concern the same lock interval,
even when its unlock or the caller's reply subsequently fails. -/
public theorem Change.Occurs.refines {change : Change} (event : change.Occurs registry id s t) :
    ∃ before after, change.Effect registry id s t before after ∧
      Renamed registry id (encode registry id before) (encode registry id after) ∧
      Ordered before after := by
  apply Triple.of_ok event; unfold runWith lockedBody; rw [Hydra.WP.IO.FS.withFile_eq]
  cases change with
  | install epoch =>
    unfold writeRecord; set_option experimental.vcgen true in vcgen; simp_all
    have installed : Installed registry id epoch _ _ t := ⟨_, _, read_exact ‹readLocked _ _ _ = _›, ‹IO.FS.writeFile _ _ _ = _›, ‹IO.FS.rename _ _ _ = _›⟩
    refine ⟨_, _, ⟨rfl, _, _, _, ‹IO.FS.Handle.mk _ _ _ = _›, ‹IO.FS.Handle.lock _ _ _ = _›, installed⟩, .installation installed, ?_⟩
    rw [Cell.install_eq]; exact ⟨Nat.le_max_left .., fun old present => ⟨old, present, .inl rfl⟩⟩
  | publish q retained =>
    unfold readForHandle; set_option experimental.vcgen true in vcgen; simp_all [Bool.and_eq_true, beq_iff_eq]
    cases ‹PUnit›; obtain ⟨valid1, valid2, valid3⟩ := ‹q.next = releaseOf q.next.rank retained ∧ _›
    obtain ⟨⟨_, table⟩, _⟩ := ‹(_ = retained.observation.roots ∧ _) ∧ _›
    have effect := commit_exact ‹commit _ _ _ _ _ = _›; have rank := effect.compared.2; have ⟨_, _, _, _, _, _, dest, _⟩ := effect
    have gate : q.accept id Release.rank ⟨q.epoch, q.incumbent⟩ := (Update.accept_iff ..).mpr ⟨dest, rfl, rfl, rank⟩
    refine ⟨⟨q.epoch, q.incumbent⟩, ⟨q.epoch, some q.next⟩, ⟨rfl, gate, (Update.committed gate).1.symm, valid1, valid2, by simpa using valid3,
      _, _, _, _, _, _, _, _, _, ‹Registry.checkHandle _ _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›, ‹IO.FS.Handle.lock _ _ _ = _›, ‹readBinding _ _ _ = _›,
      (fun {b : Binding} {o : Option Binding} (h : o = some b ∧ b.handle = retained.handle) => h.2) (by assumption),
      ‹released _ _ _ = _›, ‹Binding.roots _ _ = _›, table, ‹rootsRegistered _ _ _ = _›, effect⟩, .publication effect, le_rfl, fun old present => ⟨_, rfl, .inr (rank old present)⟩⟩

end Hydra.Store.MutablePublication

namespace Hydra.Fencing

open Hydra.Semantics.FencedCell (Cell)

/-- No delayed update can lower the release. A changed incumbent or a
superseded epoch leaves the whole state unchanged. -/
public theorem Update.delayed {Value : Type*} [DecidableEq Value]
    (q : Update Value) (atName : Destination) (rank : Value → Nat)
    (before after : Cell (Option Value)) (steps : Relation.ReflTransGen Cell.Step before after)
    (old : Value) (visible : after.observation = some old) :
    q.apply atName rank after = after ∨
      (q.epoch ≥ before.epoch ∧ q.incumbent = some old ∧ rank old < rank q.next ∧
        q.apply atName rank after = ⟨after.epoch, some q.next⟩) := by
  by_cases ok : q.accept atName rank after
  · obtain ⟨_, epoch, incumbent, newer⟩ := (accept_iff ..).mp ok
    exact .inr ⟨epoch.symm ▸ Cell.epoch_le_of_steps steps, incumbent.trans visible, newer old visible, (committed ok).1⟩
  exact .inl (by simp [apply, ok])

end Hydra.Fencing

namespace Hydra.Store.PublicationRefinement.Joint

open PublicationEvidence Retention JobPublication Availability
open Hydra.WP

/-- Joint refinement of the Nix artifact store adapter: under faithful
direct-reference observations, accepted verified paths, and coherent origin
at the initial cut, a successful retained destination read certifies exact
root transfer; with per-transition root protection across cuts `0 .. last`,
the recorded closure stays present at every cut and the interval promise
holds if and only if no reachable artifact loses acceptance. -/
public theorem nix_store_refinement
    {context : ReadContext} {destination : String} {roots : Finset Artifact}
    {answer : Capabilities.CertifiedView destination Receipt Artifact String roots}
    {s t : World}
    (ok : destinationReader.read context destination roots s = .ok (.ok answer) t)
    {views : String → Nat → DestinationObservation Artifact String}
    {last : Nat} {active : Nat → Set Artifact}
    (protect : let atCut := views destination
      ∀ i < last, Protected {a | a ∈ answer.view.revision.roots} (active i) (atCut i) (atCut (i + 1)))
    {worker : DestinationObservation Artifact String} {origin : Receipt}
    (originMatch : sameObservation answer.view.revision.table origin.table = true)
    (source : Coherent origin.table worker.references worker.resolve worker.accepted) :
    let receipt := answer.view.revision
    let registry := context.registry
    receipt.scope = ⟨destination, context.observation, registry.storeDir⟩ ∧
    receipt.selector = registry.client.store ∧
    ∃ u v w stdout live b audited during, ∃ lock : IO.FS.Handle,
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      PublicationEvidence.Query registry.nix registry.client receipt.scope receipt.roots live v w ∧
      sameObservation receipt.table live = true ∧
      Nix.RequisiteCalls registry.client receipt.table receipt.roots.toList w b ∧
      Nix.DirectCalls registry.client receipt.table receipt.table.keys b audited during ∧
      lock.unlock audited = .ok () t ∧
      ((∀ p row, live[p]? = some row → (views destination 0).resolve p = some (row.artifact p)) →
       (∀ p ∈ receipt.table.toList.map Prod.fst, ∀ artifact,
         (views destination 0).resolve p = some artifact → artifact ∈ (views destination 0).accepted) →
       Nix.DirectObservation registry.client receipt.scope.storeDir
         (Retention.outgoing (views destination 0)) during →
       Transfer worker (views destination 0) (roots : Set Artifact) ∧
       (∀ i ≤ last, Present receipt (views destination i)) ∧
       ((promise receipt last).kept (fun dest i => (views dest i).resolved) ↔
         ∀ i < last, ∀ a ∈ required receipt,
           a ∈ (views destination i).accepted → a ∈ (views destination (i + 1)).accepted)) := by
  intro receipt registry
  obtain ⟨scope, selector, u, v, w, stdout, live, b, audited, during, lock,
    verify, lastQuery, sameLive, recursive, direct, unlocked, interpret⟩ :=
    destinationReader_transfer ok
  have destEq : receipt.scope.destination = destination := congrArg Scope.destination scope
  refine ⟨scope, selector, u, v, w, stdout, live, b, audited, during, lock,
    verify, lastQuery, sameLive, recursive, direct, unlocked,
    fun registered trusted faithful => ?_⟩
  obtain ⟨coh, xfer⟩ := interpret (views destination 0) registered trusted faithful
  have transfer0 := xfer worker origin originMatch source
  have protect' : ∀ i < last,
      Protected {a | a ∈ receipt.roots} (active i)
        (views receipt.scope.destination i) (views receipt.scope.destination (i + 1)) := by
    simpa only [destEq] using protect
  have coh' : Coherent receipt.table (views receipt.scope.destination 0).references
      (views receipt.scope.destination 0).resolve (views receipt.scope.destination 0).accepted := by
    simpa only [destEq] using coh
  obtain ⟨presentAll, keptIff⟩ := kept_iff (receipt := receipt) views last active coh' protect'
  exact ⟨transfer0, by simpa only [destEq] using presentAll, by simpa only [destEq] using keptIff⟩

end Hydra.Store.PublicationRefinement.Joint
