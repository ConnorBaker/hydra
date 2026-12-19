module

public import HydraStore.MutablePublication
public import HydraSystemLaws.Store.NamedReceipt.Guard
public import HydraStoreNixLaws.PublicationEvidence.Capture
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Interval
import all HydraStore.MutablePublication
import all HydraStore.Retention
import HydraStoreNixLaws.Retention
import all HydraSystemLaws.Store.NamedReceipt.Guard
import HydraFoundationProof.WP

namespace Hydra.Store.MutablePublication

open Hydra.Store Hydra.Store.Retention Hydra.Fencing
open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : World}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : World}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {b : α} {s t : World}
    (h : IO.ofExcept x s = .ok b t) : x = .ok b ∧ s = t := by
  cases hx : x with
  | error =>
    exfalso
    apply Triple.of_ok h
    rw [hx]
    set_option experimental.vcgen true in vcgen
    contradiction
  | ok a =>
    refine ⟨congrArg Except.ok (by
      apply Triple.of_ok h
      rw [hx]
      set_option experimental.vcgen true in vcgen
      simp_all), by
      apply Triple.of_ok h
      rw [hx]
      set_option experimental.vcgen true in vcgen
      simp_all⟩

private theorem finally_ok {α : Type} {x : IO α} {cleanup : IO Unit} {a : α} {s t : World}
    (ok : tryFinally x cleanup s = .ok a t) : ∃ u, x s = .ok a u ∧ cleanup u = .ok () t := by
  apply Triple.of_ok ok
  set_option experimental.vcgen true in vcgen
  subst_vars
  exact ⟨_, by assumption, by assumption⟩

variable {registry : Registry} {id : Destination} {q : Update Release} {retained : Retained}
  {s t : World}

/-- The protected serving file, complete incumbent and final capture
associated with the exact rename. -/
public def Commit (registry : Registry) (id : Destination) (q : Update Release)
    (retained : Retained) (s t : World) : Prop :=
  ∃ (before : State (Option Release)) (live : PublicationEvidence.Receipt),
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

private theorem read_exact {state : State (Option Release)}
    (ok : readLocked registry id s = .ok state t) :
    IO.FS.readFile (file registry id.name) s = .ok (encode registry id state) t := by
  unfold readLocked at ok
  dsimp +zetaHave only at ok
  split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok; exact (eio_throw_ok bad).elim
  obtain ⟨raw, _, read, ok⟩ := eio_bind_ok ok
  obtain ⟨saved, _, decoded, ok⟩ := eio_bind_ok ok
  split at ok
  · obtain ⟨rfl, rfl⟩ := eio_pure_ok ok
    have same : (encode registry id ⟨saved.epoch, saved.visible⟩ == raw) = true := by assumption
    rw [eq_of_beq same]
    cases h : Lean.Json.parse raw >>= Lean.fromJson? (α := Record) <;> rw [h] at decoded
    · cases (io_ofExcept_ok decoded).1
    · obtain ⟨_, rfl⟩ := io_ofExcept_ok decoded
      exact read
  · obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok; exact (eio_throw_ok bad).elim

private theorem commit_exact (ok : commit registry id q retained s = .ok () t) :
    Commit registry id q retained s t := by
  unfold commit at ok
  obtain ⟨before, _, read, rest⟩ := eio_bind_ok ok
  dsimp +zetaHave only at rest
  split at rest
  case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok rest; exact (eio_throw_ok bad).elim
  have gate : q.accept id Release.rank before := by assumption
  obtain ⟨destination, epoch, incumbent, newer⟩ := (Update.accept_iff ..).mp gate
  rw [(Update.committed gate).1] at rest
  obtain ⟨_, _, checked, written⟩ := eio_bind_ok rest
  obtain ⟨live, _, observed, done⟩ := eio_bind_ok checked
  obtain ⟨_, rfl⟩ := eio_pure_ok done
  unfold writeRecord at written
  obtain ⟨_, _, staged, renamed⟩ := eio_bind_ok written
  exact ⟨before, live, _, _, _, read_exact read, destination, epoch, incumbent, newer,
    observed, (PublicationEvidence.capture_result observed).2.2, staged, renamed⟩

/-- A successful reply identifies both the immutable pin and the ordered
commit inside the protected interval. No precheck outside this interval
can authorize the rename. -/
public theorem published (ok : publish registry id q retained s = .ok () t) :
    q.next = releaseOf q.next.rank retained ∧
    q.next.reference.toUTF8 = retained.handle.reference ∧ q.next.roots ≠ #[] ∧
    GuardedBy registry retained.handle.key retained (Commit registry id q retained) s t := by
  unfold publish at ok
  dsimp +zetaHave only at ok
  split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok; exact (eio_throw_ok bad).elim
  obtain ⟨_, lock, start, u, v, w, x, y, z, a, binding, handle, opened, enter, bound,
    identity, active, roots, table, registered, handoff, leave⟩ := Registry.withRetained_guarded ok
  have valid : q.next = releaseOf q.next.rank retained ∧
      q.next.reference.toUTF8 = retained.handle.reference ∧ q.next.roots ≠ #[] := by assumption
  exact ⟨valid.1, valid.2.1, valid.2.2, lock, start, u, v, w, x, y, z, a, binding, handle,
    opened, enter, bound, identity, active, roots, table, registered, commit_exact handoff, leave⟩

open PublicationEvidence

/-- Interpret the last capture at the instant of the rename. The deployment
must preserve the captured resolutions, references and trust until then.
No later availability follows from this pointwise premise. -/
public theorem Commit.usable_at_rename (ok : Commit registry id q retained s t) :
    ∃ (live : PublicationEvidence.Receipt) (u v w : World),
      PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, id.history, registry.storeDir⟩
        retained.observation.roots (some retained.original) u = .ok live v ∧
      IO.FS.writeFile ((file registry id.name).toString ++ ".new")
        (encode registry id ⟨q.epoch, some q.next⟩) v = .ok () w ∧
      IO.FS.rename ((file registry id.name).toString ++ ".new") (file registry id.name) w = .ok () t ∧
      ∀ declared resolution accepted, Coherent live.table declared resolution accepted →
        AddressedClosure.usable declared resolution accepted
          {root | root ∈ retained.observation.roots} := by
  obtain ⟨before, live, _, _, _, _, _, epoch, _, _, captured, roots, staged, renamed⟩ := ok
  refine ⟨live, _, _, _, captured, by rw [epoch]; exact staged, renamed, ?_⟩
  intro declared resolution accepted coherent
  rw [← roots]
  exact live.usable coherent

/-- Observe canonical bytes during a successful locked read. The result
contains no claim that the release is still protected. -/
public def Observed (registry : Registry) (id : Destination) (raw : String) (s t : World) : Prop :=
  ∃ lock u v w,
    IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock u ∧
    lock.lock true u = .ok () v ∧ IO.FS.readFile (file registry id.name) v = .ok raw w ∧
    lock.unlock w = .ok () t

/-- A successful adapter read returns the head represented by the
canonical record read under this registry's lock. -/
public theorem observed {head : State (Option Release)}
    (ok : read registry id s = .ok head t) :
    Observed registry id (encode registry id head) s t := by
  obtain ⟨lock, u, v, w, opened, enter, body, leave⟩ := lock_ok ok
  exact ⟨lock, u, v, w, opened, enter, read_exact body, leave⟩

/-- The installation effect ends at rename, even if unlock or delivery
of the acknowledgement subsequently fails. -/
public def Installed (registry : Registry) (id : Destination) (epoch : Nat)
    (before : State (Option Release)) (s t : World) : Prop :=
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
  unfold install at ok
  obtain ⟨lock, u, v, w, opened, enter, body, leave⟩ := lock_ok ok
  obtain ⟨before, x, got, write⟩ := eio_bind_ok body
  unfold writeRecord at write
  obtain ⟨_, y, staged, renamed⟩ := eio_bind_ok write
  exact ⟨lock, u, v, w, before, opened, enter, ⟨x, y, read_exact got, staged, renamed⟩, leave⟩

/-- One protected name's file at consecutive rename points. Capture
the effect even when no reply was delivered. The caller must establish
that the rename installed the bytes staged here and that its input was
the previous head, without intervening writers or rollback. -/
public inductive Renamed (registry : Registry) (id : Destination) : String → String → Prop where
  /-- The endpoint of the installation body extracted by `installed`. -/
  | installation {epoch : Nat} {before : State (Option Release)} {s t : World} (effect : Installed registry id epoch before s t) :
      Renamed registry id (encode registry id before) (encode registry id (before.install epoch))
  /-- The endpoint of the publication body extracted by `published`. -/
  | publication {q : Update Release} {retained : Retained} {s t : World} (effect : Commit registry id q retained s t) :
      Renamed registry id (encode registry id ⟨q.epoch, q.incumbent⟩)
        (encode registry id ⟨q.epoch, some q.next⟩)

/-- Epoch can advance without changing a release. An occupied head stays
occupied, retaining the entire value unless the rank strictly increases. -/
public def Ordered (before after : State (Option Release)) : Prop :=
  before.epoch ≤ after.epoch ∧ ∀ old, before.observation = some old →
    ∃ next, after.observation = some next ∧ (old = next ∨ old.rank < next.rank)

private theorem ordered_trans {a b c} (ab : Ordered a b) (bc : Ordered b c) : Ordered a c := by
  refine ⟨ab.1.trans bc.1, ?_⟩
  intro old present
  obtain ⟨mid, visible, left⟩ := ab.2 old present
  obtain ⟨next, final, right⟩ := bc.2 mid visible
  refine ⟨next, final, ?_⟩
  rcases left with rfl | less
  · exact right
  rcases right with rfl | more
  · exact .inr less
  exact .inr (less.trans more)

/-- At a publication rename, the compared incumbent and epoch are
exactly those encoded in the serving file that the publisher read. -/
public theorem Commit.compared (effect : Commit registry id q retained s t) :
    (∃ u, IO.FS.readFile (file registry id.name) s =
      .ok (encode registry id ⟨q.epoch, q.incumbent⟩) u) ∧
    ∀ old, q.incumbent = some old → old.rank < q.next.rank := by
  obtain ⟨⟨epoch, visible⟩, _, u, _, _, got, _, same, incumbent, later, _⟩ := effect
  exact ⟨⟨u, by rw [same, incumbent]; exact got⟩, by rw [incumbent]; exact later⟩

private theorem reached (faithful : Function.Injective (encode registry id))
    {before : State (Option Release)} {raw}
    (steps : Relation.ReflTransGen (Renamed registry id) (encode registry id before) raw) :
    ∃ after, raw = encode registry id after ∧ Ordered before after := by
  induction steps with
  | refl => exact ⟨before, rfl, le_rfl, fun old present => ⟨old, present, .inl rfl⟩⟩
  | tail _ edge ih =>
    obtain ⟨prior, same, previous⟩ := ih
    cases edge with
    | installation effect =>
      obtain rfl := faithful same
      refine ⟨_, rfl, ordered_trans previous ?_⟩
      rw [State.install_eq]
      exact ⟨Nat.le_max_left .., fun old present => ⟨old, present, .inl rfl⟩⟩
    | publication effect =>
      obtain rfl := faithful same
      exact ⟨_, rfl, ordered_trans previous
        ⟨le_rfl, fun old present => ⟨_, rfl, .inr (effect.compared.2 old present)⟩⟩⟩

/-- At a later publication rename on the same history, the installed
epoch still fences older writers. A previously visible release must be
strictly outranked, even after intervening installations or publications. -/
public theorem Installed.fences {epoch : Nat} {before : State (Option Release)} {u v : World}
    (installation : Installed registry id epoch before s t)
    (publication : Commit registry id q retained u v)
    (faithful : Function.Injective (encode registry id))
    (between : Relation.ReflTransGen (Renamed registry id)
      (encode registry id (before.install epoch)) (encode registry id ⟨q.epoch, q.incumbent⟩)) :
    epoch ≤ q.epoch ∧ ∀ old, before.observation = some old → old.rank < q.next.rank := by
  have path := Relation.ReflTransGen.head (Renamed.installation installation) between
  obtain ⟨_, same, order⟩ := reached faithful path
  obtain rfl := faithful same
  obtain ⟨_, last, since⟩ := reached faithful between
  obtain rfl := faithful last
  rw [State.install_eq] at since
  refine ⟨(Nat.le_max_right ..).trans since.1, ?_⟩
  intro old visible
  obtain ⟨mid, present, prior⟩ := order.2 old visible
  have next := publication.compared.2 mid present
  rcases prior with rfl | less
  · exact next
  exact less.trans next

/-- Relate two actual successful reads. Assume unambiguous encoding
and reachability by the file effects between their two locked
observations. No inference about the bytes at the store follows. -/
public theorem ordered_reads {before after : State (Option Release)} {u v : World}
    (first : read registry id s = .ok before t) (last : read registry id u = .ok after v)
    (faithful : Function.Injective (encode registry id))
    (serialized : ∀ x y, Observed registry id x s t → Observed registry id y u v →
      Relation.ReflTransGen (Renamed registry id) x y) : Ordered before after := by
  obtain ⟨head, same, order⟩ := reached faithful
    (serialized _ _ (observed first) (observed last))
  exact faithful same ▸ order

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
  unfold Occurs runWith
  unfold runWith at ok
  cases change
  case publish =>
    dsimp +zetaHave only at ok ⊢
    split at ok
    case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok; exact (eio_throw_ok bad).elim
    rename_i valid
    obtain ⟨_, start, checked, ok⟩ := eio_bind_ok ok
    split at ok
    case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok; exact (eio_throw_ok bad).elim
    rename_i key
    rw [Hydra.WP.IO.FS.withFile_eq] at ok ⊢
    obtain ⟨lock, u, opened, ok⟩ := eio_bind_ok ok
    obtain ⟨_, v, enter, ok⟩ := eio_bind_ok ok
    obtain ⟨a, body, leave⟩ := finally_ok ok
    refine ⟨a, ?_, lock, leave⟩
    rw [ite_eq_left valid]
    refine (EIO.bind_of_ok _ checked).trans ?_
    rw [ite_eq_left key]
    exact (EIO.bind_of_ok _ opened).trans ((EIO.bind_of_ok _ enter).trans body)
  case install =>
    rw [Hydra.WP.IO.FS.withFile_eq] at ok ⊢
    obtain ⟨lock, u, opened, ok⟩ := eio_bind_ok ok
    obtain ⟨_, v, enter, ok⟩ := eio_bind_ok ok
    obtain ⟨a, body, leave⟩ := finally_ok ok
    exact ⟨a, (EIO.bind_of_ok _ opened).trans ((EIO.bind_of_ok _ enter).trans body), lock, leave⟩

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
      Query registry.nix registry.client ⟨registry.destination, id.history, registry.storeDir⟩
        retained.observation.roots rows b c ∧
      IO.FS.writeFile ((file registry id.name).toString ++ ".new")
        (encode registry id ⟨q.epoch, some q.next⟩) c = .ok () d ∧
      IO.FS.rename ((file registry id.name).toString ++ ".new") (file registry id.name) d = .ok () t ∧
      ∀ (checked visible : View) active,
        (∀ path row, rows[path]? = some row →
          checked.resolve path = some (row.artifact path) ∧
          checked.references (row.artifact path) = {p | p ∈ row.references}) →
        (∀ path ∈ live.table.toList.map Prod.fst, ∀ artifact,
          checked.resolve path = some artifact → artifact ∈ checked.accepted) →
        Joint.Protected {a | a ∈ retained.observation.roots} active checked visible →
        Joint.Present live visible ∧
        (AddressedClosure.usable visible.references visible.resolve visible.accepted
          {a | a ∈ retained.observation.roots} ↔ Joint.required live ⊆ visible.accepted) ∧
        (JobPublication.Transfer (recordedView live.table) visible
          {a | a ∈ retained.observation.roots} ↔ Joint.required live ⊆ visible.accepted) := by
  obtain ⟨before, live, _, _, _, _, _, epoch, _, _, captured, roots, staged, renamed⟩ := effect
  obtain ⟨_, _, _, original, a, b, stdout, _, rows, _, _, verify, last, same⟩ :=
    capture_calls captured
  refine ⟨live, rows, a, b, _, _, stdout, roots, original _ rfl, verify, last,
    by rw [epoch]; exact staged, renamed, ?_⟩
  intro checked visible active registration trusted protection
  have start := (Joint.present_of_coherent (receipt := live) (view := checked)
    (Joint.verified_rows same registration trusted)).1
  rw [← roots] at protection ⊢
  have present := start.next protection
  refine ⟨present, ⟨?_, fun accepted => (present.transfer_iff.mpr accepted).exact.1⟩,
    present.transfer_iff⟩
  intro usable
  have resolved := ((AddressedClosure.usable_iff_resolved_usable_and_total
    _ _ _ _ visible.resolved.refersTo (fun _ _ => Iff.rfl)).mp usable).1
  have graph : Availability.referenceClosure visible.resolved.refersTo {a | a ∈ live.roots} =
      Joint.required live := present.transfer.exact.2.1
  rw [← graph]
  exact (Availability.usable_iff ..).mp resolved

/-- Those checks made under the registry lock before running the final
comparison, capture and write. This ends at rename, before unlock. -/
public def Held (registry : Registry) (id : Destination) (q : Update Release)
    (retained : Retained) (s t : World) : Prop :=
  ∃ start lock u v w x y z binding,
    registry.checkHandle retained.handle s = .ok () start ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧
    readBinding registry retained.handle.key v = .ok (some binding) w ∧
    binding.handle = retained.handle ∧
    released registry retained.handle.key w = .ok false x ∧
    binding.roots x = .ok retained.observation.roots y ∧
    sameMetadata binding.table retained.original = true ∧
    rootsRegistered registry binding y = .ok true z ∧
    Commit registry id q retained z t

/-- Recover the exact commit within the guard, at the same rename. -/
public theorem Held.commit_effect (held : Held registry id q retained s t) :
    ∃ z, Commit registry id q retained z t := by
  obtain ⟨_, _, _, _, _, _, _, z, _, _, _, _, _, _, _, _, _, _, effect⟩ := held
  exact ⟨z, effect⟩

/-- A single local transition, indexed by its call and exact prefix. -/
@[expose] public def Change.Effect (change : Change) (registry : Registry) (id : Destination)
    (s t : World) (before after : State (Option Release)) : Prop :=
  match change with
  | .install epoch =>
    after = before.install epoch ∧ ∃ lock u v,
      IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock u ∧
      lock.lock true u = .ok () v ∧ Installed registry id epoch before v t
  | .publish q retained =>
    before = ⟨q.epoch, q.incumbent⟩ ∧ q.accept id Release.rank before ∧
    after = q.apply id Release.rank before ∧
    q.next = releaseOf q.next.rank retained ∧ q.next.reference.toUTF8 = retained.handle.reference ∧
    q.next.roots ≠ #[] ∧ Held registry id q retained s t

/-- Both operations contribute an ordered edge on the protected file.
For publication the guard and the commit concern the same lock interval,
even when its unlock or the caller's reply subsequently fails. -/
public theorem Change.Occurs.refines {change : Change} (event : change.Occurs registry id s t) :
    ∃ before after, change.Effect registry id s t before after ∧
      Renamed registry id (encode registry id before) (encode registry id after) ∧
      Ordered before after := by
  cases change with
  | install epoch =>
    unfold Occurs runWith at event
    rw [Hydra.WP.IO.FS.withFile_eq] at event
    obtain ⟨lock, u, opened, event⟩ := eio_bind_ok event
    obtain ⟨_, v, enter, body⟩ := eio_bind_ok event
    unfold lockedBody at body
    obtain ⟨before, x, got, write⟩ := eio_bind_ok body
    unfold writeRecord at write
    obtain ⟨_, y, staged, renamed⟩ := eio_bind_ok write
    have installed : Installed registry id epoch before v t :=
      ⟨x, y, read_exact got, staged, renamed⟩
    refine ⟨before, before.install epoch, ⟨rfl, lock, u, v, opened, enter, installed⟩,
      .installation installed, ?_⟩
    rw [State.install_eq]
    exact ⟨Nat.le_max_left .., fun old present => ⟨old, present, .inl rfl⟩⟩
  | publish q retained =>
    unfold Occurs runWith at event
    dsimp +zetaHave only at event
    split at event
    case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok event; exact (eio_throw_ok bad).elim
    rename_i valid
    obtain ⟨_, start, handle, event⟩ := eio_bind_ok event
    split at event
    case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok event; exact (eio_throw_ok bad).elim
    rw [Hydra.WP.IO.FS.withFile_eq] at event
    obtain ⟨lock, u, opened, event⟩ := eio_bind_ok event
    obtain ⟨_, v, enter, body⟩ := eio_bind_ok event
    unfold lockedBody at body
    obtain ⟨binding, w, read, body⟩ := eio_bind_ok body
    cases binding with
    | none => simp only at body; exact (eio_throw_ok body).elim
    | some binding =>
      obtain ⟨ended, x, checked, body⟩ := eio_bind_ok body
      cases ended
      case true => obtain ⟨_, _, bad, _⟩ := eio_bind_ok body; exact (eio_throw_ok bad).elim
      obtain ⟨roots, y, found, body⟩ := eio_bind_ok body
      obtain ⟨active, z, live, body⟩ := eio_bind_ok body
      dsimp +zetaHave only at body
      split at body
      case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok body; exact (eio_throw_ok bad).elim
      rename_i matched
      simp only [Bool.and_eq_true] at matched
      obtain ⟨⟨same, table⟩, rfl⟩ := matched
      obtain ⟨original, identity⟩ := exact_binding read
      have effect := commit_exact body
      have rank := effect.compared.2
      have dest : q.destination = id := by
        obtain ⟨_, _, _, _, _, _, dest, _⟩ := effect
        exact dest
      have gate : q.accept id Release.rank ⟨q.epoch, q.incumbent⟩ :=
        (Update.accept_iff ..).mpr ⟨dest, rfl, rfl, rank⟩
      refine ⟨⟨q.epoch, q.incumbent⟩, ⟨q.epoch, some q.next⟩,
        ⟨rfl, gate, (Update.committed gate).1.symm, valid.1, valid.2.1, valid.2.2, ?_⟩,
        .publication effect, le_rfl, fun old present => ⟨_, rfl, .inr (rank old present)⟩⟩
      exact ⟨start, lock, u, v, w, x, y, z, binding, handle, opened, enter, original,
        identity, checked, by rwa [← beq_iff_eq.mp same], table, live, effect⟩

end Hydra.Store.MutablePublication
