module

public import HydraStore.Retention
public import HydraStoreLaws.NamedReceipt.Recovery
import all HydraStore.NamedReceipt.Handoff
import all HydraStore.Retention
import all HydraStore.PublicationEvidence
import HydraFoundation.EST
import all Init.System.ST
import all Init.System.IO

namespace Hydra.Store.Retention

open PublicationEvidence
local notation "World" => ST.Internal.Void IO.RealWorld

variable {s t : World} {registry : Registry} {key : String} {retained : Retained}
  {handoff : IO Unit}

/-- Artifact equality checks path, NAR hash and size together. -/
public theorem lawfulArtifactBEq : LawfulBEq Artifact where
  rfl := by intro a; cases a; simp [BEq.beq, instBEqArtifact.beq]
  eq_of_beq := by intro a b h; cases a; cases b; simpa [BEq.beq, instBEqArtifact.beq] using h

attribute [local instance] lawfulArtifactBEq

private theorem finally_ok {α : Type} {x : IO α} {cleanup : IO Unit} {a : α}
    (ok : tryFinally x cleanup s = .ok a t) : ∃ u, x s = .ok a u ∧ cleanup u = .ok () t := by
  change (tryFinally' x (fun _ => cleanup) >>= fun r => pure r.1 : IO α) s = _ at ok
  obtain ⟨⟨v, _⟩, w, fin, eq⟩ := EST.bind_ok.mp ok
  change EST.Out.ok v w = _ at eq
  cases eq
  conv at fin => lhs; whnf
  split at fin <;> split at fin <;> cases fin
  exact ⟨_, by assumption, by assumption⟩

private theorem lock_ok {α : Type} {x : IO α} {a : α}
    (ok : registry.withLock x s = .ok a t) :
    ∃ lock u v w, IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock u ∧
      lock.lock true u = .ok () v ∧ x v = .ok a w ∧ lock.unlock w = .ok () t := by
  unfold Registry.withLock IO.FS.withFile at ok
  obtain ⟨lock, u, opened, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, v, enter, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨w, body, leave⟩ := finally_ok ok
  exact ⟨lock, u, v, w, opened, enter, body, leave⟩

private theorem exact_binding {handle : Handle} {binding : Binding}
    (ok : readForHandle registry handle s = .ok (some binding) t) :
    readBinding registry handle.key s = .ok (some binding) t ∧ binding.handle = handle := by
  unfold readForHandle at ok
  obtain ⟨_, _, original, done⟩ := EST.bind_ok.mp ok
  change EST.Out.ok _ _ = _ at done
  injection done with selected equal
  subst equal
  obtain ⟨rfl, identity⟩ := Option.filter_eq_some_iff.mp selected
  exact ⟨original, beq_iff_eq.mp identity⟩

/-- A cooperating lock encloses the immutable binding check, absence of
a release marker, observation of all registered roots and the handoff. -/
public def GuardedBy (registry : Registry) (key : String) (retained : Retained)
    (handoff : World → World → Prop) (s t : World) : Prop :=
  ∃ lock start u v w x y z a binding,
    registry.checkHandle retained.handle s = .ok () start ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧
    readBinding registry retained.handle.key v = .ok (some binding) w ∧
    binding.handle = retained.handle ∧
    released registry key w = .ok false x ∧
    binding.roots x = .ok retained.observation.roots y ∧
    sameMetadata binding.table retained.original = true ∧
    rootsRegistered registry binding y = .ok true z ∧
    handoff z a ∧ lock.unlock a = .ok () t

/-- Specialize the protected interval to a successful handoff call. -/
public def Guarded (registry : Registry) (key : String) (retained : Retained)
    (handoff : IO Unit) (s t : World) : Prop :=
  GuardedBy registry key retained (fun z a => handoff z = .ok () a) s t

/-- A successful handoff takes place after checking the current binding.
Continued protection after unlock and physical exclusion are separate premises. -/
public theorem Registry.withRetained_guarded
    (ok : registry.withRetained key retained handoff s = .ok () t) :
    retained.handle.key = key ∧ Guarded registry key retained handoff s t := by
  unfold Registry.withRetained at ok
  obtain ⟨_, start, validHandle, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i exactKey
  obtain ⟨lock, u, v, a, opened, enter, body, leave⟩ := lock_ok ok
  obtain ⟨binding, w, read, body⟩ := EST.bind_ok.mp body
  cases binding with
  | none => cases body
  | some binding =>
    obtain ⟨ended, x, checked, body⟩ := EST.bind_ok.mp body
    cases ended
    case true => cases body
    obtain ⟨roots, y, found, body⟩ := EST.bind_ok.mp body
    obtain ⟨active, z, live, body⟩ := EST.bind_ok.mp body
    split at body
    case isFalse => cases body
    rename_i valid
    simp only [Bool.and_eq_true] at valid
    obtain ⟨⟨same, table⟩, rfl⟩ := valid
    obtain ⟨original, identity⟩ := exact_binding read
    exact ⟨beq_iff_eq.mp exactKey, lock, start, u, v, w, x, y, z, a, binding,
      validHandle, opened, enter, original, identity, checked, by rwa [← beq_iff_eq.mp same],
      table, live, by assumption, leave⟩

/-- Acquire a shared use lock inside the exact retention guard. The
directory unlock precedes the action. Only this key stays protected. -/
public def UsedBy (registry : Registry) (key : String) (retained : Retained)
    (action : World → World → Prop) (s t : World) : Prop :=
  ∃ lock u v w x,
    requireKey key s = .ok () u ∧
    IO.FS.Handle.mk (registry.usePath key) .append u = .ok lock v ∧
    GuardedBy registry key retained (fun a b => lock.tryLock false a = .ok true b) v w ∧
    action w x ∧ lock.unlock x = .ok () t

/-- Invert successful use through the two ordered locks. Physical exclusion
requires cooperating releasers and stable files for both locks. -/
public theorem Registry.withUse_checked {α : Type} {action : IO α} {result : α}
    (ok : registry.withUse key retained action s = .ok result t) :
    retained.handle.key = key ∧
    UsedBy registry key retained (fun a b => action a = .ok result b) s t := by
  unfold withUse IO.FS.withFile at ok
  obtain ⟨_, u, valid, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨lock, v, opened, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨x, body, leave⟩ := finally_ok ok
  obtain ⟨_, w, guarded, act⟩ := EST.bind_ok.mp body
  obtain ⟨same, guard⟩ := withRetained_guarded guarded
  refine ⟨same, lock, u, v, w, x, valid, opened, ?_, act, leave⟩
  obtain ⟨l, start, a, b, c, d, e, f, g, binding, checked, file, enter, read, eq, alive, roots,
    table, registered, shared, unlock⟩ := guard
  obtain ⟨acquired, _, attempt, done⟩ := EST.bind_ok.mp shared
  cases acquired <;> cases done
  exact ⟨l, start, a, b, c, d, e, f, g, binding, checked, file, enter, read, eq, alive, roots,
    table, registered, attempt, unlock⟩

/-- Keep the same locked interval while interpreting the protected action. -/
public theorem UsedBy.map {f g : World → World → Prop}
    (use : UsedBy registry key retained f s t) (interpret : ∀ a b, f a b → g a b) :
    UsedBy registry key retained g s t := by
  obtain ⟨lock, u, v, w, x, valid, opened, checked, body, leave⟩ := use
  exact ⟨lock, u, v, w, x, valid, opened, checked, interpret w x body, leave⟩

public def Attached (registry : Registry) (retained : Retained) (attachment : String)
    (handoff : IO Unit) (z a : World) : Prop :=
  ∃ binding b,
      readBinding registry retained.handle.key z = .ok (some binding) b ∧
      binding.handle = retained.handle ∧ binding.attachment? = some attachment ∧
      binding.family? = none ∧ handoff b = .ok () a

/-- The same protected interval checks the ordered roots, the exact
ordinary attachment and the full reference before invoking the handoff. -/
public theorem Registry.withAttached_guarded {expected attachment}
    (ok : registry.withAttached key retained expected attachment handoff s = .ok () t) :
    retained.handle.key = key ∧ retained.observation.roots = expected ∧
    GuardedBy registry key retained (Attached registry retained attachment handoff) s t := by
  unfold Registry.withAttached at ok
  split at ok
  case isFalse => cases ok
  rename_i exactRoots
  obtain ⟨same, lock, start, u, v, w, x, y, z, a, binding, valid, opened, enter, read,
    identity, checked, roots, table, live, body, leave⟩ := Registry.withRetained_guarded ok
  obtain ⟨_ | current, b, found, body⟩ := EST.bind_ok.mp body
  · cases body
  dsimp only at body
  split at body
  case isFalse => cases body
  rename_i matchesAttachment
  obtain ⟨original, sameHandle⟩ := exact_binding found
  exact ⟨same, exactRoots, lock, start, u, v, w, x, y, z, a, binding, valid, opened, enter,
    read, identity, checked, roots, table, live,
    ⟨current, b, original, sameHandle, matchesAttachment.1, matchesAttachment.2, body⟩, leave⟩

/-- The release capability belongs to the registry provisioned with the
given client and namespace. This says nothing about physical identity. -/
public def ReleaseAuthority.Provisioned (authority : ReleaseAuthority) (registry : Registry)
    (client : Nix.Client) (storeDir : System.FilePath) (destination : String) : Prop :=
  authority.registry = registry ∧ registry.client = client ∧ registry.storeDir = storeDir ∧
    registry.destination = destination

/-- The releasing authority returned by opening a local registry uses the
same registry and the supplied client and logical store directory. -/
public theorem openLocal_release {nix directory storeDir : System.FilePath} {destination : String}
    {client : Nix.Client} {authority : ReleaseAuthority}
    (opened : openLocal nix client directory destination storeDir s = .ok (registry, authority) t) :
    authority.Provisioned registry client storeDir destination := by
  unfold openLocal at opened
  split at opened
  case isFalse => cases opened
  obtain ⟨_, _, _, opened⟩ := EST.bind_ok.mp opened
  obtain ⟨_, _, _, opened⟩ := EST.bind_ok.mp opened
  split at opened <;> cases opened
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem checked_store {binding : Binding}
    (ok : readBinding registry key s = .ok (some binding) t) :
    binding.key = key ∧ binding.selector = registry.client.store ∧ binding.storeDir = registry.storeDir.toString := by
  unfold readBinding at ok
  obtain ⟨raw, _, _, ok⟩ := EST.bind_ok.mp ok
  cases raw
  · cases ok
  obtain ⟨json, _, _, ok⟩ := EST.bind_ok.mp ok
  cases h : json.getObjVal? "attachment" <;> rw [h] at ok
  case' ok => obtain ⟨_, _, _, ok⟩ := EST.bind_ok.mp ok
  all_goals
    obtain ⟨decoded, _, _, ok⟩ := EST.bind_ok.mp ok
    split at ok
    case isFalse => cases ok
    rename_i valid
    cases ok
    simp only [Bool.and_eq_true, beq_iff_eq] at valid
    grind

/-- The release path acquired and released the exclusive per-key lock
without waiting. Its surrounding directory lock still excludes new uses. -/
public def Idle (registry : Registry) (key : String) (s t : World) : Prop :=
  ∃ lock u v,
    IO.FS.Handle.mk (registry.usePath key) .append s = .ok lock u ∧
    lock.tryLock true u = .ok true v ∧ lock.unlock v = .ok () t

private theorem idle_iff : idle registry key s = .ok true t ↔ Idle registry key s t := by
  unfold idle IO.FS.withFile
  constructor
  · intro ok
    obtain ⟨lock, u, opened, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨acquired, v, attempt, ok⟩ := EST.bind_ok.mp ok
    cases acquired
    · cases ok
    obtain ⟨_, _, leave, done⟩ := EST.bind_ok.mp ok
    cases done
    exact ⟨lock, u, v, opened, attempt, leave⟩
  · rintro ⟨lock, u, v, opened, attempt, leave⟩
    exact EST.bind_ok.mpr ⟨_, _, opened, EST.bind_ok.mpr ⟨_, _, attempt,
      EST.bind_ok.mpr ⟨_, _, leave, rfl⟩⟩⟩

/-- Under the registry lock, the exact binding matched the store selector and
namespace before the release observed or recorded a marker and retired the
root names. -/
public def RecordedRelease (authority : ReleaseAuthority) (handle : Handle)
    (s t : World) : Prop :=
  let registry := authority.registry
  ∃ lock start u v w startRetire x y binding,
    registry.checkHandle handle s = .ok () start ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧
    readBinding registry handle.key v = .ok (some binding) w ∧
    binding.handle = handle ∧
    binding.selector = registry.client.store ∧ binding.storeDir = registry.storeDir.toString ∧
    Idle registry handle.key w startRetire ∧
    (released registry handle.key startRetire = .ok true x ∨
      ∃ q, released registry handle.key startRetire = .ok false q ∧
        writeRecord (registry.tombstone handle.key) "" q = .ok () x) ∧
    (do for index in [:binding.rootPaths.size] do
          retireLink (registry.link handle.key index) : IO Unit) x = .ok () y ∧
    lock.unlock y = .ok () t

/-- A positive release reply includes exact replays. It establishes
neither collection nor permission to discard any other binding. -/
public theorem ReleaseAuthority.release_recorded {authority : ReleaseAuthority} {handle : Handle}
    (ok : authority.release handle s = .ok true t) :
    RecordedRelease authority handle s t := by
  unfold release at ok
  obtain ⟨_, start, validHandle, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨lock, u, v, y, opened, enter, body, leave⟩ := lock_ok ok
  obtain ⟨binding, w, read, body⟩ := EST.bind_ok.mp body
  cases binding with
  | none => cases body
  | some binding =>
    obtain ⟨original, identity⟩ := exact_binding read
    obtain ⟨_, selector, namespaceEq⟩ := checked_store original
    obtain ⟨retired, _, body, done⟩ := EST.bind_ok.mp body
    cases retired <;> cases done
    obtain ⟨free, z, useCheck, body⟩ := EST.bind_ok.mp body
    cases free
    · cases body
    obtain ⟨existsAlready, q, checked, body⟩ := EST.bind_ok.mp body
    cases existsAlready
    · obtain ⟨_, _, wrote, rest⟩ := EST.bind_ok.mp body
      obtain ⟨_, _, retired, done⟩ := EST.bind_ok.mp rest
      cases done
      exact ⟨lock, start, u, v, w, z, _, _, binding, validHandle, opened, enter, original,
        identity, selector, namespaceEq, idle_iff.mp useCheck, .inr ⟨q, checked, wrote⟩,
        EST.bind_ok.mpr ⟨_, _, retired, rfl⟩, leave⟩
    · obtain ⟨_, _, retired, done⟩ := EST.bind_ok.mp body
      cases done
      exact ⟨lock, start, u, v, w, z, _, _, binding, validHandle, opened, enter, original,
        identity, selector, namespaceEq, idle_iff.mp useCheck, .inl checked, EST.bind_ok.mpr ⟨_, _, retired, rfl⟩, leave⟩

private theorem lock_run {α : Type} {x : IO α} {a : α}
    {lock : IO.FS.Handle} {u v w : World}
    (opened : IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock u)
    (enter : lock.lock true u = .ok () v) (body : x v = .ok a w)
    (leave : lock.unlock w = .ok () t) :
    registry.withLock x s = .ok a t := by
  unfold Registry.withLock IO.FS.withFile
  refine EST.bind_ok.mpr ⟨_, _, opened, EST.bind_ok.mpr ⟨_, _, enter, ?_⟩⟩
  change (tryFinally' x (fun _ => lock.unlock) >>= fun r => pure r.1 : IO α) v = _
  refine EST.bind_ok.mpr ⟨(a, ()), t, ?_, rfl⟩
  conv => lhs; whnf
  rw [body]
  simp [leave]

/-- A derivation root command passes the bare validated path to the
configured Nix store. There is no output selection or build capacity. -/
public theorem Registry.derivation_command {path : String} (drv : path.endsWith ".drv" = true)
    (registry : Registry) (link : System.FilePath) :
    let command := registry.rootCommand link path
    command.cmd = registry.nix.toString ∧
    command.args = #["--store", registry.client.store, "--option", "substitute", "false",
      "--option", "max-jobs", "0", "--option", "builders", "",
      "--extra-experimental-features", "nix-command", "build", "--out-link", link.toString, "--", path] := by
  unfold Registry.rootCommand
  rw [ite_eq_left drv]
  exact ⟨rfl, rfl⟩

/-- The release transaction inspected the exact attachment under its lock. -/
public def AttachedAtRelease (authority : ReleaseAuthority) (handle : Handle)
    (attachment : String) (s : World) : Prop :=
  let registry := authority.registry
  ∃ lock start u v w binding,
    registry.checkHandle handle s = .ok () start ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧ readForHandle registry handle v = .ok (some binding) w ∧
    binding.attachment? = some attachment

/-- Positive release requires the originally attached bytes at the
locked handle read and the entire ordinary release trace. -/
public theorem ReleaseAuthority.releaseAttached_recorded {authority : ReleaseAuthority} {handle : Handle}
    {attachment : String} (ok : authority.releaseAttached handle attachment s = .ok true t) :
    RecordedRelease authority handle s t ∧ AttachedAtRelease authority handle attachment s := by
  unfold releaseAttached at ok
  obtain ⟨_, start, valid, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨lock, u, v, y, opened, enter, body, leave⟩ := lock_ok ok
  obtain ⟨binding, w, read, body⟩ := EST.bind_ok.mp body
  cases binding with
  | none => cases body
  | some binding =>
    dsimp only at body
    split at body
    case isFalse => cases body
    rename_i same
    refine ⟨release_recorded ?_, lock, start, u, v, w, binding, valid, opened, enter, read, beq_iff_eq.mp same⟩
    unfold release
    refine EST.bind_ok.mpr ⟨_, _, valid, ?_⟩
    apply lock_run opened enter _ leave
    exact EST.bind_ok.mpr ⟨_, _, read, body⟩

/-- The exclusive lock on the protected registry was unavailable. -/
public def RegistryBusy (authority : ReleaseAuthority) (key : String) (s t : World) : Prop :=
  ∃ lock start u, requireKey key s = .ok () start ∧
    IO.FS.Handle.mk (authority.registry.directory / ".lock") .append start = .ok lock u ∧
    lock.tryLock true u = .ok false t

/-- A busy registry returns without reading any binding or touching roots. -/
public theorem ReleaseAuthority.tryReleaseAttached_busy {authority : ReleaseAuthority}
    (failed : RegistryBusy authority key s t) (attachment : String) :
    authority.tryReleaseAttached key attachment s = .ok .busy t := by
  obtain ⟨lock, start, u, valid, opened, busy⟩ := failed
  unfold tryReleaseAttached IO.FS.withFile
  exact EST.bind_ok.mpr ⟨_, _, valid, EST.bind_ok.mpr ⟨_, _, opened,
    EST.bind_ok.mpr ⟨_, _, busy, rfl⟩⟩⟩

/-- The nonblocking release acquired the lock, checked the attached
binding and retired its roots before unlocking. -/
public def AttachedCleanup (authority : ReleaseAuthority) (key attachment : String)
    (s t : World) : Prop :=
  let registry := authority.registry
  ∃ lock start u v w x binding,
    requireKey key s = .ok () start ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.tryLock true u = .ok true v ∧ readBinding registry key v = .ok (some binding) w ∧
    binding.attachment? = some attachment ∧ binding.selector = registry.client.store ∧
    binding.storeDir = registry.storeDir.toString ∧
    retireRoots registry binding.handle binding w = .ok true x ∧
    (∃ z, Idle registry key w z) ∧ lock.unlock x = .ok () t

public theorem ReleaseAuthority.tryReleaseAttached_recorded {authority : ReleaseAuthority}
    {attachment : String} (ok : authority.tryReleaseAttached key attachment s = .ok .released t) :
    AttachedCleanup authority key attachment s t := by
  unfold tryReleaseAttached IO.FS.withFile at ok
  obtain ⟨_, start, valid, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨lock, u, opened, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨acquired, v, enter, ok⟩ := EST.bind_ok.mp ok
  cases acquired
  · cases ok
  simp only [↓reduceIte] at ok
  obtain ⟨x, body, leave⟩ := finally_ok ok
  obtain ⟨binding, w, read, body⟩ := EST.bind_ok.mp body
  cases binding
  · cases body
  dsimp only at body
  split at body
  case isFalse => cases body
  rename_i same
  obtain ⟨answer, _, retired, done⟩ := EST.bind_ok.mp body
  cases answer <;> cases done
  obtain ⟨keyEq, selector, dir⟩ := checked_store read
  refine ⟨lock, start, u, v, w, _, _, valid, opened, enter, read,
    beq_iff_eq.mp same, selector, dir, retired, ?_, leave⟩
  obtain ⟨free, z, useCheck, rest⟩ := EST.bind_ok.mp retired
  cases free
  · cases rest
  rw [← keyEq]
  exact ⟨z, idle_iff.mp useCheck⟩

/-- Both first release and retry need the complete retirement loop and
unlock. Seeing a pre-existing marker alone cannot justify an acknowledgement. -/
public theorem ReleaseAuthority.release_true_iff {authority : ReleaseAuthority} {handle : Handle} :
    authority.release handle s = .ok true t ↔ RecordedRelease authority handle s t := by
  refine ⟨release_recorded, ?_⟩
  rintro ⟨lock, start, u, v, w, z, x, y, binding, valid, opened, enter, read, identity,
    _, _, useCheck, marker, roots, leave⟩
  have matched : readForHandle authority.registry handle v = .ok (some binding) w := by
    unfold readForHandle
    refine EST.bind_ok.mpr ⟨_, _, read, ?_⟩
    change EST.Out.ok _ _ = _
    congr 1
    exact Option.filter_eq_some_iff.mpr ⟨rfl, beq_iff_eq.mpr identity⟩
  obtain ⟨_, _, retire, done⟩ := EST.bind_ok.mp roots
  cases done
  unfold release
  refine EST.bind_ok.mpr ⟨_, _, valid, ?_⟩
  apply lock_run opened enter _ leave
  refine EST.bind_ok.mpr ⟨_, _, matched, ?_⟩
  refine EST.bind_ok.mpr ⟨true, y, ?_, rfl⟩
  refine EST.bind_ok.mpr ⟨true, z, idle_iff.mpr useCheck, ?_⟩
  rcases marker with previous | ⟨q, absent, wrote⟩
  · exact EST.bind_ok.mpr ⟨_, _, previous, EST.bind_ok.mpr ⟨_, _, retire, rfl⟩⟩
  · exact EST.bind_ok.mpr ⟨_, _, absent,
      EST.bind_ok.mpr ⟨_, _, wrote, EST.bind_ok.mpr ⟨_, _, retire, rfl⟩⟩⟩

/-- The registry read a matching binding and the marker under its lock.
The unlock immediately followed the marker read. -/
public def ReadReleased (registry : Registry) (reference : ByteArray) (s t : World) : Prop :=
  ∃ handle lock start u v w x y binding,
    IO.ofExcept (Handle.decodeReference reference) s = .ok handle start ∧
    registry.checkHandle handle start = .ok () u ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append u = .ok lock v ∧
    lock.lock true v = .ok () w ∧
    readForHandle registry handle w = .ok (some binding) x ∧
    released registry handle.key x = .ok true y ∧
    lock.unlock y = .ok () t

/-- A fresh marker check takes precedence over testing the registered
roots, even if the root names have not yet been retired. -/
public theorem Registry.observeReference_released {reference : ByteArray}
    (read : ReadReleased registry reference s t) (tag : String) :
    registry.observeReference reference tag s = .ok .released t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, decoded, valid, opened, enter, matched, marker, leave⟩ := read
  unfold observeReference observe
  refine EST.bind_ok.mpr ⟨_, _, decoded, EST.bind_ok.mpr ⟨_, _, valid, ?_⟩⟩
  apply lock_run opened enter _ leave
  exact EST.bind_ok.mpr ⟨_, _, matched, EST.bind_ok.mpr ⟨_, _, marker, rfl⟩⟩

/-- A marked reference cannot be resumed by requesting a different
observation or different expected roots. This is a fresh read premise. -/
public theorem Registry.resumeReference_released {reference : ByteArray}
    (read : ReadReleased registry reference s t) (tag : String) (roots : Option (Array Artifact)) :
    registry.resumeReference reference tag roots s = .ok .released t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, decoded, valid, opened, enter, matched, marker, leave⟩ := read
  unfold resumeReference
  refine EST.bind_ok.mpr ⟨_, _, decoded, EST.bind_ok.mpr ⟨_, _, valid, ?_⟩⟩
  apply lock_run opened enter _ leave
  exact EST.bind_ok.mpr ⟨_, _, matched, EST.bind_ok.mpr ⟨_, _, marker, rfl⟩⟩

/-- A decoded binding under the worker lock has a different store selector.
The trace requires the read to succeed and the lock to be released
immediately afterward. Other binding fields may also conflict. -/
public def SelectorConflict (authority : ReleaseAuthority) (handle : Handle)
    (s t : World) : Prop :=
  let registry := authority.registry
  ∃ lock start u v w raw json, ∃ binding : Binding,
    registry.checkHandle handle s = .ok () start ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧
    absentOr (IO.FS.readFile (registry.bindingPath handle.key)) v = .ok (some raw) w ∧
    Lean.Json.parse raw = .ok json ∧
    (∀ value, json.getObjVal? "attachment" = .ok value → ∃ text, value.getStr? = .ok text) ∧
    Lean.fromJson? json = .ok binding ∧ binding.selector ≠ registry.client.store ∧
    lock.unlock w = .ok () t

private theorem lock_failure {α : Type} {x : IO α} {error : IO.Error}
    {lock : IO.FS.Handle} {u v w : World}
    (opened : IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock u)
    (enter : lock.lock true u = .ok () v) (body : x v = .error error w)
    (leave : lock.unlock w = .ok () t) :
    registry.withLock x s = .error error t := by
  unfold Registry.withLock IO.FS.withFile
  refine EST.bind_error.mpr (.inr ⟨_, _, opened, EST.bind_error.mpr (.inr ⟨_, _, enter, ?_⟩)⟩)
  change (tryFinally' x (fun _ => lock.unlock) >>= fun r => pure r.1 : IO α) v = _
  apply EST.bind_error.mpr
  left
  conv => lhs; whnf
  rw [body]
  simp [leave]

/-- A selector mismatch is a hard error before either the marker check
or retirement. It is distinct from a missing handle. -/
public theorem ReleaseAuthority.release_conflict {authority : ReleaseAuthority} {handle : Handle}
    (conflict : SelectorConflict authority handle s t) :
    authority.release handle s =
      .error (IO.userError "retention binding conflicts with the configured registry") t := by
  obtain ⟨lock, start, u, v, w, raw, json, binding, checked, opened, enter, read,
    parsed, attachment, decoded, different, leave⟩ := conflict
  unfold release
  refine EST.bind_error.mpr (.inr ⟨_, _, checked, ?_⟩)
  apply lock_failure opened enter _ leave
  apply EST.bind_error.mpr
  left
  unfold readForHandle
  apply EST.bind_error.mpr
  left
  unfold readBinding
  refine EST.bind_error.mpr (.inr ⟨_, _, read, ?_⟩)
  simp only [parsed, IO.ofExcept]
  refine EST.bind_error.mpr (.inr ⟨json, w, rfl, ?_⟩)
  cases h : json.getObjVal? "attachment"
  case' ok value =>
    obtain ⟨text, valueOk⟩ := attachment value h
    simp only [valueOk]
    refine EST.bind_error.mpr (.inr ⟨text, w, rfl, ?_⟩)
  all_goals
    simp only [decoded]
    refine EST.bind_error.mpr (.inr ⟨binding, w, rfl, ?_⟩)
    simp [different]
    rfl

/-- The binding read inside this lock interval found no exact match.
Unlock follows that read directly, without a tombstone or root operation. -/
public def UnmatchedRelease (authority : ReleaseAuthority) (handle : Handle)
    (s t : World) : Prop :=
  let registry := authority.registry
  ∃ lock start u v w current,
    registry.checkHandle handle s = .ok () start ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧
    readBinding registry handle.key v = .ok current w ∧
    (∀ binding, current = some binding → binding.handle ≠ handle) ∧
    lock.unlock w = .ok () t

/-- A missing key or a different handle, even for identical content,
accounts for exactly the negative release replies. IO failures are separate. -/
public theorem ReleaseAuthority.release_false_iff {authority : ReleaseAuthority} {handle : Handle} :
    authority.release handle s = .ok false t ↔ UnmatchedRelease authority handle s t := by
  unfold release
  constructor
  · intro ok
    obtain ⟨_, start, validHandle, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨lock, u, v, y, opened, enter, body, leave⟩ := lock_ok ok
    obtain ⟨binding, w, read, body⟩ := EST.bind_ok.mp body
    cases binding with
    | none =>
      cases body
      unfold readForHandle at read
      obtain ⟨current, _, original, done⟩ := EST.bind_ok.mp read
      change EST.Out.ok _ _ = _ at done
      injection done with selected equal
      subst equal
      exact ⟨_, _, _, _, _, _, validHandle, opened, enter, original,
        by simpa using Option.filter_eq_none_iff.mp selected, leave⟩
    | some binding =>
      obtain ⟨marked, _, _, body⟩ := EST.bind_ok.mp body
      cases marked <;> cases body
  · rintro ⟨lock, start, u, v, w, current, validHandle, opened, enter, read, miss, leave⟩
    have absent : readForHandle authority.registry handle v = .ok none w := by
      unfold readForHandle
      refine EST.bind_ok.mpr ⟨_, _, read, ?_⟩
      change EST.Out.ok _ _ = _
      congr 1
      exact Option.filter_eq_none_iff.mpr (by simpa using miss)
    refine EST.bind_ok.mpr ⟨_, _, validHandle, ?_⟩
    apply lock_run opened enter _ leave
    exact EST.bind_ok.mpr ⟨_, _, absent, rfl⟩

end Hydra.Store.Retention

namespace Hydra.Store.NamedReceipt.Handoff

open Retention
local notation "World" => ST.Internal.Void IO.RealWorld

/-- A replacement with the authenticated claim and saved report can recheck
the exact receiving reference and hold that binding through source release.
This traces successful local calls, including release replay. It presumes
independent registries and leaves issuer authority, exclusion, physical
retention and durability to the deployment. -/
public theorem recheck_release {claim : Claim} {registry : Registry}
    {authority : ReleaseAuthority} {json : Lean.Json} {missing : IO.Error}
    {s t : World}
    (ok : (do
      let result ← recheck claim registry json
      registry.withRetained claim.key result.retained do
        unless ← authority.release claim.source do throw missing : IO Unit) s = .ok () t) :
    ∃ (saved : Saved claim registry json) (result : Confirmed claim) (u : World),
      checkSaved claim registry json = .ok saved ∧
      recheck claim registry json s = .ok result u ∧
      (answer result).reference = saved.ack.reference ∧
      (∃ a b, PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, (answer result).tag, registry.storeDir⟩ #[claim.root]
        (some result.retained.original) a = .ok result.retained.observation b) ∧
      GuardedBy registry claim.key result.retained (RecordedRelease authority claim.source) u t := by
  obtain ⟨result, u, current, held⟩ := EST.bind_ok.mp ok
  obtain ⟨saved, checked, _, _, pinned⟩ := recheck_returns current
  refine ⟨saved, result, u, checked, current, pinned, ?_, ?_⟩
  · unfold recheck at current
    rw [checked] at current
    obtain ⟨_, _, _, _, _, seen, tag⟩ := observe_active current
    rw [tag, ← result.roots]
    exact (active_capture seen).2
  · obtain ⟨_, lock, start, a, b, c, d, e, f, g, binding,
      valid, opened, enter, read, identity, active, roots, table, live, ran, leave⟩ :=
        Registry.withRetained_guarded held
    refine ⟨lock, start, a, b, c, d, e, f, g, binding,
      valid, opened, enter, read, identity, active, roots, table, live, ?_, leave⟩
    obtain ⟨released, _, call, done⟩ := EST.bind_ok.mp ran
    cases released
    · cases done
    · cases done
      exact ReleaseAuthority.release_recorded call

end Hydra.Store.NamedReceipt.Handoff
