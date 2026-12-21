module

public import HydraStore.Retention
public import HydraStoreNixLaws.Runtime.NamedReceipt.Handoff
public import HydraStoreNixLaws.PublicationEvidence.Capture
public import HydraSystemLaws.Store.PublicationRefinement
public import HydraFoundationProof.WP
import all HydraStoreNixLaws.Runtime.NamedReceipt.Handoff
import all HydraSystemLaws.Store.PublicationRefinement
import all HydraSessions.ReceiptHandoff
import all HydraStore.NamedReceipt
import all HydraStore.Retention
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic

namespace Hydra.Store.Retention

open PublicationEvidence
open Hydra.WP Std.WP

variable {s u v t : World} {registry : Registry} {key : String} {retained : Retained}
  {handoff : IO Unit}

@[spec]
private theorem Spec.withLock {α : Type} (registry : Registry) (act : IO α)
    (post : α → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (registry.withLock act)
      (wp (IO.FS.Handle.mk (registry.directory / ".lock") .append)
        (fun lock => wp (IO.FS.Handle.lock lock)
          (fun _ => wp (tryFinally' act (fun _ => IO.FS.Handle.unlock lock)) (fun p => post p.1) eposts)
          eposts)
        eposts)
      post eposts := by
  unfold Registry.withLock; rw [IO.FS.withFile_eq]
  refine Triple.bind _ _ _ (Triple.intro fun _ h => h) fun lock =>
    Triple.bind _ _ _ (Triple.intro fun _ h => h) fun _ =>
      Spec.tryFinally act (IO.FS.Handle.unlock lock) post eposts

@[spec]
public theorem Spec.absentOr {α : Type} (act : IO α)
    (post : Option α → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (Retention.absentOr act)
      (fun s =>
        (∀ a t, act s = .ok a t → post (some a) t) ∧
        (∀ name code detail t, act s = .error (.noFileOrDirectory name code detail) t → post none t) ∧
        (∀ e t, (∀ name code detail, e ≠ IO.Error.noFileOrDirectory name code detail) →
          act s = .error e t → eposts e t))
      post eposts := by
  have hthrow {β γ : Type} (e : β) (u : World) :
      (throw e : ExceptT β IO γ) u = (pure (Except.error e) : IO _) u := rfl
  unfold Retention.absentOr; set_option experimental.vcgen true in vcgen
  all_goals simp only [hthrow, EIO.pure_ok_iff] at *
  all_goals try exact False.elim (EIO.pure_error_absurd (by assumption))
  all_goals rename_i hpair; rcases hpair with ⟨rfl, rfl⟩; simp_all [EIO.pure_eq]

@[spec]
private theorem Spec.checkHandle (registry : Registry) (handle : Handle)
    (post : PUnit → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (registry.checkHandle handle)
      (fun s =>
        (∀ u, registry.checkHandle handle s = .ok () u →
          u = s →
          validKey handle.key = true →
          handle.destination = registry.destination →
          handle.directory = registry.directory.toString → post () u) ∧
        (∀ e u, registry.checkHandle handle s = .error e u → eposts e u))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => ?_; rw [EIO.wp_apply_eq]
  cases hc : registry.checkHandle handle s with
  | error e u => exact herr e u hc
  | ok r u =>
    cases r
    have ⟨hk, hd, hdir, hworld⟩ : validKey handle.key = true ∧
        handle.destination = registry.destination ∧ handle.directory = registry.directory.toString ∧ u = s := by
      apply Triple.of_ok hc; unfold Registry.checkHandle requireKey
      set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true, beq_iff_eq]
    exact hok u hc hworld hk hd hdir

@[spec]
private theorem Spec.readForHandle (registry : Registry) (handle : Handle)
    (post : Option Binding → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (readForHandle registry handle)
      (fun s =>
        (∀ binding t, readForHandle registry handle s = .ok (some binding) t →
          readBinding registry handle.key s = .ok (some binding) t →
          binding.handle = handle → post (some binding) t) ∧
        (∀ current t, readForHandle registry handle s = .ok none t →
          readBinding registry handle.key s = .ok current t →
          (∀ binding, current = some binding → binding.handle ≠ handle) → post none t) ∧
        (∀ e t, readForHandle registry handle s = .error e t → eposts e t))
      post eposts := by
  refine Triple.intro fun s ⟨hsome, hnone, herr⟩ => ?_; rw [EIO.wp_apply_eq]
  cases hr : Retention.readForHandle registry handle s with
  | error e t => exact herr e t hr
  | ok res t =>
    have hrb := hr; unfold Retention.readForHandle at hrb
    obtain ⟨current, w, original, done⟩ := EIO.bind_ok hrb
    obtain ⟨selected, hw⟩ := EIO.pure_ok done; subst hw
    cases res with
    | some binding =>
      obtain ⟨rfl, identity⟩ := Option.filter_eq_some_iff.mp selected
      exact hsome binding w hr original (beq_iff_eq.mp identity)
    | none => exact hnone current w hr original (by simpa using Option.filter_eq_none_iff.mp selected)

@[spec]
public theorem Spec.writeRecord (path : System.FilePath) (contents : String)
    (post : PUnit → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (Retention.writeRecord path contents)
      (fun s =>
        (∀ u t,
          Retention.writeRecord path contents s = .ok () t →
          IO.FS.writeFile (System.FilePath.mk (path.toString ++ ".new")) contents s = .ok () u →
          IO.FS.rename (System.FilePath.mk (path.toString ++ ".new")) path u = .ok () t →
          post () t) ∧
        (∀ e t, Retention.writeRecord path contents s = .error e t → eposts e t))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => ?_; rw [EIO.wp_apply_eq]
  cases hw : Retention.writeRecord path contents s with
  | error e t => exact herr e t hw
  | ok r t =>
    cases r; have hwr := hw; unfold Retention.writeRecord at hwr
    obtain ⟨_, u, wrote, renamed⟩ := EIO.bind_ok hwr; exact hok u t hw wrote renamed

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

/-- Keep the same locked interval while interpreting the protected handoff. -/
public theorem GuardedBy.map {f g : World → World → Prop}
    (guard : GuardedBy registry key retained f s t) (interpret : ∀ a b, f a b → g a b) :
    GuardedBy registry key retained g s t := by
  obtain ⟨lock, start, u, v, w, x, y, z, a, binding, c, o, e, r, h, rel, rts, tbl, reg, body, l⟩ := guard
  exact ⟨lock, start, u, v, w, x, y, z, a, binding, c, o, e, r, h, rel, rts, tbl, reg, interpret z a body, l⟩

/-- Specialize the protected interval to a successful handoff call. -/
public def Guarded (registry : Registry) (key : String) (retained : Retained)
    (handoff : IO Unit) (s t : World) : Prop :=
  GuardedBy registry key retained (fun z a => handoff z = .ok () a) s t

/-- A successful handoff takes place after checking the current binding.
Continued protection after unlock and physical exclusion are separate premises. -/
public theorem Registry.withRetained_guarded
    (ok : registry.withRetained key retained handoff s = .ok () t) :
    retained.handle.key = key ∧ Guarded registry key retained handoff s t := by
  apply Triple.of_ok ok; unfold Registry.withRetained
  set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true, beq_iff_eq]
  cases ‹PUnit›; cases ‹PUnit›; obtain ⟨⟨_, htable⟩, _⟩ := ‹(_ = _ ∧ _) ∧ _›
  unfold Guarded GuardedBy; rw [‹retained.handle.key = key›]
  exact ⟨_, s, _, _, _, _, _, _, _, _, ‹Registry.checkHandle _ _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›,
    ‹IO.FS.Handle.lock _ _ _ = _›, ‹readBinding _ _ _ = _›, ‹Binding.handle _ = _›,
    ‹released _ _ _ = _›, ‹Binding.roots _ _ = _›, htable, ‹rootsRegistered _ _ _ = _›,
    ‹handoff _ = _›, ‹IO.FS.Handle.unlock _ _ = _›⟩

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
  apply Triple.of_ok ok; unfold withUse beginUse; rw [IO.FS.withFile_eq]
  set_option experimental.vcgen true in vcgen <;> simp_all
  · exact (withRetained_guarded ‹Registry.withRetained _ _ _ _ _ = _›).1
  · cases ‹PUnit›; cases ‹PUnit›
    obtain ⟨_, guard⟩ := withRetained_guarded ‹Registry.withRetained _ _ _ _ _ = _›
    refine ⟨_, _, _, _, _, ‹requireKey _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›,
      GuardedBy.map guard fun _ _ h => by apply Triple.of_ok h; set_option experimental.vcgen true in vcgen; simp_all,
      ‹action _ = _›, ‹IO.FS.Handle.unlock _ _ = _›⟩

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
  unfold Registry.withAttached at ok; dsimp +zetaHave only at ok; split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
  rename_i exactRoots; obtain ⟨same, guard⟩ := Registry.withRetained_guarded ok
  refine ⟨same, exactRoots, GuardedBy.map guard fun _ _ h => ?_⟩
  apply Triple.of_ok h; set_option experimental.vcgen true in (vcgen; simp_all)
  cases ‹PUnit›; rename_i hattach _ _; unfold Attached; rw [same]
  exact ⟨_, _, ‹readBinding _ _ _ = _›, ‹Binding.handle _ = _›, hattach.1, hattach.2, ‹handoff _ = _›⟩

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
  apply Triple.of_ok opened; unfold openLocal
  set_option experimental.vcgen true in vcgen; simp_all [ReleaseAuthority.Provisioned]
  rcases ‹_ ∧ { registry := _ } = authority› with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem checked_store {binding : Binding}
    (ok : readBinding registry key s = .ok (some binding) t) :
    binding.key = key ∧ binding.selector = registry.client.store ∧ binding.storeDir = registry.storeDir.toString := by
  apply Triple.of_ok ok; unfold readBinding; set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true]

/-- The release path acquired and released the exclusive per-key lock
without waiting. Its surrounding directory lock still excludes new uses. -/
public def Idle (registry : Registry) (key : String) (s t : World) : Prop :=
  ∃ lock u v,
    IO.FS.Handle.mk (registry.usePath key) .append s = .ok lock u ∧
    lock.tryLock true u = .ok true v ∧ lock.unlock v = .ok () t

private theorem idle_iff : idle registry key s = .ok true t ↔ Idle registry key s t := by
  unfold idle; rw [IO.FS.withFile_eq]
  refine ⟨fun ok => by apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen; simp_all [Idle],
    fun ⟨_, _, _, opened, attempt, leave⟩ => (EIO.bind_of_ok _ opened).trans <|
      (EIO.bind_of_ok _ attempt).trans <| (EIO.bind_of_ok _ leave).trans (EIO.pure_eq _ t)⟩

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
  apply Triple.of_ok ok; unfold release retire; set_option experimental.vcgen true in (vcgen; simp_all)
  cases ‹PUnit›; obtain ⟨_, selector, namespaceEq⟩ := checked_store ‹readBinding _ _ _ = _›
  have hret := ‹retireRoots _ _ _ _ = _›; unfold retireRoots at hret
  obtain ⟨free, z, useCheck, hret⟩ := EIO.bind_ok hret
  cases free; · cases (EIO.pure_ok hret).1
  obtain ⟨existsAlready, q, checked, hret⟩ := EIO.bind_ok hret
  cases existsAlready
  · obtain ⟨_, _, wrote, rest⟩ := EIO.bind_ok hret
    obtain ⟨_, _, retired, done2⟩ := EIO.bind_ok rest; obtain ⟨_, rfl⟩ := EIO.pure_ok done2
    exact ⟨_, s, _, _, _, _, _, _, _, ‹Registry.checkHandle _ _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›,
      ‹IO.FS.Handle.lock _ _ _ = _›, ‹readBinding _ _ _ = _›, ‹Binding.handle _ = _›, selector,
      namespaceEq, idle_iff.mp useCheck, .inr ⟨q, checked, wrote⟩,
      (EIO.bind_of_ok _ retired).trans (EIO.pure_eq _ _), ‹IO.FS.Handle.unlock _ _ = _›⟩
  · obtain ⟨_, _, retired, done2⟩ := EIO.bind_ok hret; obtain ⟨_, rfl⟩ := EIO.pure_ok done2
    exact ⟨_, s, _, _, _, _, _, _, _, ‹Registry.checkHandle _ _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›,
      ‹IO.FS.Handle.lock _ _ _ = _›, ‹readBinding _ _ _ = _›, ‹Binding.handle _ = _›, selector,
      namespaceEq, idle_iff.mp useCheck, .inl checked,
      (EIO.bind_of_ok _ retired).trans (EIO.pure_eq _ _), ‹IO.FS.Handle.unlock _ _ = _›⟩

private theorem lock_run {α : Type} {x : IO α} {a : α}
    {lock : IO.FS.Handle} {u v w : World}
    (opened : IO.FS.Handle.mk (registry.directory / ".lock") .append s = .ok lock u)
    (enter : lock.lock true u = .ok () v) (body : x v = .ok a w)
    (leave : lock.unlock w = .ok () t) :
    registry.withLock x s = .ok a t := by
  unfold Registry.withLock; rw [IO.FS.withFile_eq]
  exact (EIO.bind_of_ok _ opened).trans <| (EIO.bind_of_ok _ enter).trans (EIO.tryFinally_ok_of body leave)

/-- A derivation root command passes the bare validated path to the
configured Nix store. There is no output selection or build capacity. -/
public theorem Registry.derivation_command {path : String} (drv : path.endsWith ".drv" = true)
    (registry : Registry) (link : System.FilePath) :
    let command := registry.rootCommand link path
    command.cmd = registry.nix.toString ∧
    command.args = #["--store", registry.client.store, "--option", "substitute", "false",
      "--option", "max-jobs", "0", "--option", "builders", "",
      "--extra-experimental-features", "nix-command", "build", "--out-link", link.toString, "--", path] := by
  unfold Registry.rootCommand; rw [ite_eq_left drv]; exact ⟨rfl, rfl⟩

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
  apply Triple.of_ok ok; unfold releaseAttached; set_option experimental.vcgen true in vcgen <;> simp_all
  · cases ‹PUnit›
    refine release_recorded ((EIO.bind_of_ok _ ‹Registry.checkHandle _ _ _ = _›).trans
      (lock_run ‹IO.FS.Handle.mk _ _ _ = _› ‹IO.FS.Handle.lock _ _ _ = _›
        ((EIO.bind_of_ok _ ‹readForHandle _ _ _ = .ok (some _) _›).trans ‹retire _ _ _ _ = _›)
        ‹IO.FS.Handle.unlock _ _ = _›))
  · cases ‹PUnit›
    exact ⟨_, s, _, _, _, _, ‹Registry.checkHandle _ _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›,
      ‹IO.FS.Handle.lock _ _ _ = _›, ‹readForHandle _ _ _ = _›, ‹Binding.attachment? _ = _›⟩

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
  unfold tryReleaseAttached; rw [IO.FS.withFile_eq]
  exact (EIO.bind_of_ok _ valid).trans <| (EIO.bind_of_ok _ opened).trans <|
    (EIO.bind_of_ok _ busy).trans (EIO.pure_eq _ t)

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
  apply Triple.of_ok ok; unfold tryReleaseAttached; rw [IO.FS.withFile_eq]
  set_option experimental.vcgen true in vcgen <;> simp_all
  cases ‹PUnit›; cases ‹PUnit›
  obtain ⟨keyEq, selector, dir⟩ := checked_store ‹readBinding _ _ _ = _›
  have hret := ‹retireRoots _ _ _ _ = _›
  refine ⟨_, _, _, _, _, _, _, ‹requireKey _ _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›,
    ‹IO.FS.Handle.tryLock _ _ _ = _›, ‹readBinding _ _ _ = _›, ‹Binding.attachment? _ = _›,
    selector, dir, hret, ?_, ‹IO.FS.Handle.unlock _ _ = _›⟩
  unfold retireRoots at hret; obtain ⟨free, z, useCheck, rest⟩ := EIO.bind_ok hret
  cases free; · cases (EIO.pure_ok rest).1
  rw [← keyEq]; exact ⟨z, idle_iff.mp useCheck⟩

/-- Both first release and retry need the complete retirement loop and
unlock. Seeing a pre-existing marker alone cannot justify an acknowledgement. -/
public theorem ReleaseAuthority.release_true_iff {authority : ReleaseAuthority} {handle : Handle} :
    authority.release handle s = .ok true t ↔ RecordedRelease authority handle s t := by
  refine ⟨release_recorded, ?_⟩
  rintro ⟨lock, start, u, v, w, z, x, y, binding, valid, opened, enter, read, identity,
    _, _, useCheck, marker, roots, leave⟩
  have matched : readForHandle authority.registry handle v = .ok (some binding) w := by
    unfold readForHandle; refine (EIO.bind_of_ok _ read).trans ?_
    simp only [Option.filter_some, beq_iff_eq, identity, ↓reduceIte]; exact EIO.pure_eq _ w
  obtain ⟨_, y', retire, done⟩ := EIO.bind_ok roots; obtain ⟨_, rfl⟩ := EIO.pure_ok done
  unfold release Hydra.Store.Retention.retire retireRoots
  have hRetireRoots : (do
      unless ← idle authority.registry handle.key do return false
      unless ← released authority.registry handle.key do writeRecord (authority.registry.tombstone handle.key) ""
      for index in [:binding.rootPaths.size] do retireLink (authority.registry.link handle.key index)
      return true : IO Bool) w = .ok true y' := by
    refine (EIO.bind_of_ok _ (idle_iff.mpr useCheck)).trans ?_
    rcases marker with previous | ⟨q, absent, wrote⟩
    · exact (EIO.bind_of_ok _ previous).trans <| (EIO.bind_of_ok _ retire).trans (EIO.pure_eq _ y')
    · exact (EIO.bind_of_ok _ absent).trans <| (EIO.bind_of_ok _ wrote).trans <|
        (EIO.bind_of_ok _ retire).trans (EIO.pure_eq _ y')
  exact (EIO.bind_of_ok _ valid).trans (lock_run opened enter ((EIO.bind_of_ok _ matched).trans
    ((EIO.bind_of_ok _ hRetireRoots).trans (by dsimp +zetaHave only; simp only [↓reduceIte]; exact EIO.pure_eq true y'))) leave)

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
  exact (EIO.bind_of_ok _ decoded).trans <| (EIO.bind_of_ok _ valid).trans <|
    lock_run opened enter ((EIO.bind_of_ok _ matched).trans <| (EIO.bind_of_ok _ marker).trans (EIO.pure_eq _ _)) leave

/-- A marked reference cannot be resumed by requesting a different
observation or different expected roots. This is a fresh read premise. -/
public theorem Registry.resumeReference_released {reference : ByteArray}
    (read : ReadReleased registry reference s t) (tag : String) (roots : Option (Array Artifact)) :
    registry.resumeReference reference tag roots s = .ok .released t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, decoded, valid, opened, enter, matched, marker, leave⟩ := read
  unfold resumeReference
  exact (EIO.bind_of_ok _ decoded).trans <| (EIO.bind_of_ok _ valid).trans <|
    lock_run opened enter ((EIO.bind_of_ok _ matched).trans <| (EIO.bind_of_ok _ marker).trans (EIO.pure_eq _ _)) leave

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
  unfold Registry.withLock; rw [IO.FS.withFile_eq]
  exact (EIO.bind_of_ok _ opened).trans <| (EIO.bind_of_ok _ enter).trans (EIO.tryFinally_error_of body leave)

/-- A selector mismatch is a hard error before either the marker check
or retirement. It is distinct from a missing handle. -/
public theorem ReleaseAuthority.release_conflict {authority : ReleaseAuthority} {handle : Handle}
    (conflict : SelectorConflict authority handle s t) :
    authority.release handle s =
      .error (IO.userError "retention binding conflicts with the configured registry") t := by
  obtain ⟨lock, start, u, v, w, raw, json, binding, checked, opened, enter, read,
    parsed, attachment, decoded, different, leave⟩ := conflict
  unfold release; refine (EIO.bind_of_ok _ checked).trans ?_
  apply lock_failure opened enter _ leave; apply EIO.bind_of_error; unfold readForHandle
  apply EIO.bind_of_error; unfold readBinding
  refine (EIO.bind_of_ok _ read).trans ?_; simp only [parsed]
  refine (EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨rfl, rfl⟩)).trans ?_
  obtain ⟨obj, rfl⟩ : ∃ obj, json = .obj obj := by
    cases json with
    | obj obj => exact ⟨obj, rfl⟩
    | _ =>
      simp [Lean.fromJson?, instFromJsonBinding.fromJson, Lean.Json.getObjValAs?, Lean.Json.getObjValD,
        Option.getD, Except.toOption, Lean.Json.getObjVal?, Lean.Json.getStr?, Bind.bind,
        Except.bind, Except.mapError, throw] at decoded
  refine (EIO.bind_of_ok _ (IO.ofExcept_ok_iff (a := (obj, binding)) |>.mpr ⟨?_, rfl⟩)).trans ?_
  · unfold Hydra.Config.decodeObj
    simp only [Lean.Json.getObj?, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept]
    cases hGet : obj.get? "attachment" with
    | none => simp [Hydra.Config.Validate.ofExcept, decoded]; rfl
    | some value =>
      obtain ⟨_, hStr⟩ := attachment value (by simp [Lean.Json.getObjVal?, hGet, pure, Except.pure])
      simp [hStr, Hydra.Config.Validate.ofExcept, decoded]; rfl
  · dsimp +zetaHave only; simp [different]; exact EIO.bind_of_error _ (EIO.throw_eq _ w)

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
  unfold release; refine ⟨fun ok => ?_, ?_⟩
  · apply Triple.of_ok ok; unfold retire; set_option experimental.vcgen true in (vcgen; simp_all)
    cases ‹PUnit›; exact ⟨_, s, _, _, _, _, ‹Registry.checkHandle _ _ _ = _›,
      ‹IO.FS.Handle.mk _ _ _ = _›, ‹IO.FS.Handle.lock _ _ _ = _›, ‹readBinding _ _ _ = _›,
      by simpa using ‹∀ (b : Binding), _ = some b → ¬b.handle = handle›, ‹IO.FS.Handle.unlock _ _ = _›⟩
  · rintro ⟨lock, start, u, v, w, current, validHandle, opened, enter, read, miss, leave⟩
    have absent : readForHandle authority.registry handle v = .ok none w := by
      unfold readForHandle; refine (EIO.bind_of_ok _ read).trans ?_
      rw [Option.filter_eq_none_iff.mpr (by simpa using miss)]; exact EIO.pure_eq none w
    exact (EIO.bind_of_ok _ validHandle).trans <|
      lock_run opened enter ((EIO.bind_of_ok _ absent).trans (EIO.pure_eq false w)) leave

end Hydra.Store.Retention

namespace Hydra.Store.NamedReceipt.Handoff

open Retention
open Hydra.WP Std.WP

variable {claim : Claim} {registry : Registry} {origin : Nix.Client}
  {s u v t : World} {tag : String} {reference : ByteArray}

/-- The invocation generated its own observation tag. This does not
require tags to be unique, nor does tag equality identify a call. -/
@[expose] public def Tagged (s : World) (tag : String) (u : World) : Prop :=
  ∃ bytes, IO.getRandomBytes 16 s = .ok bytes u ∧
    tag = (Lean.toJson (bytes.data.map UInt8.toNat)).compress

private theorem tag_iff : Tagged s tag u ↔ freshTag s = .ok tag u := by
  unfold freshTag Tagged; simp only [EIO.bind_ok_iff, EIO.pure_ok_iff]
  exact ⟨fun ⟨b, r, h⟩ => ⟨b, u, r, h.symm, rfl⟩, fun ⟨b, _, r, h, ht⟩ => ⟨b, ht ▸ r, h.symm⟩⟩

/-- A found reference whose live read reports release does not enter
the transfer and installation branch. -/
public theorem receive_released
    (destination : registry.destination = claim.destination)
    (fresh : Tagged s tag u)
    (lookup : registry.lookupReference claim.key u = .ok (some reference) v)
    (seen : registry.observeReference reference tag v = .ok .released t) :
    receive claim registry origin s =
      .error (IO.userError "destination retention is not active") t := by
  have fresh := tag_iff.mp fresh
  simp only [receive, checked, destination, beq_self_eq_true, ite_true, bind_assoc,
    EIO.bind_of_ok _ fresh, EIO.bind_of_ok _ lookup, EIO.bind_of_ok _ seen]
  exact EIO.bind_throw_eq _ _ t

/-- A matching historical record alone cannot support an observation. -/
public theorem observe_inactive {expected : String} {state : Observation}
    (destination : registry.destination = claim.destination)
    (matched : registry.matchesReference claim.key expected.toUTF8 #[claim.root] s = .ok true u)
    (fresh : Tagged u tag v)
    (seen : registry.observeReference expected.toUTF8 tag v = .ok state t)
    (inactive : state = .released ∨ state = .pending ∨ state = .missing) :
    observe claim registry expected s =
      .error (IO.userError "destination retention is not active") t := by
  have fresh := tag_iff.mp fresh
  simp only [observe, checked, destination, beq_self_eq_true, Bool.and_true, ite_true, bind_assoc,
    EIO.bind_of_ok _ matched, EIO.bind_of_ok _ fresh, EIO.bind_of_ok _ seen]
  rcases inactive with rfl | rfl | rfl <;> exact EIO.bind_throw_eq _ _ t

private theorem receive_active {result : Confirmed claim}
    (destination : registry.destination = claim.destination)
    (fresh : Tagged s tag u)
    (lookup : registry.lookupReference claim.key u = .ok (some reference) v)
    (seen : registry.observeReference reference tag v = .ok (.retained result.retained) t)
    (directory : result.retained.handle.directory = registry.directory.toString) :
    receive claim registry origin s = .ok result t := by
  have fresh := tag_iff.mp fresh
  simp only [receive, checked, destination, beq_self_eq_true, ite_true, bind_assoc,
    EIO.bind_of_ok _ fresh, EIO.bind_of_ok _ lookup, EIO.bind_of_ok _ seen, confirm]
  rw [dite_eq_left ⟨result.key, result.destination, result.roots, result.exactMetadata⟩, pure_bind]
  change ((if result.retained.handle.directory = registry.directory.toString ∧ true = true
      then pure result else throw (IO.userError "destination retention reference mismatch")) : IO _) t = _
  rw [ite_eq_left ⟨directory, rfl⟩]; exact EIO.pure_eq result t

private theorem capture_scope {binding : Binding} {receipt : PublicationEvidence.Receipt}
    (h : Retention.capture registry binding tag s = .ok receipt t) :
    receipt.scope = ⟨registry.destination, tag, registry.storeDir⟩ ∧
    ∃ a, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ receipt.roots
      (some binding.table) a = .ok receipt t := by
  unfold Retention.capture at h; obtain ⟨_, _, _, captured⟩ := EIO.bind_ok h
  obtain ⟨scope, _, roots⟩ := PublicationEvidence.capture_result captured
  exact ⟨scope, _, by rw [roots]; exact captured⟩

/-- Recover the handle and the actual destination capture from a successful
registry observation. The input reference may have a noncanonical encoding. -/
public theorem active_capture {current : Retained}
    (h : registry.observeReference reference tag s = .ok (.retained current) t) :
    Handle.decodeReference reference = .ok current.handle ∧
      ∃ a b, PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ current.observation.roots
        (some current.original) a = .ok current.observation b := by
  apply Triple.of_ok h; unfold Registry.observeReference Registry.observe observeWith Retention.receipt
  set_option experimental.vcgen true in vcgen <;> simp_all
  · cases ‹{ handle := _, original := _, observation := _, exactMetadata := _ } = current›; rfl
  · cases ‹{ handle := _, original := _, observation := _, exactMetadata := _ } = current›
    rcases capture_scope ‹Retention.capture _ _ _ _ = _› with ⟨_, a, run⟩; exact ⟨a, _, run⟩

/-- A returned but undelivered first result is enough. If the retry finds
the same reference and verifies the selected closure again, it needs no
further work from its transfer source. The tag comes from this retry. -/
public theorem receive_retry {first : Confirmed claim} {old before after}
    {current : Retained}
    (returned : receive claim registry old before = .ok first after)
    (canonical : Handle.decodeReference (answer first).reference = .ok first.retained.handle)
    (destination : registry.destination = claim.destination)
    (fresh : Tagged s tag u)
    (lookup : registry.lookupReference claim.key u = .ok (some (answer first).reference) v)
    (seen : registry.observeReference (answer first).reference tag v = .ok (.retained current) t)
    (roots : current.observation.roots = #[claim.root])
    (metadata : PublicationEvidence.sameMetadata claim.table current.observation.table = true) :
    ∃ result : Confirmed claim, result.retained = current ∧
      (∀ source, receive claim registry source s = .ok result t) ∧
      Corresponds (request claim registry none) (answer result) ∧
      (answer result).reference = (answer first).reference ∧
      (answer result).tag = tag := by
  obtain ⟨decoded, a, b, ran⟩ := active_capture seen
  have same := Except.ok.inj (decoded.symm.trans canonical)
  have dir : current.handle.directory = registry.directory.toString := by
    rw [same]; exact congrArg Subject.directory (Protocol.ReceiptHandoff.delivered_iff.mp (receive_returns returned).1).1
  let result : Confirmed claim := ⟨current, same ▸ first.key, same ▸ first.destination, roots, metadata⟩
  have replay (source) : receive claim registry source s = .ok result t :=
    receive_active destination fresh lookup seen dir
  exact ⟨result, rfl, replay, receive_returns (replay old), congrArg Handle.reference same,
    congrArg PublicationEvidence.Scope.observation (PublicationEvidence.capture_result ran).1⟩

/-- An actual successful local observation matched the historical binding
and performed a registry read for the tag carried in the new reply. -/
public theorem observe_active {expected : String} {result : Confirmed claim}
    (h : observe claim registry expected s = .ok result t) :
    ∃ u v tag, registry.matchesReference claim.key expected.toUTF8 #[claim.root] s = .ok true u ∧
      Tagged u tag v ∧ registry.observeReference expected.toUTF8 tag v =
        .ok (.retained result.retained) t ∧ (answer result).tag = tag := by
  apply Triple.of_ok h; unfold NamedReceipt.observe checked confirm
  set_option experimental.vcgen true in vcgen; subst_vars; simp_all only [Bool.and_eq_true]
  obtain ⟨_, _, _, run⟩ := active_capture ‹Registry.observeReference _ _ _ _ = _›
  exact ⟨_, _, _, rfl, tag_iff.mpr ‹freshTag _ = _›, ‹Registry.observeReference _ _ _ _ = _›,
    congrArg PublicationEvidence.Scope.observation (PublicationEvidence.capture_result run).1⟩

/-- Compare a successful local recheck with an earlier confirmation for
the same worker claim. Recovery of the earlier selection needs exactly
the pinned reference and receiving scope below. Neither confirmation
establishes a continuous pin or the identity of the physical receiver. -/
public theorem recheck_recovery_iff {json : Lean.Json} {result : Confirmed claim}
    (first : Confirmed claim)
    (h : recheck claim registry json s = .ok result t) :
    ∃ saved : Saved claim registry json, checkSaved claim registry json = .ok saved ∧
      (∃ u v, registry.matchesReference claim.key saved.reference.toUTF8 #[claim.root] s =
        .ok true u ∧ Tagged u (answer result).tag v ∧
        registry.observeReference saved.reference.toUTF8 (answer result).tag v =
          .ok (.retained result.retained) t) ∧
      (PublicationRecovery.checkRecovery first.retained.observation claim.key
        (answer first).reference (answer result).tag result.retained = true ↔
        saved.ack.reference = (answer first).reference ∧
        registry.destination = first.retained.observation.scope.destination ∧
        registry.storeDir = first.retained.observation.scope.storeDir ∧
        registry.client.store = first.retained.observation.selector) := by
  obtain ⟨saved, checked, _, _, pinned⟩ := recheck_returns h
  unfold recheck at h; rw [checked] at h
  obtain ⟨u, v, tag, matched, generated, seen, label⟩ := observe_active h
  obtain ⟨_, _, _, capture⟩ := active_capture seen
  obtain ⟨scope, selector, _⟩ := PublicationEvidence.capture_result capture
  have rows : PublicationEvidence.sameMetadata first.retained.observation.table result.retained.original = true :=
    decide_eq_true <| ((of_decide_eq_true first.exactMetadata).symm.trans
      (of_decide_eq_true result.exactMetadata)).trans (of_decide_eq_true result.retained.exactMetadata).symm
  refine ⟨saved, checked, ⟨u, v, matched, label ▸ ⟨generated, seen⟩⟩, ?_⟩
  change result.retained.handle.reference = saved.ack.reference at pinned
  simp only [PublicationRecovery.checkRecovery, decide_eq_true_eq, result.key, pinned,
    result.destination, ← saved.bound.2.2.2, scope, selector, label, first.roots, result.roots,
    rows, and_self, true_and, and_true, and_self_left]

private theorem finished_capture {binding : Binding} {prior : PublicationEvidence.Receipt}
    {retained : Retained}
    (h : finish registry binding.handle binding prior s = .ok retained t)
    (earlier : ∃ x y, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ prior.roots
      (some binding.table) x = .ok prior y) :
    ∃ x y, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ retained.observation.roots
      (some retained.original) x = .ok retained.observation y := by
  obtain ⟨x, y, previous⟩ := earlier; unfold finish at h
  obtain ⟨_, _, _, h⟩ := EIO.bind_ok h; obtain ⟨installed, _, _, h⟩ := EIO.bind_ok h
  apply Triple.of_ok h; unfold receipt; set_option experimental.vcgen true in vcgen <;> simp_all
  · subst_vars; rw [(PublicationEvidence.capture_result previous).1] at *
    rcases capture_scope ‹Retention.capture _ _ _ _ = _› with ⟨_, a, actual⟩; exact ⟨a, _, actual⟩
  · subst_vars; exact ⟨x, y, previous⟩

private theorem prepared_capture {key : String} {binding : Binding}
    {table : PublicationEvidence.Table} {retained : Retained}
    (h : prepareLocked registry key binding table tag
      (fun durable before => finish registry durable.handle durable before) s = .ok retained t) :
    ∃ x y, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩
      retained.observation.roots (some retained.original) x = .ok retained.observation y := by
  apply Triple.of_ok h; unfold prepareLocked; set_option experimental.vcgen true in vcgen
  all_goals
    subst_vars; refine finished_capture ‹finish _ _ _ _ _ = _› ?_
    rcases capture_scope ‹Retention.capture _ _ _ _ = _› with ⟨_, a, actual⟩; exact ⟨a, _, actual⟩

/-- A successful installation or retry observed the original binding at
this registry. A fresh pin triggers another capture after registration.
An existing pin can use the capture from this invocation's preparation. -/
public theorem ensure_capture {key : String} {attachment : Option String}
    {evidence : PublicationEvidence.Receipt} {retained : Retained}
    (h : registry.ensure key evidence attachment s = .ok retained t) :
    ∃ x y, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, evidence.scope.observation, registry.storeDir⟩
      retained.observation.roots (some retained.original) x = .ok retained.observation y := by
  apply Triple.of_ok h; unfold Registry.ensure prepareBinding
  set_option experimental.vcgen true in (vcgen; simp_all)
  exact prepared_capture ‹prepareLocked _ _ _ _ _ _ _ = _›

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
  apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen
  rename_i result _ hrec _ _ hret _ ht; subst ht
  obtain ⟨saved, checked, _, _, pinned⟩ := recheck_returns hrec
  have hcur := hrec; unfold recheck at hcur; rw [checked] at hcur
  obtain ⟨_, _, _, _, _, seen, tag⟩ := observe_active hcur
  obtain ⟨_, guard⟩ := Registry.withRetained_guarded hret
  refine ⟨saved, result, _, checked, hrec, pinned, by simpa [result.roots, tag] using (active_capture seen).2,
    GuardedBy.map guard fun _ _ h => ?_⟩
  apply Triple.of_ok h; set_option experimental.vcgen true in (vcgen; simp_all)
  exact ReleaseAuthority.release_recorded ‹_›

end Hydra.Store.NamedReceipt.Handoff
