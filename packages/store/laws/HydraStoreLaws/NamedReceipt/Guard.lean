module

public import HydraStore.Retention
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

local instance : LawfulBEq Artifact where
  rfl := by intro a; cases a; simp [BEq.beq, instBEqArtifact.beq]
  eq_of_beq := by intro a b h; cases a; cases b; simpa [BEq.beq, instBEqArtifact.beq] using h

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
public def Guarded (registry : Registry) (key : String) (retained : Retained)
    (handoff : IO Unit) (s t : World) : Prop :=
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
    handoff z = .ok () a ∧ lock.unlock a = .ok () t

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


/-- The exact release either observed a marker or recorded one before it
retired the root names in that binding, still within the registry lock. -/
public def RecordedRelease (authority : ReleaseAuthority) (handle : Handle)
    (s t : World) : Prop :=
  let registry := authority.registry
  ∃ lock start u v w x y binding,
    registry.checkHandle handle s = .ok () start ∧
    IO.FS.Handle.mk (registry.directory / ".lock") .append start = .ok lock u ∧
    lock.lock true u = .ok () v ∧
    readBinding registry handle.key v = .ok (some binding) w ∧
    binding.handle = handle ∧
    (released registry handle.key w = .ok true x ∨
      ∃ q, released registry handle.key w = .ok false q ∧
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
    obtain ⟨existsAlready, q, checked, body⟩ := EST.bind_ok.mp body
    cases existsAlready
    · obtain ⟨_, _, wrote, rest⟩ := EST.bind_ok.mp body
      obtain ⟨_, _, retired, done⟩ := EST.bind_ok.mp rest
      cases done
      exact ⟨lock, start, u, v, w, _, _, binding, validHandle, opened, enter, original,
        identity, .inr ⟨q, checked, wrote⟩, EST.bind_ok.mpr ⟨_, _, retired, rfl⟩, leave⟩
    · obtain ⟨_, _, retired, done⟩ := EST.bind_ok.mp body
      cases done
      exact ⟨lock, start, u, v, w, _, _, binding, validHandle, opened, enter, original,
        identity, .inl checked, EST.bind_ok.mpr ⟨_, _, retired, rfl⟩, leave⟩

end Hydra.Store.Retention
