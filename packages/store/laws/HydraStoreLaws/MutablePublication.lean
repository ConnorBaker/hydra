module

public import HydraStore.MutablePublication
public import HydraStoreLaws.NamedReceipt.Guard
public import HydraStoreLaws.PublicationEvidence.Capture
import all HydraStore.MutablePublication
import all HydraStore.Retention
import all HydraStoreLaws.NamedReceipt.Guard
import all Init.System.ST
import HydraFoundation.EST

namespace Hydra.Store.MutablePublication

open Hydra.Store Hydra.Store.Retention Hydra.Fencing

local notation "World" => ST.Internal.Void IO.RealWorld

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
  split at ok <;> try cases ok
  obtain ⟨raw, _, read, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨saved, _, decoded, ok⟩ := EST.bind_ok.mp ok
  dsimp only at ok
  split at ok <;> cases ok
  have same : (encode registry id ⟨saved.epoch, saved.visible⟩ == raw) = true := by assumption
  rw [eq_of_beq same]
  cases h : Lean.Json.parse raw >>= Lean.fromJson? (α := Record) <;> rw [h] at decoded <;> cases decoded
  exact read

private theorem commit_exact (ok : commit registry id q retained s = .ok () t) :
    Commit registry id q retained s t := by
  unfold commit at ok
  obtain ⟨before, _, read, rest⟩ := EST.bind_ok.mp ok
  dsimp only at rest
  split at rest <;> try cases rest
  have gate : q.accept id Release.rank before := by assumption
  obtain ⟨destination, epoch, incumbent, newer⟩ := (Update.accept_iff ..).mp gate
  rw [(Update.committed gate).1] at rest
  obtain ⟨_, _, checked, written⟩ := EST.bind_ok.mp rest
  obtain ⟨live, _, observed, done⟩ := EST.bind_ok.mp checked
  cases done
  unfold writeRecord at written
  obtain ⟨_, _, staged, renamed⟩ := EST.bind_ok.mp written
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
  split at ok <;> try cases ok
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

end Hydra.Store.MutablePublication
