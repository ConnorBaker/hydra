module

public import HydraDeliveryLaws.NamedDelivery.Journal
public import HydraDeliveryLaws.ManagedPublication.Reclaim
public import HydraStoreLaws.PublicationRefinement.Joint.Interval
import all HydraDeliveryLaws.ManagedPublication.Reclaim
import all HydraStore.Retention
import all HydraStore.NamedReceipt.Handoff
import all HydraStore.PublicationEvidence
import all Init.System.ST
import all Init.System.IO

namespace Hydra.Controller.NamedDelivery.Postgres.Journal

open Hydra.Store Retention PublicationEvidence PublicationRefinement.Joint
local notation "World" => ST.Internal.Void IO.RealWorld

/-- The receiver checked its own link immediately before acquiring shared
use under the registry lock. The source retirement finished before unlock. -/
public def RootedRelease (receiver : Registry) (held : Retained) (root : Artifact)
    (authority : ReleaseAuthority) (source : Handle) (s t : World) : Prop :=
  let key := held.handle.key
  ∃ lock u v w x,
    requireKey key s = .ok () u ∧
    IO.FS.Handle.mk (receiver.directory / (key ++ ".use")) .append u = .ok lock v ∧
    GuardedBy receiver key held (fun z a =>
      (∃ y, ManagedPublication.RootReport receiver key root.path y z) ∧
      lock.tryLock false z = .ok true a) v w ∧
    RecordedRelease authority source w x ∧ lock.unlock x = .ok () t

variable {j : Journal} {scope : Scope} {pin : ReleasePin} {receiver : Registry}
  {authority : ReleaseAuthority} {s t : World}

/-- A successful journal handoff needs a second root check under the
receiver lock even if a previous read verified an identical closure. -/
public theorem releaseSource_rooted
    (ok : j.releaseSource scope pin receiver authority s = .ok () t) :
    ∃ held : Retained, ∃ tag c b,
      held.handle.reference = pin.reference.toUTF8 ∧
      held.observation.roots = #[scope.artifact] ∧
      held.observation.scope = ⟨receiver.destination, tag, receiver.storeDir⟩ ∧
      held.observation.selector = receiver.client.store ∧
      VerifiedRead receiver tag held c ∧
      RootedRelease receiver held scope.artifact authority pin.source b t := by
  obtain ⟨_, _, claim, result, _, _, _, _, _, _, _, _, _, _, _, rechecked, ref, roots, _, read, use⟩ :=
    releaseSource_checked ok
  obtain ⟨_, _, ⟨_, _, _, _, seen⟩, _⟩ :=
    NamedReceipt.Handoff.recheck_recovery_iff result rechecked
  obtain ⟨_, _, _, capture⟩ := NamedReceipt.Handoff.active_capture seen
  obtain ⟨route, selector, _⟩ := PublicationEvidence.capture_result capture
  rw [← result.key] at use
  obtain ⟨lock, u, v, w, x, validKey, file, guard, action, unlock⟩ := use
  obtain ⟨dir, start, i, k, l, m, n, z, a, binding, valid, opened, entered, found, bound, active,
    matched, table, registered, taken, left⟩ := guard
  refine ⟨result.retained, _, _, _, ref, roots, route, selector, read,
    lock, u, v, w, x, validKey, file, ?_, action, unlock⟩
  refine ⟨dir, start, i, k, l, m, n, z, a, binding, valid, opened, entered, found, bound, active,
    matched, table, registered, ⟨⟨n, ?_⟩, taken⟩, left⟩
  rw [roots] at matched
  rw [← bound]
  exact ManagedPublication.report (ManagedPublication.single matched registered)

open Availability
local notation "View" => JobPublication.DestinationObservation Artifact String

/-- Interpret cuts from shared acquisition through source retirement.
The deployment identifies the reported registration at the first cut,
ties exclusive probes to actual changes and enforces OS lock exclusion.
Even an interrupted root removal needs its exclusive probe. -/
public theorem RootedRelease.interval {held : Retained} {root : Artifact} {source : Handle}
    {tag : String} {c : World}
    (guard : RootedRelease receiver held root authority source s t)
    (one : held.observation.roots = #[root])
    (read : VerifiedRead receiver tag held c)
    (views : String → Nat → View) (last : Nat)
    (registered : Nat → System.FilePath → Option Artifact)
    (exclusive : Nat → System.FilePath → Prop)
    (meaning : Interprets receiver tag held c (views held.observation.scope.destination 0))
    (physical : ∀ lock u v w x,
      IO.FS.Handle.mk (receiver.directory / (held.handle.key ++ ".use")) .append u = .ok lock v →
      GuardedBy receiver held.handle.key held (fun z a =>
        (∃ y, ManagedPublication.RootReport receiver held.handle.key root.path y z) ∧
        lock.tryLock false z = .ok true a) v w →
      RecordedRelease authority source w x → lock.unlock x = .ok () t →
      registered 0 (receiver.directory / (held.handle.key ++ ".root-0")) = some root ∧
      ∀ i < last, ¬ exclusive i (receiver.directory / (held.handle.key ++ ".use")))
    (loss : ∀ i < last, registered i (receiver.directory / (held.handle.key ++ ".root-0")) = some root →
      registered (i+1) (receiver.directory / (held.handle.key ++ ".root-0")) ≠ some root →
      exclusive i (receiver.directory / (held.handle.key ++ ".use")))
    (collector : let atCut := views held.observation.scope.destination
      ∀ i < last, ∀ link pin, registered i link = some pin →
        ∀ a, Relation.ReflTransGen (atCut i).resolved.refersTo pin a →
          (atCut i).resolve a.path = some a →
          (atCut (i+1)).resolve a.path = some a ∧
            (atCut i).references a = (atCut (i+1)).references a) :
    let atCut := views held.observation.scope.destination
    (∀ i ≤ last, registered i (receiver.directory / (held.handle.key ++ ".root-0")) = some root ∧
      Present held.observation (atCut i)) ∧
    ((promise held.observation last).kept (fun dest i => (views dest i).resolved) ↔
      ∀ i < last, ∀ a ∈ required held.observation, a ∈ (atCut i).accepted →
        a ∈ (atCut (i+1)).accepted) := by
  intro atCut
  obtain ⟨lock, u, v, w, x, _, opened, guarded, action, unlocked⟩ := guard
  obtain ⟨initial, locks⟩ := physical lock u v w x opened guarded action unlocked
  have intact : ∀ i ≤ last, registered i (receiver.directory / (held.handle.key ++ ".root-0")) = some root := by
    intro i hi
    induction i with
    | zero => exact initial
    | succ i ih =>
      by_contra lost
      exact locks i hi
        (loss i hi (ih (Nat.le_of_succ_le hi)) lost)
  have step : ∀ i < last, Protected {a | a ∈ held.observation.roots} {root}
      (atCut i) (atCut (i+1)) := by
    intro i hi
    constructor
    · intro a ha
      rw [one, Set.mem_ofPred_eq, Array.mem_singleton] at ha
      exact (mem_referenceClosure ..).mpr ⟨root, rfl, ha ▸ .refl⟩
    · intro a ha
      obtain ⟨pin, rfl, path⟩ := (mem_referenceClosure ..).mp ha
      exact collector i hi _ _ (intact i (Nat.le_of_lt hi)) a path
  obtain ⟨all, trust⟩ := kept_iff (receipt := held.observation) views last (fun _ => {root})
    (read.coherent meaning) step
  exact ⟨fun i hi => ⟨intact i hi, all i hi⟩, trust⟩

end Hydra.Controller.NamedDelivery.Postgres.Journal
