module

public import HydraNixExecution.ExecutionAuthority
public import HydraWorkerLaws.ExecutionAuthority.Retirement
public import HydraNixExecution.NixExecutionBoundary
public import HydraWorkerLaws.RemoteExecution
import HydraFoundation.EST
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorkerFilesystem.ExecutionBoundary
import all HydraNixExecution.NixExecutionBoundary
import all Init.System.ST
import all Init.System.IO

/-! A positive managed retirement reply may reuse an earlier recording.
Distinguish a protected decision preventing handoff from a retained join.
The effect of the protected directory on actual work remains external. -/

namespace Hydra.Agent.NixExecutionBoundary

open Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary
open Hydra.Agent.Recovery Hydra.Agent.Control
open Hydra.Agent.RemoteExecution

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Adapter" => ManagedExecution UInt64 UInt64 String Store.Realization.Bundle
local notation "Run" => SupervisedExecution.Binding UInt64 UInt64 String

/-- A physical execution directory and a complete requested grant.
The initial absence check may have raced with either admission or prevention. -/
public def Observed (dir : Boundary) (h : DispatchHandle) (q : Quiescence) : Prop :=
  let grant : Binding := ⟨h.key, h.dispatch⟩
  q.identity = dir.identity grant ∧
  ∃ path s a prior b u v bytes,
    dir.decisionFile grant s = .ok path a ∧ readIfPresent path a = .ok prior b ∧
    (if prior.isNone then
        discard <| dir.decide path (grant.record "prevented-before-launch").toUTF8
      else pure ()) b = .ok () u ∧
    readIfPresent path u = .ok (some bytes) v ∧
    ((bytes = (grant.record "prevented-before-launch").toUTF8 ∧
      q.evidence = "prevented-before-launch") ∨
     ((bytes = (grant.record "admitted").toUTF8 ∨ bytes = grant.admission.toUTF8) ∧
      (∃ result w, dir.readJoined grant path bytes v = .ok (some result) w) ∧
      q.evidence = "whole-action-joined"))

variable {dir : Boundary} {h : DispatchHandle} {q : Quiescence} {s t : Token}

/-- A Nix retirement names its boundary occurrence and distinguishes
permanent prevention from a checked join, even without retained output. -/
public theorem Observed.classify (seen : Observed dir h q) :
    q.identity = dir.identity ⟨h.key, h.dispatch⟩ ∧
      (q.evidence = "prevented-before-launch" ∨ q.evidence = "whole-action-joined") := by
  obtain ⟨same, _, _, _, _, _, _, _, _, _, _, _, _, either⟩ := seen
  exact ⟨same, either.imp And.right (fun joined => joined.2.2)⟩

private theorem admission_of_join {path grant bytes result}
    (ok : dir.readJoined grant path bytes s = .ok (some result) t) :
    bytes = (grant.record "admitted").toUTF8 ∨ bytes = grant.admission.toUTF8 := by
  unfold Boundary.readJoined at ok
  split at ok
  · rename_i accepted
    simpa using accepted
  · cases ok

/-- A positive retirement re-reads the winning decision even if it attempted
to install prevention. A missing decision or missing join cannot suffice. -/
public theorem observed_of_retire
    (ok : dir.retire ⟨h.key, h.dispatch⟩ s = .ok (some q) t) :
    Observed dir h q := by
  unfold Boundary.retire at ok
  obtain ⟨path, a, resolved, rest⟩ := Hydra.EST.bind_ok.mp ok
  dsimp only at rest
  obtain ⟨prior, b, first, next⟩ := Hydra.EST.bind_ok.mp rest
  split at next
  case' isTrue missing =>
    obtain ⟨_, u, tried, read⟩ := Hydra.EST.bind_ok.mp next
  case' isFalse present =>
    let u := b
    have read := next
  all_goals
    obtain ⟨bytes, v, decision, branch⟩ := Hydra.EST.bind_ok.mp read
    cases bytes with
    | none => cases branch
    | some bytes =>
      dsimp only at branch
      split at branch
      · rename_i same
        cases branch
        refine ⟨rfl, path, s, a, prior, b, u, t, bytes, resolved, first, ?_, decision, .inl ⟨eq_of_beq same, rfl⟩⟩
        split <;> first | assumption | rfl | contradiction
      · obtain ⟨joined, w, checked, done⟩ := Hydra.EST.bind_ok.mp branch
        cases joined with
        | none => cases done
        | some result =>
          cases done
          refine ⟨rfl, path, s, a, prior, b, u, v, bytes, resolved, first, ?_, decision, .inr ⟨admission_of_join checked, ⟨result, t, checked⟩, rfl⟩⟩
          split <;> first | assumption | rfl | contradiction

/-- The callback actually installed by the Linux worker consults the
reopened directory at this binding. This holds in either retention mode. -/
public theorem observed_of_open {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {adapter : Adapter} {a b : Token} {id : ExecutionIdentity}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (ok : adapter.quiesce id h s = .ok (some q) t) :
    ∃ dir u v, Boundary.reopen config.directory u = .ok dir v ∧
      id = q.identity ∧ Observed dir h q := by
  unfold openExecution at opened
  obtain ⟨_, u, _, rest⟩ := Hydra.EST.bind_ok.mp opened
  obtain ⟨dir, v, reopened, done⟩ := Hydra.EST.bind_ok.mp rest
  cases done
  dsimp only [Boundary.managed] at ok
  obtain ⟨_, w, _, checked⟩ := Hydra.EST.bind_ok.mp ok
  split at checked
  · rename_i same
    have observed := observed_of_retire (h := h) checked
    exact ⟨dir, u, b, reopened, same.trans observed.1.symm, observed⟩
  · cases checked

/-- Issuance by a managed Nix adapter for this full grant. A journal may
remember a call by a worker that has since been replaced. -/
@[expose] public def Issued (h : DispatchHandle) (q : Quiescence) : Prop :=
  ∃ config resolve protect a b adapter u v,
    openExecution config resolve protect a = .ok adapter b ∧
    adapter.quiesce q.identity h u = .ok (some q) v

local notation "Log" => ManagedJournal UInt64 UInt64 String
local notation "Launches" => Journal UInt64 UInt64 String

/-- The receipt was read from the managed journal or accepted there after
the claim was retired. A fresh write need not be the first write. -/
@[expose] public def Logged (launches : Launches) (journal : Log) (adapter : Adapter) (h : DispatchHandle) (v : Token)
    (q : Quiescence) : Prop :=
  ∃ u, journal.read h.key h.dispatch v = .ok (some ⟨q.identity, some q.evidence⟩) u ∨
    (journal.read h.key h.dispatch v = .ok (some ⟨q.identity, none⟩) u ∧
      ∃ x y z, launches.retire h.key h.dispatch u = .ok .claimed x ∧
        adapter.quiesce q.identity h x = .ok (some q) y ∧
        journal.recordQuiet h.key h.dispatch q y = .ok true z)

variable {Decision : Type} {worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {journal : Log} {launches : Launches} {adapter : Adapter} {v : Token}

/-- Only the replay branch needs a provenance law for a prior receipt.
The live branch recovers issuance from the worker's own callback. -/
public theorem confirmed {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b : Token}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter)
    (pending : worker.PendingConfirmation h s v)
    (ok : worker.confirmQuiescence h s = .ok (some .quiescent) t)
    (prior : ∀ ref u, journal.read h.key h.dispatch v =
      .ok (some ⟨adapter.identity h, some ref⟩) u → Issued h ⟨adapter.identity h, ref⟩) :
    ∃ ref, let receipt : Quiescence := ⟨adapter.identity h, ref⟩
           Logged launches journal adapter h v receipt ∧ ∃ dir, Observed dir h receipt := by
  have origin : ∀ q, Issued h q → ∃ dir, Observed dir h q := by
    rintro q ⟨_, _, _, _, _, _, _, _, init, callback⟩
    obtain ⟨dir, _, _, _, _, seen⟩ := observed_of_open init callback
    exact ⟨dir, seen⟩
  obtain ⟨⟨id, evidence⟩, u, read, same, witness⟩ := route.quiet pending ok
  dsimp only at same witness
  subst id
  rcases witness with already | ⟨noneYet, x, ⟨id, ref⟩, y, z, retired, call, exactId, written⟩
  · cases evidence with
    | none => cases already
    | some ref => exact ⟨ref, ⟨u, .inl read⟩, origin _ (prior ref u read)⟩
  · dsimp only at exactId
    subst id evidence
    exact ⟨ref, ⟨u, .inr ⟨read, x, y, z, retired, call, written⟩⟩,
      origin _ ⟨config, resolve, protect, a, b, adapter, x, y, opened, call⟩⟩

/-- Interpret the observations of this confirmation against the same run.
The provider must establish a single protected decision history across
aliases and a lasting fence for each delegated route by the confirmation
cut. The directory name and the ledger pin cannot supply that guarantee. -/
public theorem confirmed_quiet {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b : Token}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter)
    (pending : worker.PendingConfirmation h s v)
    (ok : worker.confirmQuiescence h s = .ok (some .quiescent) t)
    (prior : ∀ ref u, journal.read h.key h.dispatch v =
      .ok (some ⟨adapter.identity h, some ref⟩) u → Issued h ⟨adapter.identity h, ref⟩)
    {Route Work : Type*} (history : Run → History Route Work) (cut : Nat)
    (physical : ∀ q dir, Logged launches journal adapter h v q → Observed dir h q →
      (history ⟨q.identity, h⟩).Drain cut) :
    ∀ effect ≥ cut, ((history ⟨adapter.identity h, h⟩).actual effect).outstanding = ∅ := by
  obtain ⟨ref, logged, dir, seen⟩ := confirmed opened route pending ok prior
  exact History.quiet (physical _ dir logged seen)

/-- Even an exact identity and a nonempty retained string can pass the
worker's read test without a possible Nix issuance. -/
public theorem unissued (launches : Launches) (journal : Log) (adapter : Adapter)
    (h : DispatchHandle) (v : Token) :
    let q : Quiescence := ⟨adapter.identity h, "unverified"⟩
    let fake := { journal with read := fun _ _ => pure (some ⟨q.identity, some q.evidence⟩) }
    Worker.QuietRead h launches fake adapter v ∧ ¬ Issued h q := by
  refine ⟨⟨⟨adapter.identity h, some "unverified"⟩, v, rfl, rfl, .inl rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, init, callback⟩
  obtain ⟨_, _, _, _, _, seen⟩ := observed_of_open init callback
  exact (by decide : ¬ ("unverified" = "prevented-before-launch" ∨
    "unverified" = "whole-action-joined")) seen.classify.2

end Hydra.Agent.NixExecutionBoundary
