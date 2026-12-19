module

public import HydraDeliveryNix.NativePublication
public import HydraSystemLaws.Store.NamedReceipt.Recovery
import all HydraDelivery.RetainedPublication
import all HydraStore.Retention
import all HydraDeliveryNix.NativePublication
import HydraFoundationProof.WP

import HydraWorkerLaws.WorkerDispatch.Grant

namespace Hydra.Controller.NativePublication

open Hydra.Agent Hydra.Completion Hydra.Controller.WorkerDispatch
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : Token}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {b : α} {s t : Token}
    (h : IO.ofExcept x s = .ok b t) : x = .ok b ∧ s = t := by
  cases x with
  | error e =>
    exfalso
    apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen
    contradiction
  | ok a =>
    have ⟨h1, h2⟩ : a = b ∧ s = t := by
      apply Triple.of_ok h
      set_option experimental.vcgen true in vcgen
      · rename_i _ heq _ _; cases heq; assumption
      · assumption
    exact ⟨congrArg Except.ok h1, h2⟩

private theorem io_ofExcept_eq {ε α : Type} [ToString ε] (a : α) (s : Token) :
    (IO.ofExcept (.ok a : Except ε α) : IO α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen
  · rename_i _ heq; cases heq; rfl
  · rename_i _ heq; cases heq

private theorem completed {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {s t : Token} {status : Observation} {result : Completed}
    (h : readCompleted store call s = .ok (status, some result) t) :
    ((box Success).get result).lineage = store.lineage ∧
    status = .terminal .succeeded ∧ ∃ assignment bytes u v,
      store.authority call.key s = .ok (.terminal assignment .succeeded) u ∧
      store.read call.key u = .ok (.terminal (.succeeded bytes)) v ∧
      store.lookupGrantReceipt call.key call.operation call.request v =
        .ok (some (.recorded (.granted assignment))) t ∧
      result.handle = ⟨call.key, ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩ ∧
      NativeResult.read result.handle bytes = some result.receipt := by
  unfold readCompleted at h
  obtain ⟨a, u, ha, h⟩ := eio_bind_ok h
  have absent {x : Observation} {w : Token} :
      (pure (x, none) : IO (Observation × Option Completed)) w ≠ .ok (status, some result) t := by
    intro bad
    have hEq := (Prod.mk.inj (eio_pure_ok bad).1).2
    cases hEq
  cases a <;> try exact (absent h).elim
  rename_i assignment decision
  cases decision <;> try exact (absent h).elim
  obtain ⟨r, v, hr, h⟩ := eio_bind_ok h
  cases r <;> try exact (absent h).elim
  rename_i decision
  cases decision <;> try exact (absent h).elim
  rename_i bytes
  obtain ⟨g, z, hg, h⟩ := eio_bind_ok h
  cases g <;> try exact (absent h).elim
  rename_i grant
  dsimp only at h
  split at h <;> try exact (absent h).elim
  rename_i same
  cases read : NativeResult.read grant.handle bytes with
  | none => rw [read] at h; exact (absent h).elim
  | some receipt =>
    rw [read] at h
    obtain ⟨a, look, eq⟩ := (recover_iff _ _ _).mp hg
    rw [eq] at same
    have : a = assignment := eq_of_beq same
    subst a
    obtain ⟨h1, rfl⟩ := eio_pure_ok h
    have hRes := Option.some.inj (Prod.mk.inj h1).2
    cases hRes
    have hStat := (Prod.mk.inj h1).1
    cases hStat
    refine ⟨?_, rfl, assignment, bytes, u, v, ha, hr, look, ?_, ?_⟩
    · rw [Box.get_wrap]
    · unfold Completed.handle
      rw [Box.get_wrap]
      exact eq
    · unfold Completed.receipt Completed.handle
      rw [Box.get_wrap]
      exact read

/-- A successful read threads the world through the terminal authority,
terminal bytes and original grant lookup. The assignment, decoded handle
and receipt determined by those calls survive the opaque wrapper. -/
public theorem readCompleted_exact {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {s t : Token} {status : Observation} {result : Completed}
    (h : readCompleted store call s = .ok (status, some result) t) :
    status = .terminal .succeeded ∧ ∃ assignment bytes u v,
      store.authority call.key s = .ok (.terminal assignment .succeeded) u ∧
      store.read call.key u = .ok (.terminal (.succeeded bytes)) v ∧
      store.lookupGrantReceipt call.key call.operation call.request v =
        .ok (some (.recorded (.granted assignment))) t ∧
      result.handle = ⟨call.key, ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩ ∧
      NativeResult.read result.handle bytes = some result.receipt :=
  (completed h).2

open Hydra.Store
variable {journal : Journal} {destination : Destination} {result : Completed}
  {reference : ByteArray} {s t : Token}

private theorem proposed {work : IO (Option P)}
    {retention : RetainedPublication.Retention W P ByteArray C} {key : Key} {dispatch : W}
    (h : RetainedPublication.propose retention key dispatch work s =
      .ok (some (.succeeded reference)) t) :
    ∃ u current, retention.observe reference u = .ok (some current) t := by
  unfold RetainedPublication.propose at h
  obtain ⟨prepared, u, _, h⟩ := eio_bind_ok h
  cases prepared
  · cases (eio_pure_ok h).1
  · unfold RetainedPublication.accept at h
    obtain ⟨current, _, checked, h⟩ := eio_bind_ok h
    cases current
    · cases (eio_pure_ok h).1
    · obtain ⟨hEq, rfl⟩ := eio_pure_ok h
      cases hEq
      exact ⟨_, _, checked⟩

private theorem observed {current : Current destination result}
    (h : destination.observeReference result reference s = .ok (some current) t) :
    let registry := destination.data.registry
    current.retained.handle.reference = reference ∧
    current.retained.handle.key = destination.operationKey result ∧
    ∃ tag u, registry.observeReference reference tag u = .ok (.retained current.retained) t ∧
      ∃ a b, PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ #[result.receipt.result.artifact]
        (some current.retained.original) a = .ok current.retained.observation b := by
  unfold Destination.observeReference at h
  obtain ⟨handle, _, decoded, h⟩ := eio_bind_ok h
  dsimp +zetaHave only at h
  split at h
  case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok h; exact (eio_throw_ok bad).elim
  rename_i checked
  obtain ⟨tag, u, _, h⟩ := eio_bind_ok h
  obtain ⟨reply, v, live, h⟩ := eio_bind_ok h
  cases reply
  · cases (eio_pure_ok h).1
  · cases (eio_pure_ok h).1
  · cases (eio_pure_ok h).1
  · rename_i retained
    dsimp only at h
    split at h
    case isFalse => exact (eio_throw_ok h).elim
    rename_i root
    obtain ⟨hEq, hVt⟩ := eio_pure_ok h
    cases hEq
    subst v
    obtain ⟨hDec, _⟩ := io_ofExcept_ok decoded
    have observed : destination.data.registry.observeReference reference tag u =
        .ok (.retained retained) t := by
      unfold Retention.Registry.observeReference
      cases he : Retention.Handle.decodeReference reference <;> rw [he] at hDec
      · cases hDec
      · cases hDec
        exact (EIO.bind_of_ok _ (io_ofExcept_eq handle u)).trans live
    obtain ⟨decoded', capture⟩ := NamedReceipt.Handoff.active_capture observed
    have same : handle = retained.handle := by
      rw [decoded'] at hDec
      cases hDec
      rfl
    simp only [Current.retained, Box.get_wrap]
    rw [same, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at checked
    rw [← root.1]
    exact ⟨checked.1, checked.2, tag, u, observed, capture⟩

/-- Read-only identification of the configured receiving registry and
dispatch key without providing an operation to open a registry. -/
public def Destination.targets (destination : Destination) (result : Completed)
    (registry : Retention.Registry) (key : String) : Prop :=
  destination.data.registry = registry ∧ destination.operationKey result = key

/-- The configured journal accepted this exact reference for this result.
The deployment supplies the meaning of an adapter's positive reply. -/
public def Journal.accepted (journal : Journal) (result : Completed)
    (reference : ByteArray) (s t : Token) : Prop :=
  ((box Adapter).get journal).commit result reference s = .ok true t

private theorem checked_scope {start u : Token}
    (policy : journal.checkDestination destination s = .ok () start)
    (checked : destination.checkNamespace result start = .ok () u) :
    u = s ∧ result.receipt.result.storeDir = destination.data.registry.storeDir.toString := by
  have : start = s := by
    unfold Journal.checkDestination at policy
    cases binding : ((box Adapter).get journal).destinationBinding <;> rw [binding] at policy
    · obtain ⟨_, rfl⟩ := eio_pure_ok policy
      rfl
    · dsimp only at policy
      split at policy
      · obtain ⟨_, rfl⟩ := eio_pure_ok policy
        rfl
      · exact (eio_throw_ok policy).elim
  subst start
  unfold Destination.checkNamespace at checked
  split at checked
  · obtain ⟨_, rfl⟩ := eio_pure_ok checked
    exact ⟨rfl, eq_of_beq (by assumption)⟩
  · exact (eio_throw_ok checked).elim

/-- The actual prefix of a publication that reaches the commit callback.
It identifies the command and the adapter input state before any reply. -/
public def Issued (journal : Journal) (destination : Destination) (result : Completed)
    (reference : ByteArray) (s y : Token) : Prop :=
  ∃ start u v, journal.checkDestination destination s = .ok () start ∧
    destination.checkNamespace result start = .ok () u ∧
    journal.read result u = .ok none v ∧
    destination.proposal result v = .ok (some (.succeeded reference)) y

/-- The outcome of the configured commit callback, including an I/O error. -/
public def Journal.replied (journal : Journal) (result : Completed) (reference : ByteArray)
    (y : Token) (outcome : EST.Out IO.Error IO.RealWorld Bool) : Prop :=
  ((box Adapter).get journal).commit result reference y = outcome

/-- After issuing this reference, the publisher returns the adapter's
outcome unchanged. An error alone cannot identify a committed insertion. -/
public theorem Issued.reply (issued : Issued journal destination result reference s t) :
    journal.replied result reference t (publish journal destination result s) := by
  obtain ⟨start, u, v, policy, checked, read, prepared⟩ := issued
  unfold publish Journal.replied
  erw [EIO.bind_of_ok _ policy, EIO.bind_of_ok _ checked,
    EIO.bind_of_ok _ read]
  dsimp only
  erw [EIO.bind_of_ok _ prepared]

/-- Even a lost commit reply follows the exact missing-link read and
a verified receiving observation of the reference supplied to commit. -/
public theorem Issued.capture (issued : Issued journal destination result reference s t) :
    ∃ registry, ∃ (current : Current destination result), ∃ tag v x,
      destination.targets result registry current.retained.handle.key ∧
      result.receipt.result.storeDir = registry.storeDir.toString ∧
      current.retained.handle.reference = reference ∧ journal.read result s = .ok none v ∧
      registry.observeReference reference tag x = .ok (.retained current.retained) t ∧
      ∃ a b, PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ #[result.receipt.result.artifact]
        (some current.retained.original) a = .ok current.retained.observation b := by
  obtain ⟨start, u, v, policy, checked, read, prepared⟩ := issued
  obtain ⟨rfl, scope⟩ := checked_scope policy checked
  obtain ⟨_, current, seen⟩ := proposed prepared
  obtain ⟨pinned, key, tag, x, live, captured⟩ := observed seen
  exact ⟨_, current, tag, v, x, ⟨rfl, key.symm⟩, scope, pinned, read, live, captured⟩

/-- A successful read of the retained result used this exact reference
from the result journal and captured the singleton artifact against its
original retention evidence at the configured receiving registry. -/
@[expose] public def Current.captured {destination : Destination} {result : Completed}
    (current : Current destination result) (journal : Journal) (s t : Token) : Prop :=
  ∃ registry tag u v, destination.targets result registry current.retained.handle.key ∧
    result.receipt.result.storeDir = registry.storeDir.toString ∧
    journal.read result s = .ok (some current.retained.handle.reference) u ∧
    registry.observeReference current.retained.handle.reference tag v =
      .ok (.retained current.retained) t ∧
    ∃ a b, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ #[result.receipt.result.artifact]
      (some current.retained.original) a = .ok current.retained.observation b

/-- The read path requires a live observation even when the journal
already holds a publication reference. This confers no future lease. -/
public theorem observe_exact {current : Current destination result}
    (h : observe journal destination result s = .ok (some current) t) :
    current.captured journal s t := by
  unfold observe at h
  obtain ⟨_, start, policy, h⟩ := eio_bind_ok h
  obtain ⟨_, u, checked, h⟩ := eio_bind_ok h
  obtain ⟨same, scope⟩ := checked_scope policy checked
  subst u
  obtain ⟨prior, v, read, h⟩ := eio_bind_ok h
  cases prior with
  | none => cases (eio_pure_ok h).1
  | some ref =>
    obtain ⟨reference, key, tag, w, live, capture⟩ := observed h
    rw [← reference] at read live
    exact ⟨_, tag, v, w, ⟨rfl, key.symm⟩, scope, read, live, capture⟩

/-- Successful publication either checked a historical binding or obtained
a current receiving observation before the journal accepted the same
reference. The latter includes recovery of interrupted preparations and
concurrent commits. Neither branch ensures retention at reply time. -/
public theorem publish_exact (h : publish journal destination result s = .ok true t) :
    ∃ registry key ref v, destination.targets result registry key ∧
      result.receipt.result.storeDir = registry.storeDir.toString ∧
      ((journal.read result s = .ok (some ref) v ∧
        registry.matchesReferenceWithClosure key ref #[result.receipt.result.artifact] result.receipt.closureSha256? v = .ok true t) ∨
       (journal.read result s = .ok none v ∧
        ∃ (current : Current destination result) (tag : String) (x y : Token),
          current.retained.handle.reference = ref ∧ current.retained.handle.key = key ∧
          registry.observeReference ref tag x = .ok (.retained current.retained) y ∧
          (∃ a b, PublicationEvidence.capture registry.nix registry.client
            ⟨registry.destination, tag, registry.storeDir⟩ #[result.receipt.result.artifact]
            (some current.retained.original) a = .ok current.retained.observation b) ∧
          journal.accepted result ref y t)) := by
  unfold publish at h
  obtain ⟨_, start, policy, h⟩ := eio_bind_ok h
  obtain ⟨_, u, checked, h⟩ := eio_bind_ok h
  obtain ⟨same, scope⟩ := checked_scope policy checked
  subst u
  obtain ⟨prior, v, read, h⟩ := eio_bind_ok h
  cases prior with
  | some ref =>
    obtain ⟨matched, _, found, h⟩ := eio_bind_ok h
    cases matched
    · dsimp +zetaHave only at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, bad, _⟩ := eio_bind_ok h
      exact (eio_throw_ok bad).elim
    · obtain ⟨_, rfl⟩ := eio_pure_ok h
      exact ⟨_, _, ref, v, ⟨rfl, rfl⟩, scope, .inl ⟨read, found⟩⟩
  | none =>
    obtain ⟨proposal, y, attempted, h⟩ := eio_bind_ok h
    cases proposal
    · cases (eio_pure_ok h).1
    rename_i decision
    cases decision <;> try exact absurd (eio_pure_ok h).1 (by decide)
    rename_i ref
    have issued : Issued journal destination result ref s y :=
      ⟨start, s, v, policy, checked, read, attempted⟩
    obtain ⟨registry, current, tag, _, x, configured, dir, pinned, _, live, captured⟩ :=
      issued.capture
    exact ⟨registry, _, ref, v, configured, dir,
      .inr ⟨read, current, tag, x, y, pinned, rfl, live, captured, h⟩⟩

/-- Compare the two stable names on the journal. Equality of physical
ledgers across time is a separate deployment premise. -/
public def Journal.names (journal : Journal) (domain identity : String) : Prop :=
  let lineage := ((box Adapter).get journal).lineage
  lineage.domain = domain ∧ lineage.identity = identity

private theorem read_lineage
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {status : Observation} {u v : Token} {prior : Option ByteArray}
    (read : readCompleted store call s = .ok (status, some result) u)
    (found : journal.read result v = .ok prior t) :
    ∃ lineage, store.lineage = some lineage ∧ journal.names lineage.domain lineage.identity := by
  unfold Journal.read at found
  rw [(completed read).1] at found
  cases h : store.lineage <;> rw [h] at found
  · exact (eio_throw_ok found).elim
  · dsimp only at found
    split at found
    · rename_i ok
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ok
      exact ⟨_, rfl, ok.1.symm, ok.2.symm⟩
    · obtain ⟨_, _, bad, _⟩ := eio_bind_ok found
      exact (eio_throw_ok bad).elim

/-- Even an ordinary absence from the receiving check requires the same
pinned ledger. Reusing a terminal receipt with a journal of a different
identity must fail before that journal's adapter can supply a reference. -/
public theorem read_observe_lineage
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {status : Observation} {u : Token} {answer : Option (Current destination result)}
    (read : readCompleted store call s = .ok (status, some result) u)
    (checked : observe journal destination result u = .ok answer t) :
    ∃ lineage, store.lineage = some lineage ∧ journal.names lineage.domain lineage.identity := by
  unfold observe at checked
  obtain ⟨_, _, _, checked⟩ := eio_bind_ok checked
  obtain ⟨_, _, _, checked⟩ := eio_bind_ok checked
  obtain ⟨_, _, found, _⟩ := eio_bind_ok checked
  exact read_lineage read found

/-- Keep the same completed result and change the journal's ledger
identity in the same domain. Even the identical receipt cannot be read
as a positive or negative retention answer in that journal. -/
public theorem changed_identity
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {status : Observation} {u : Token} {lineage : LedgerLineage} {other : String}
    (read : readCompleted store call s = .ok (status, some result) u)
    (pinned : store.lineage = some lineage)
    (named : journal.names lineage.domain other)
    (changed : lineage.identity ≠ other) :
    ∃ error v, observe journal destination result u = .error error v := by
  cases seen : observe journal destination result u with
  | error => exact ⟨_, _, rfl⟩
  | ok =>
    obtain ⟨original, same, bound⟩ := read_observe_lineage read seen
    rw [pinned] at same
    cases same
    exact (changed (bound.2.symm.trans named.2)).elim

/-- Either publication path after the terminal read requires a pinned
ledger whose domain and identity match the publication journal. -/
public theorem read_publish_lineage
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {status : Observation} {u : Token}
    (read : readCompleted store call s = .ok (status, some result) u)
    (ack : publish journal destination result u = .ok true t) :
    ∃ lineage, store.lineage = some lineage ∧ journal.names lineage.domain lineage.identity := by
  obtain ⟨_, _, _, _, _, _, branch⟩ := publish_exact ack
  have found : ∃ prior v, journal.read result u = .ok prior v := by
    rcases branch with ⟨r, _⟩ | ⟨r, _⟩ <;> exact ⟨_, _, r⟩
  obtain ⟨prior, v, found⟩ := found
  exact read_lineage read found

/-- A family success comes from a single registry observation with the
original handles. Each paired root retains its full artifact identity. -/
public theorem Destination.family_read {destination : Destination} {members : Array Member}
    {s t : Token} {receipt : Store.PublicationEvidence.Receipt}
    (h : destination.observeFamily members s = .ok (some receipt) t) :
    receipt.roots = members.map (·.result.receipt.result.artifact) ∧
    ∃ registry tag attachments u,
      (∀ m ∈ members, destination.targets m.result registry m.current.retained.handle.key) ∧
      registry.observeSelectedWithAttachments (members.map (·.current.retained.handle)) tag u =
        .ok (some (receipt, attachments)) t := by
  unfold Destination.observeFamily at h
  split at h
  case isFalse => cases (eio_pure_ok h).1
  rename_i bound
  obtain ⟨tag, u, _, h⟩ := eio_bind_ok h
  obtain ⟨answer, v, read, h⟩ := eio_bind_ok h
  rcases answer with _ | ⟨actual, attachments⟩
  · cases (eio_pure_ok h).1
  dsimp only at h
  split at h
  case isFalse => cases (eio_pure_ok h).1
  rename_i roots
  split at h
  case isFalse => cases (eio_pure_ok h).1
  obtain ⟨hEq, rfl⟩ := eio_pure_ok h
  cases hEq
  refine ⟨by simpa using roots, _, tag, attachments, u, ?_, read⟩
  intro m mem
  simp only [Array.all_eq_true_iff_forall_mem, Bool.and_eq_true, beq_iff_eq] at bound
  exact ⟨rfl, (bound m mem).2.symm⟩

end Hydra.Controller.NativePublication
