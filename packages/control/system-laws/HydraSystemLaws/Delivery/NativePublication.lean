module

public import HydraDeliveryNix.NativePublication
public import HydraSystemLaws.Store.NamedReceipt.Guard
import all HydraDelivery.RetainedPublication
import all HydraStore.Retention
import all HydraDeliveryNix.NativePublication
public import HydraFoundationProof.WP

import HydraWorkerLaws.WorkerDispatch.Observation

namespace Hydra.Controller.NativePublication

open Hydra.Agent Hydra.Completion Hydra.Controller.WorkerDispatch
open Hydra.WP

private theorem completed {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {s t : World} {status : Observation} {result : Completed}
    (h : readCompleted store call s = .ok (status, some result) t) :
    ((box Success).get result).lineage = store.lineage ∧
    status = .terminal .succeeded ∧ ∃ assignment bytes u v,
      store.authority call.key s = .ok (.terminal assignment .succeeded) u ∧
      store.read call.key u = .ok (.terminal (.succeeded bytes)) v ∧
      store.lookupGrantReceipt call.key call.operation call.request v =
        .ok (some (.recorded (.granted assignment))) t ∧
      result.handle = ⟨call.key, ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩ ∧
      NativeResult.read result.handle bytes = some result.receipt := by
  have ⟨assignment, bytes, u, v, ha, hr, hl, hhand, hread, hlin, hst⟩ :
      ∃ assignment bytes u v,
        store.authority call.key s = .ok (.terminal assignment .succeeded) u ∧
        store.read call.key u = .ok (.terminal (.succeeded bytes)) v ∧
        store.lookupGrantReceipt call.key call.operation call.request v =
          .ok (some (.recorded (.granted assignment))) t ∧
        result.handle = ⟨call.key, ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩ ∧
        NativeResult.read result.handle bytes = some result.receipt ∧
        ((box Success).get result).lineage = store.lineage ∧ status = .terminal .succeeded := by
    apply Triple.of_ok h; unfold readCompleted; set_option experimental.vcgen true in vcgen
    all_goals try (cases (Prod.mk.inj ‹(_, _) = (_, _)›).2; done)
    cases ‹_ = t›; obtain ⟨h1, h2⟩ := Prod.mk.inj ‹(_, _) = (_, _)›
    have ⟨_, ha_eq⟩ : ∃ a, authority = .terminal a .succeeded := ⟨_, by assumption⟩
    cases ha_eq; cases ‹Authorized.Entry.terminal _ _ = _›
    cases ‹_ = Evidenced.Observation.terminal _›; cases ‹_ = Recovery.granted _›
    cases Option.some.inj h2; obtain ⟨a', look, eq⟩ := (recover_iff _ _ _).mp ‹recover store call _ = _›
    rw [eq] at ‹(_ == _) = true›; cases eq_of_beq ‹(_ == _) = true›
    dsimp only [Completed.handle, Completed.receipt]; rw [Box.get_wrap]
    exact ⟨_, _, _, _, ‹_›, ‹_›, look, eq, ‹_›, rfl, h1.symm⟩
  exact ⟨hlin, hst, assignment, bytes, u, v, ha, hr, hl, hhand, hread⟩

/-- A successful read threads the world through the terminal authority,
terminal bytes and original grant lookup. The assignment, decoded handle
and receipt determined by those calls survive the opaque wrapper. -/
public theorem readCompleted_exact {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {s t : World} {status : Observation} {result : Completed}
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
  {reference : ByteArray} {s t : World}

private theorem proposed {work : IO (Option P)}
    {retention : RetainedPublication.Retention W P ByteArray C} {key : Key} {dispatch : W}
    (h : RetainedPublication.propose retention key dispatch work s =
      .ok (some (.succeeded reference)) t) :
    ∃ u current, retention.observe reference u = .ok (some current) t := by
  apply Triple.of_ok h
  unfold RetainedPublication.propose RetainedPublication.accept
  set_option experimental.vcgen true in vcgen <;> simp_all
  cases retained <;> simp_all
  exact ⟨_, _, by assumption⟩

private theorem observeReference_of_observe {registry : Retention.Registry} {reference : ByteArray}
    {handle : Retention.Handle} {tag : String} {u t : World} {obs : Retention.Observation}
    (hDec : Retention.Handle.decodeReference reference = .ok handle)
    (hObs : registry.observe handle tag u = .ok obs t) :
    registry.observeReference reference tag u = .ok obs t := by
  unfold Retention.Registry.observeReference; rw [hDec]
  exact (EIO.bind_of_ok _ (by rw [IO.ofExcept_ok_eq (ε := String), EIO.pure_eq])).trans hObs

private theorem observed {current : Current destination result}
    (h : destination.observeReference result reference s = .ok (some current) t) :
    let registry := destination.data.registry
    current.retained.handle.reference = reference ∧
    current.retained.handle.key = destination.operationKey result ∧
    ∃ tag u, registry.observeReference reference tag u = .ok (.retained current.retained) t ∧
      ∃ a b, PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ #[result.receipt.result.artifact]
        (some current.retained.original) a = .ok current.retained.observation b := by
  have ⟨tag, u, hobs, hcap, href, hkey⟩ :
      ∃ tag u, destination.data.registry.observeReference reference tag u = .ok (.retained current.retained) t ∧
        (∃ a b, PublicationEvidence.capture destination.data.registry.nix destination.data.registry.client
          ⟨destination.data.registry.destination, tag, destination.data.registry.storeDir⟩
          #[result.receipt.result.artifact] (some current.retained.original) a =
            .ok current.retained.observation b) ∧
        current.retained.handle.reference = reference ∧
        current.retained.handle.key = destination.operationKey result := by
    apply Triple.of_ok h; unfold Destination.observeReference; set_option experimental.vcgen true in vcgen
    all_goals try cases ‹none = some current›
    cases ‹_ = t›; cases ‹_ = Retention.Observation.retained _›; cases ‹_ = some current›.symm
    simp only [Current.retained, Box.get_wrap] at *
    have hDec := ‹Retention.Handle.decodeReference reference = Except.ok _›
    have checked := ‹(_ && _) = true›
    have observed := observeReference_of_observe hDec ‹destination.data.registry.observe _ _ _ = _›
    obtain ⟨decoded', capture⟩ := NamedReceipt.Handoff.active_capture observed
    rw [← Except.ok.inj (decoded'.symm.trans hDec), Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at checked
    exact ⟨_, _, observed, by simpa [← (‹_ = #[result.receipt.result.artifact] ∧ _› : _ ∧ _).1] using capture,
      checked.1, checked.2⟩
  exact ⟨href, hkey, tag, u, hobs, hcap⟩

/-- Read-only identification of the configured receiving registry and
dispatch key without providing an operation to open a registry. -/
public def Destination.targets (destination : Destination) (result : Completed)
    (registry : Retention.Registry) (key : String) : Prop :=
  destination.data.registry = registry ∧ destination.operationKey result = key

/-- The configured journal accepted this exact reference for this result.
The deployment supplies the meaning of an adapter's positive reply. -/
public def Journal.accepted (journal : Journal) (result : Completed)
    (reference : ByteArray) (s t : World) : Prop :=
  ((box Adapter).get journal).commit result reference s = .ok true t

private theorem checked_scope {start u : World} {p1 p2 : Unit}
    (policy : journal.checkDestination destination s = .ok p1 start)
    (checked : destination.checkNamespace result start = .ok p2 u) :
    u = s ∧ result.receipt.result.storeDir = destination.data.registry.storeDir.toString := by
  have hstart : start = s := by
    apply Triple.of_ok policy; unfold Journal.checkDestination; set_option experimental.vcgen true in vcgen <;> simp_all
  subst start; apply Triple.of_ok checked; unfold Destination.checkNamespace
  set_option experimental.vcgen true in vcgen
  · exact Eq.symm (by assumption)
  · exact eq_of_beq (by assumption)

/-- The actual prefix of a publication that reaches the commit callback.
It identifies the command and the adapter input state before any reply. -/
public def Issued (journal : Journal) (destination : Destination) (result : Completed)
    (reference : ByteArray) (s y : World) : Prop :=
  ∃ start u v, journal.checkDestination destination s = .ok () start ∧
    destination.checkNamespace result start = .ok () u ∧
    journal.read result u = .ok none v ∧
    destination.proposal result v = .ok (some (.succeeded reference)) y

/-- The outcome of the configured commit callback, including an I/O error. -/
public def Journal.replied (journal : Journal) (result : Completed) (reference : ByteArray)
    (y : World) (outcome : EST.Out IO.Error IO.RealWorld Bool) : Prop :=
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
    (current : Current destination result) (journal : Journal) (s t : World) : Prop :=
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
  apply Triple.of_ok h
  unfold observe
  set_option experimental.vcgen true in vcgen
  · cases ‹_ = t›
    cases ‹_ = some current›
    cases ‹_ = some _›
    obtain ⟨hu, scope⟩ := checked_scope ‹Journal.checkDestination _ _ _ = _› ‹Destination.checkNamespace _ _ _ = _›
    have hread0 := ‹Journal.read _ _ _ = _›
    rw [hu] at hread0
    obtain ⟨reference, key, tag, w, live, capture⟩ := observed ‹Destination.observeReference _ _ _ _ = _›
    rw [← reference] at live
    have ⟨u, hread⟩ : ∃ u, journal.read result s = .ok (some current.retained.handle.reference) u :=
      ⟨_, by rw [reference]; exact hread0⟩
    exact ⟨_, tag, u, w, ⟨rfl, key.symm⟩, scope, hread, live, capture⟩
  cases ‹none = some current›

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
        ∃ (current : Current destination result) (tag : String) (x y : World),
          current.retained.handle.reference = ref ∧ current.retained.handle.key = key ∧
          registry.observeReference ref tag x = .ok (.retained current.retained) y ∧
          (∃ a b, PublicationEvidence.capture registry.nix registry.client
            ⟨registry.destination, tag, registry.storeDir⟩ #[result.receipt.result.artifact]
            (some current.retained.original) a = .ok current.retained.observation b) ∧
          journal.accepted result ref y t)) := by
  apply Triple.of_ok h
  unfold publish
  set_option experimental.vcgen true in vcgen
  · cases ‹_ = true›
    cases ‹_ = some _›
    cases ‹_ = t›
    obtain ⟨rfl, scope⟩ := checked_scope ‹Journal.checkDestination _ _ _ = _› ‹Destination.checkNamespace _ _ _ = _›
    exact ⟨_, _, _, _, ⟨rfl, rfl⟩, scope, .inl ⟨‹Journal.read _ _ _ = _›, ‹_ = EST.Out.ok true t›⟩⟩
  · cases ‹PUnit›
    cases ‹PUnit›
    obtain ⟨hu, _⟩ := checked_scope ‹Journal.checkDestination _ _ _ = _› ‹Destination.checkNamespace _ _ _ = _›
    have hnone : ∀ {u v : World} {o o' : Option ByteArray},
        journal.read result u = .ok o v → o = o' → (∀ c, o' = some c → False) →
        journal.read result u = .ok none v := by
      rintro _ _ (_ | c) _ h rfl hne
      · exact h
      · exact absurd rfl (hne c)
    have hread_u := hnone ‹Journal.read _ _ _ = _› (by assumption) (by assumption)
    have hread_s := hread_u
    rw [hu] at hread_s
    cases ‹_ = true›
    cases ‹_ = some (Evidenced.Decision.succeeded _)›
    cases ‹_ = t›
    obtain ⟨_, current, tag, _, x, configured, dir, pinned, _, live, captured⟩ :=
      Issued.capture ⟨_, _, _, by assumption, by assumption, hread_u, ‹Destination.proposal _ _ _ = _›⟩
    exact ⟨_, _, _, _, configured, dir, .inr ⟨hread_s, current, tag, x, _, pinned, rfl, live, captured, by assumption⟩⟩

/-- Compare the two stable names on the journal. Equality of physical
ledgers across time is a separate deployment premise. -/
public def Journal.names (journal : Journal) (domain identity : String) : Prop :=
  let lineage := ((box Adapter).get journal).lineage
  lineage.domain = domain ∧ lineage.identity = identity

private theorem read_lineage
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {status : Observation} {u v : World} {prior : Option ByteArray}
    (read : readCompleted store call s = .ok (status, some result) u)
    (found : journal.read result v = .ok prior t) :
    ∃ lineage, store.lineage = some lineage ∧ journal.names lineage.domain lineage.identity := by
  apply Triple.of_ok found; unfold Journal.read; rw [(completed read).1]
  set_option experimental.vcgen true in vcgen; rename_i ok _ _ _ _ _
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ok; exact ⟨_, by assumption, ok.1.symm, ok.2.symm⟩

/-- Even an ordinary absence from the receiving check requires the same
pinned ledger. Reusing a terminal receipt with a journal of a different
identity must fail before that journal's adapter can supply a reference. -/
public theorem read_observe_lineage
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {status : Observation} {u : World} {answer : Option (Current destination result)}
    (read : readCompleted store call s = .ok (status, some result) u)
    (checked : observe journal destination result u = .ok answer t) :
    ∃ lineage, store.lineage = some lineage ∧ journal.names lineage.domain lineage.identity := by
  apply Triple.of_ok checked; unfold observe
  set_option experimental.vcgen true in vcgen <;> exact read_lineage read (by assumption)

/-- Keep the same completed result and change the journal's ledger
identity in the same domain. Even the identical receipt cannot be read
as a positive or negative retention answer in that journal. -/
public theorem changed_identity
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {status : Observation} {u : World} {lineage : LedgerLineage} {other : String}
    (read : readCompleted store call s = .ok (status, some result) u)
    (pinned : store.lineage = some lineage)
    (named : journal.names lineage.domain other)
    (changed : lineage.identity ≠ other) :
    ∃ error v, observe journal destination result u = .error error v := by
  cases seen : observe journal destination result u with
  | error => exact ⟨_, _, rfl⟩
  | ok =>
    obtain ⟨original, same, bound⟩ := read_observe_lineage read seen
    rw [pinned] at same; cases same; exact (changed (bound.2.symm.trans named.2)).elim

/-- Either publication path after the terminal read requires a pinned
ledger whose domain and identity match the publication journal. -/
public theorem read_publish_lineage
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {status : Observation} {u : World}
    (read : readCompleted store call s = .ok (status, some result) u)
    (ack : publish journal destination result u = .ok true t) :
    ∃ lineage, store.lineage = some lineage ∧ journal.names lineage.domain lineage.identity := by
  obtain ⟨_, _, _, _, _, _, branch⟩ := publish_exact ack
  rcases branch with ⟨r, _⟩ | ⟨r, _⟩ <;> exact read_lineage read r

/-- A family success comes from a single registry observation with the
original handles. Each paired root retains its full artifact identity. -/
public theorem Destination.family_read {destination : Destination} {members : Array Member}
    {s t : World} {receipt : Store.PublicationEvidence.Receipt}
    (h : destination.observeFamily members s = .ok (some receipt) t) :
    receipt.roots = members.map (·.result.receipt.result.artifact) ∧
    ∃ registry tag attachments u,
      (∀ m ∈ members, destination.targets m.result registry m.current.retained.handle.key) ∧
      registry.observeSelectedWithAttachments (members.map (·.current.retained.handle)) tag u =
        .ok (some (receipt, attachments)) t := by
  have hobs : ∃ registry tag attachments u,
      receipt.roots = members.map (·.result.receipt.result.artifact) ∧
      (∀ m ∈ members, destination.targets m.result registry m.current.retained.handle.key) ∧
      registry.observeSelectedWithAttachments (members.map (·.current.retained.handle)) tag u =
        .ok (some (receipt, attachments)) t := by
    apply Triple.of_ok h; unfold Destination.observeFamily; set_option experimental.vcgen true in vcgen
    · cases Option.some.inj ‹some _ = some receipt›; cases ‹_ = t›; cases ‹_ = some (receipt, _)›
      refine ⟨_, _, _, _, ‹_›, fun m mem => ?_, ‹_›⟩
      have bound : (members.all fun m => m.destination.binding == destination.binding &&
          m.current.retained.handle.key == destination.operationKey m.result) = true := by assumption
      simp only [Array.all_eq_true_iff_forall_mem, Bool.and_eq_true, beq_iff_eq] at bound
      exact ⟨rfl, (bound m mem).2.symm⟩
    all_goals cases ‹none = some receipt›
  obtain ⟨registry, tag, attachments, u, hroots, hmem, hreg⟩ := hobs
  exact ⟨hroots, registry, tag, attachments, u, hmem, hreg⟩

end Hydra.Controller.NativePublication
