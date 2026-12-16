module

public import HydraStore.NamedReceipt.Handoff
public import HydraStoreLaws.PublicationEvidence.Capture
public import HydraStoreLaws.PublicationRecovery
import HydraFoundation.EST
import all HydraStoreLaws.PublicationRecovery
import all HydraSessions.ReceiptHandoff
import all HydraStore.NamedReceipt.Handoff
import all HydraStore.NamedReceipt
import all HydraStore.Retention
import all Init.System.ST
import all Init.System.IO

/-! Actual receiving calls after an uncertain response. Lookup and live
verification each acquire the registry lock. A verified read determines
a local result without assuming atomic delivery or subsequent retention. -/

namespace Hydra.Store.NamedReceipt.Handoff

open Retention
local notation "World" => ST.Internal.Void IO.RealWorld
variable {claim : Claim} {registry : Registry} {origin : Nix.Client}
  {s u v t : World} {tag : String} {reference : ByteArray}

/-- The invocation generated its own observation tag. This does not
require tags to be unique, nor does tag equality identify a call. -/
@[expose] public def Tagged (s : World) (tag : String) (u : World) : Prop :=
  ∃ bytes, IO.getRandomBytes 16 s = .ok bytes u ∧
    tag = (Lean.toJson (bytes.data.map UInt8.toNat)).compress

private theorem tag_iff : Tagged s tag u ↔ freshTag s = .ok tag u := by
  unfold freshTag
  constructor
  · rintro ⟨bytes, read, rfl⟩
    exact EST.bind_ok.mpr ⟨bytes, u, read, rfl⟩
  · intro h
    obtain ⟨bytes, _, read, done⟩ := EST.bind_ok.mp h
    cases done
    exact ⟨bytes, read, rfl⟩

private theorem run_bind {α β : Type} {a : α} {x : IO α} {s t : World}
    (h : x s = .ok a t) (f : α → IO β) :
    (x >>= f) s = f a t := EST.bind_of_ok _ h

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
  simp only [receive, checked, destination, beq_self_eq_true, ite_true]
  change EST.bind _ _ s = _
  unfold EST.bind
  simp only [run_bind fresh, run_bind lookup, run_bind seen]
  rfl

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
  unfold observe checked
  change EST.bind _ _ s = _
  unfold EST.bind
  simp only [run_bind matched, destination, beq_self_eq_true, Bool.and_true, ite_true,
    run_bind fresh, run_bind seen]
  rcases inactive with rfl | rfl | rfl <;> rfl

private theorem receive_active {result : Confirmed claim}
    (destination : registry.destination = claim.destination)
    (fresh : Tagged s tag u)
    (lookup : registry.lookupReference claim.key u = .ok (some reference) v)
    (seen : registry.observeReference reference tag v = .ok (.retained result.retained) t)
    (directory : result.retained.handle.directory = registry.directory.toString) :
    receive claim registry origin s = .ok result t := by
  have fresh := tag_iff.mp fresh
  simp only [receive, checked, destination, beq_self_eq_true, ite_true]
  change EST.bind _ _ s = _
  unfold EST.bind
  simp only [run_bind fresh, run_bind lookup, run_bind seen, confirm]
  rw [dite_eq_left ⟨result.key, result.destination, result.roots, result.exactMetadata⟩]
  change ((if result.retained.handle.directory = registry.directory.toString ∧ true = true
      then pure result else throw (IO.userError "destination retention reference mismatch")) : IO _) t = _
  rw [ite_eq_left ⟨directory, rfl⟩]
  rfl

private theorem final_inv {α} {a : IO α} {cleanup : IO Unit} {s t : World} {x : α}
    (h : tryFinally a cleanup s = .ok x t) : ∃ u, a s = .ok x u := by
  let action := tryFinally' a (fun _ => cleanup)
  change (action >>= fun p => pure p.1) s = .ok x t at h
  obtain ⟨⟨x', _⟩, u, p, q⟩ := EST.bind_ok.mp h
  change EST.Out.ok x' u = EST.Out.ok x t at q
  cases q
  conv at p => lhs; whnf
  cases e : a s <;> rw [e] at p <;> simp only at p <;> split at p <;> cases p
  exact ⟨_, rfl⟩

private theorem locked_inv {α} {a : IO α} {registry : Registry} {s t : World} {x : α}
    (h : registry.withLock a s = .ok x t) : ∃ u v, a u = .ok x v := by
  unfold Registry.withLock IO.FS.withFile at h
  obtain ⟨handle, u, _, h⟩ := EST.bind_ok.mp h
  obtain ⟨_, v, _, h⟩ := EST.bind_ok.mp h
  exact ⟨v, final_inv h⟩

private theorem capture_scope {binding : Binding} {receipt : PublicationEvidence.Receipt}
    (h : Retention.capture registry binding tag s = .ok receipt t) :
    receipt.scope = ⟨registry.destination, tag, registry.storeDir⟩ ∧
    ∃ a, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ receipt.roots
      (some binding.table) a = .ok receipt t := by
  unfold Retention.capture at h
  obtain ⟨_, _, _, captured⟩ := EST.bind_ok.mp h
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
  unfold Registry.observeReference at h
  obtain ⟨handle, u, decode, h⟩ := EST.bind_ok.mp h
  unfold IO.ofExcept at decode
  cases he : Handle.decodeReference reference <;> rw [he] at decode
  · contradiction
  · change EST.Out.ok _ _ = EST.Out.ok handle u at decode
    cases decode
    unfold Registry.observe at h
    obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
    obtain ⟨_, _, h⟩ := locked_inv h
    obtain ⟨binding, _, _, h⟩ := EST.bind_ok.mp h
    cases binding
    · cases h
    · obtain ⟨released, _, _, h⟩ := EST.bind_ok.mp h
      cases released
      · obtain ⟨registered, _, _, h⟩ := EST.bind_ok.mp h
        cases registered
        · cases h
        · obtain ⟨_, b, captured, h⟩ := EST.bind_ok.mp h
          obtain ⟨_, _, h, p⟩ := EST.bind_ok.mp h
          obtain ⟨_, a, run⟩ := capture_scope captured
          unfold Retention.receipt at h
          split at h
          · cases h; cases p
            exact ⟨rfl, a, _, run⟩
          · cases h
      · cases h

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
  have identity := (Protocol.ReceiptHandoff.delivered_iff.mp (receive_returns returned).1).1
  have dir : current.handle.directory = registry.directory.toString := by
    rw [same]
    exact congrArg Subject.directory identity
  let result : Confirmed claim :=
    ⟨current, same ▸ first.key, same ▸ first.destination, roots, metadata⟩
  have replay (source) : receive claim registry source s = .ok result t :=
    receive_active destination fresh lookup seen dir
  refine ⟨result, rfl, replay, receive_returns (replay old), congrArg Handle.reference same, ?_⟩
  exact congrArg PublicationEvidence.Scope.observation (PublicationEvidence.capture_result ran).1

/-- An actual successful local observation matched the historical binding
and performed a registry read for the tag carried in the new reply. -/
public theorem observe_active {expected : String} {result : Confirmed claim}
    (h : observe claim registry expected s = .ok result t) :
    ∃ u v tag, registry.matchesReference claim.key expected.toUTF8 #[claim.root] s = .ok true u ∧
      Tagged u tag v ∧ registry.observeReference expected.toUTF8 tag v =
        .ok (.retained result.retained) t ∧ (answer result).tag = tag := by
  unfold NamedReceipt.observe checked at h
  obtain ⟨_, _, h, last⟩ := EST.bind_ok.mp h
  split at last
  · cases last
    obtain ⟨_, _, matched, h⟩ := EST.bind_ok.mp h
    split at h
    · rename_i yes
      obtain ⟨tag, _, fresh, h⟩ := EST.bind_ok.mp h
      obtain ⟨state, _, observed, h⟩ := EST.bind_ok.mp h
      cases state <;> simp only at h
      all_goals try contradiction
      simp only [Bool.and_eq_true] at yes
      obtain ⟨_, rfl⟩ := yes
      unfold confirm at h
      split at h
      · cases h
        obtain ⟨_, _, _, run⟩ := active_capture observed
        exact ⟨_, _, tag, matched, tag_iff.mpr fresh, observed, congrArg PublicationEvidence.Scope.observation
          (PublicationEvidence.capture_result run).1⟩
      · cases h
    · obtain ⟨_, _, bad, _⟩ := EST.bind_ok.mp h
      cases bad
  · cases last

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
  unfold recheck at h
  rw [checked] at h
  obtain ⟨u, v, tag, matched, generated, seen, label⟩ := observe_active h
  obtain ⟨_, _, _, capture⟩ := active_capture seen
  obtain ⟨scope, selector, _⟩ := PublicationEvidence.capture_result capture
  have rows : PublicationEvidence.sameMetadata first.retained.observation.table
      result.retained.original = true := by
    apply decide_eq_true
    exact ((of_decide_eq_true first.exactMetadata).symm.trans
      (of_decide_eq_true result.exactMetadata)).trans
        (of_decide_eq_true result.retained.exactMetadata).symm
  refine ⟨saved, checked, ⟨u, v, matched, ?_⟩, ?_⟩
  · rw [label]
    exact ⟨generated, seen⟩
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
  obtain ⟨x, y, previous⟩ := earlier
  unfold finish at h
  obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
  split at h
  all_goals
    obtain ⟨observed, _, verification, h⟩ := EST.bind_ok.mp h
    obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
    split at h
    case isFalse => cases h
    unfold receipt at h
    split at h
    case isFalse => cases h
    cases h
  · rw [(PublicationEvidence.capture_result previous).1] at verification
    obtain ⟨_, _, actual⟩ := capture_scope verification
    exact ⟨_, _, actual⟩
  · cases verification
    exact ⟨x, y, previous⟩


private theorem prepared_capture {key : String} {binding : Binding}
    {table : PublicationEvidence.Table} {retained : Retained}
    (h : prepareLocked registry key binding table tag
      (fun durable before => finish registry durable.handle durable before) s = .ok retained t) :
    ∃ x y, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩
      retained.observation.roots (some retained.original) x = .ok retained.observation y := by
  unfold prepareLocked at h
  obtain ⟨existing, _, _, h⟩ := EST.bind_ok.mp h
  split at h
  case isFalse => cases h
  obtain ⟨ended, _, _, h⟩ := EST.bind_ok.mp h
  cases ended
  case true => cases h
  obtain ⟨prior, y, prepared, h⟩ := EST.bind_ok.mp h
  obtain ⟨_, x, actual⟩ := capture_scope prepared
  cases existing with
  | some =>
    obtain ⟨_, _, selected, done⟩ := EST.bind_ok.mp h
    cases selected
    exact finished_capture done ⟨x, y, actual⟩
  | none =>
    obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
    obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
    obtain ⟨_, _, selected, done⟩ := EST.bind_ok.mp h
    cases selected
    exact finished_capture done ⟨x, y, actual⟩

/-- A successful installation or retry observed the original binding at
this registry. A fresh pin triggers another capture after registration.
An existing pin can use the capture from this invocation's preparation. -/
public theorem ensure_capture {key : String} {attachment : Option String}
    {evidence : PublicationEvidence.Receipt} {retained : Retained}
    (h : registry.ensure key evidence attachment s = .ok retained t) :
    ∃ x y, PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, evidence.scope.observation, registry.storeDir⟩
      retained.observation.roots (some retained.original) x = .ok retained.observation y := by
  unfold Registry.ensure prepareBinding at h
  obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
  split at h
  case isFalse => cases h
  obtain ⟨_, _, h⟩ := locked_inv h
  exact prepared_capture h

end Hydra.Store.NamedReceipt.Handoff
