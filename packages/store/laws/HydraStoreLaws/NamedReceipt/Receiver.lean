module

public import HydraDelivery.Store.NamedReceipt.Receiver
public import HydraStoreLaws.NamedReceipt.Recovery
import all HydraDelivery.Store.NamedReceipt.Receiver
import all HydraStoreLaws.NamedReceipt.Recovery
import all HydraStore.NamedReceipt
import all HydraStore.Retention
import HydraFoundation.EST
import all Init.System.ST
import all Init.System.IO

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Retention Controller.NamedDelivery

local notation "World" => ST.Internal.Void IO.RealWorld

variable {order : Order} {claim : Claim} {registry : Registry} {origin : Nix.Client}
  {s t : World} {reference : String} {report : Json}

private theorem withOrder_action {α : Type} {act : System.FilePath → Option String → IO α} {x : α}
    (h : withOrder order claim registry false act s = .ok x t) :
    ∃ path saved u v, act path saved u = .ok x v := by
  unfold withOrder IO.FS.withFile at h
  obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
  obtain ⟨_, _, h, out⟩ := EST.bind_ok.mp h
  obtain ⟨_, h⟩ := Handoff.final_inv h
  obtain ⟨info, _, _, h⟩ := EST.bind_ok.mp h
  cases info with
  | none =>
    obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
    cases h
  | some info =>
    simp only at h
    split at h
    case isFalse => cases h
    obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
    obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
    split at h
    case isFalse => cases h
    split at h
    · obtain ⟨_, _, ran, done⟩ := EST.bind_ok.mp h
      cases done; cases out
      exact ⟨_, _, _, _, ran⟩
    · obtain ⟨_, _, _, h⟩ := EST.bind_ok.mp h
      obtain ⟨_, _, ran, done⟩ := EST.bind_ok.mp h
      cases done; cases out
      exact ⟨_, _, _, _, ran⟩

private theorem local_observe
    (h : localStep order claim registry (some reference) none s = .ok (some report) t) :
    ∃ u v result, observe claim registry reference u = .ok result v ∧
      encode result.retained = .ok report := by
  unfold localStep at h
  obtain ⟨_, saved, _, _, step⟩ := withOrder_action h
  simp only at step
  split at step
  case isFalse => cases step
  rename_i valid
  have known : (saved <|> some reference) = some reference := by
    cases saved with
    | none => rfl
    | some prior =>
      have same : prior = reference := by simpa using valid
      rw [same]
      rfl
  obtain ⟨reply, _, probed, rest⟩ := EST.bind_ok.mp step
  rw [known] at probed
  obtain (⟨_, impossible⟩ | ⟨ref, _, result, value, pinned, observed, emitted, rfl⟩) :=
    probe_returns probed
  · contradiction
  have same : reference = ref := by simpa using pinned
  subst ref
  simp only at rest
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp rest
  split at rest
  case isFalse => cases rest
  split at rest
  · obtain ⟨_, _, _, done⟩ := EST.bind_ok.mp rest
    cases done
    exact ⟨_, _, result, observed, emitted⟩
  · cases rest
    exact ⟨_, _, result, observed, emitted⟩

variable {call : Call} {a b : World} {q echoed : Request} {transfer : Transfer}

private theorem confirmed
    (opened : openCallWith order registry transfer a = .ok call b)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      run order claim registry transfer q.action s = .ok (.confirmed report) t := by
  unfold openCallWith at opened
  obtain ⟨claim, _, selected, opened⟩ := EST.bind_ok.mp opened
  split at opened
  case isFalse => cases opened
  rename_i bound
  obtain ⟨_, _, _, opened⟩ := EST.bind_ok.mp opened
  cases opened
  simp only at accepted
  split at accepted
  case isFalse => cases accepted
  rename_i agreed
  cases checked : q.check with
  | error => rw [checked] at accepted; cases accepted
  | ok =>
    rw [checked] at accepted
    obtain ⟨outcome, _, ran, accepted⟩ := EST.bind_ok.mp accepted
    cases accepted
    simp only [Bool.and_eq_true, beq_iff_eq] at bound
    refine ⟨rfl, agreed, rfl, claim, ?_, bound.1, bound.2, ran⟩
    unfold IO.ofExcept at selected
    cases he : order.check <;> rw [he] at selected <;> cases selected
    rfl

/-- A confirmation of a supplied reference by this provisioned call went
through an actual observation in that registry. The report comes from the
new capture even when the receiver already has a saved confirmation.
Delivery can outlive this observation and the root can be released. -/
public theorem openCall_observe
    (opened : openCall order registry origin a = .ok call b)
    (action : q.action = .observe reference)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      ∃ u v, ∃ result : Confirmed claim, observe claim registry reference u = .ok result v ∧
        encode result.retained = .ok report ∧
        ∃ m n tag, registry.matchesReference claim.key reference.toUTF8 #[claim.root] u = .ok true m ∧
          Handoff.Tagged m tag n ∧ registry.observeReference reference.toUTF8 tag n =
            .ok (.retained result.retained) v ∧ (Handoff.answer result).tag = tag ∧
          ∃ x y, PublicationEvidence.capture registry.nix registry.client
            ⟨registry.destination, tag, registry.storeDir⟩ result.retained.observation.roots
            (some result.retained.original) x = .ok result.retained.observation y := by
  unfold openCall at opened
  obtain ⟨echo, agreed, valid, claim, selected, dest, dir, ran⟩ := confirmed opened accepted
  rw [action] at ran
  unfold run at ran
  obtain ⟨answer, _, step, ran⟩ := EST.bind_ok.mp ran
  cases answer with
  | none => cases ran
  | some value =>
    cases ran
    obtain ⟨u, v, result, observed, encoded⟩ := local_observe step
    obtain ⟨m, n, tag, matched, generated, current, label⟩ := Handoff.observe_active observed
    obtain ⟨_, capture⟩ := Handoff.active_capture current
    exact ⟨echo, agreed, valid, claim, selected, dest, dir, u, v, result, observed,
      encoded, m, n, tag, matched, generated, current, label, capture⟩

/-- The configured cache route checks the advertisement and trust before
copying the selected path. A successful copy may reuse every local path. -/
public theorem cacheTransfer_iff {nix : System.FilePath} {destination : Nix.Client}
    {scope : PublicationEvidence.Scope} {root : PublicationEvidence.Artifact}
    {expected : PublicationEvidence.Table} :
    cacheTransfer nix origin destination scope root expected s = .ok () t ↔
      ∃ u, PublicationEvidence.checkAdvertisement nix origin scope #[root] expected s = .ok () u ∧
        origin.copyTo nix destination root.path u = .ok () t := by
  unfold cacheTransfer
  constructor
  · intro ok
    obtain ⟨_, u, advertised, copied⟩ := EST.bind_ok.mp ok
    exact ⟨u, advertised, copied⟩
  · rintro ⟨u, advertised, copied⟩
    exact EST.bind_ok.mpr ⟨(), u, advertised, copied⟩

/-- A local hit or the complete installation sequence. Following a miss
the receiver checks its own store before reconsidering the order under
the delivery lock. A concurrent installation can supply the report. -/
public def Installation (order : Order) (claim : Claim) (registry : Registry)
    (transfer : Transfer) (report : Json) (s t : World) : Prop :=
  localStep order claim registry none none s = .ok (some report) t ∨
    ∃ a b c d tag evidence,
      localStep order claim registry none none s = .ok none a ∧
      Handoff.Tagged a tag b ∧
      transfer ⟨claim.reference, tag, registry.storeDir⟩ claim.root claim.table b = .ok () c ∧
      PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ #[claim.root] (some claim.table) c =
          .ok evidence d ∧
      localStep order claim registry none (some evidence) d = .ok (some report) t

/-- The transfer cannot supply the receipt for the receiving registry.
Every newly staged candidate follows a successful transfer action and
a fresh local capture against the provisioned worker's full table. -/
public theorem openCallWith_install
    (opened : openCallWith order registry transfer a = .ok call b)
    (action : q.action = .install)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      Installation order claim registry transfer report s t := by
  obtain ⟨echo, agreed, valid, claim, selected, dest, dir, ran⟩ := confirmed opened accepted
  refine ⟨echo, agreed, valid, claim, selected, dest, dir, ?_⟩
  rw [action] at ran
  unfold run at ran
  obtain ⟨prior, _, first, ran⟩ := EST.bind_ok.mp ran
  cases prior with
  | some => cases ran; exact .inl first
  | none =>
    obtain ⟨tag, _, generated, ran⟩ := EST.bind_ok.mp ran
    obtain ⟨evidence, _, received, ran⟩ := EST.bind_ok.mp ran
    obtain ⟨next, _, second, done⟩ := EST.bind_ok.mp ran
    cases next with
    | none => cases done
    | some =>
      cases done
      unfold stage at received
      obtain ⟨_, _, copied, verified⟩ := EST.bind_ok.mp received
      exact .inr ⟨_, _, _, _, tag, evidence, first, Handoff.tag_iff.mpr generated, copied, verified, second⟩

end Hydra.Store.NamedReceipt.Receiver
