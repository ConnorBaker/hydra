module

public import HydraDeliveryLaws.Protocol.NamedDelivery
public import HydraDeliveryFiles.NamedDelivery.Command
public import HydraDeliveryFilesLaws.NamedDelivery.Command
public import HydraDeliveryNix.Store.NamedReceipt.Receiver
public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraDeliveryNix.NativePublication
public import HydraFoundationProof.WP
import all HydraDelivery.NamedDelivery
import all HydraDeliveryFiles.NamedDelivery.Command
import all HydraDeliveryNix.Store.NamedReceipt.Receiver
import all HydraDeliveryNix.NamedDelivery.Publication.Managed
import all HydraDeliveryNix.NativePublication
import all HydraStoreNixLaws.NamedReceipt

namespace Hydra.Controller.NamedDelivery.Command

open Lean Store NamedReceipt
open Hydra.WP Std.WP
variable {order : Order} {registry : Retention.Registry} {a b s t : World}

section
set_option experimental.vcgen true

private theorem route {host receiver port limit claim}
    (ok : checkRoute order host receiver port limit s = .ok claim t) :
    order.receiver = receiver := by
  apply Triple.of_ok ok; unfold checkRoute; vcgen; grind

private theorem same_receiver {other : Order} (same : (other == order) = true) :
    other.receiver = order.receiver := by
  cases other; cases order
  simp only [BEq.beq, instBEqOrder.beq, Bool.and_eq_true, decide_eq_true_eq] at same
  exact same.1

private theorem sender_route {senderFile senderPath cfg other}
    (ok : sender senderFile senderPath a = .ok (cfg, other) b) :
    cfg.receiver = other.receiver := by
  apply Triple.of_ok ok; unfold sender; vcgen; try grind
  subst_vars; rename_i hEq; cases hEq; exact (route (by assumption)).symm

private theorem listener_route {file path cfg order}
    (ok : listener file path s = .ok (cfg, order) t) :
    cfg.receiver = order.receiver ∧ cfg.directory = order.directory := by
  apply Triple.of_ok ok; unfold listener; vcgen; all_goals try grind
  · subst_vars; rename_i hEq; cases hEq; exact (route (by assumption)).symm

/-- The two protected policies agree on the intended receiver whenever
the orders read by the sender and listener compare equal. -/
public theorem route_agreement {file path senderFile senderPath cfg policy other}
    (left : sender senderFile senderPath a = .ok (policy, other) b)
    (right : listener file path s = .ok (cfg, order) t)
    (same : (other == order) = true) :
    policy.receiver = cfg.receiver ∧ cfg.receiver = order.receiver ∧
    cfg.directory = order.directory := by
  obtain ⟨hRecv, hDir⟩ := listener_route right
  exact ⟨(sender_route left).trans ((same_receiver same).trans hRecv.symm), hRecv, hDir⟩

end

end Hydra.Controller.NamedDelivery.Command

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Retention Controller.NamedDelivery
open Hydra.WP Std.WP
variable {order : Order} {claim : Claim} {registry : Registry} {a b s t : World}

section
set_option experimental.vcgen true

private theorem saved {raw ref}
    (ok : confirmedMarker order claim registry s = .ok (raw, ref) t) :
    ∃ u v report,
      IO.FS.readFile (registry.directory / (claim.key ++ ".delivery.json")) u = .ok raw v ∧
      raw = record order report ∧ checkReport claim order.directory report = .ok ref := by
  apply Triple.of_ok ok; unfold confirmedMarker; vcgen; subst_vars; grind

/-- A confirmation on the recovery-only route requires the same protected
order and first report at startup and on this call, and two live checks at
that exact reference. Only the later check supplies the reply. -/
public theorem resumeOnly_confirmed {call : Call} {q echo : Request} {report : Json}
    (opened : resumeOnly order registry a = .ok call b)
    (accepted : call q s = .ok ⟨echo, .confirmed report⟩ t) :
    echo = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim ref first, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      (q.action == .probe || q.action == .observe ref) = true ∧
      checkReport claim order.directory first = .ok ref ∧
      ∃ i j k l u v x y, ∃ prior result : Confirmed claim,
        IO.FS.readFile (registry.directory / (claim.key ++ ".delivery.json")) i =
          .ok (Json.mkObj [("order", toJson order), ("report", first)]).compress j ∧
        observe claim registry ref k = .ok prior l ∧
        IO.FS.readFile (registry.directory / (claim.key ++ ".delivery.json")) u =
          .ok (Json.mkObj [("order", toJson order), ("report", first)]).compress v ∧
        observe claim registry ref x = .ok result y ∧
        result.retained.handle.reference = ref.toUTF8 ∧
        encode result.retained = .ok report ∧ result.retained.observation.roots = #[claim.root] ∧
        ∀ path : String, claim.table[path]? = result.retained.observation.table[path]? := by
  change id _
  apply Triple.of_ok opened; unfold resumeOnly; vcgen; subst_vars; try grind
  rename_i hSel hBound raw ref uStart hStart prior _ hPrior
  simp only [Bool.and_eq_true, beq_iff_eq] at hBound
  apply Triple.of_ok accepted; dsimp only; vcgen; all_goals subst_vars; try grind
  dsimp only [id]
  rename_i hValid _ _ _ hCurr hMatched _ hLive _ hEnc hEq
  cases hEq; simp only [Bool.and_eq_true] at hValid
  rw [eq_of_beq hMatched] at hCurr
  obtain ⟨_, _, first, read, same, checked⟩ := saved hStart
  obtain ⟨_, _, _, again, _⟩ := saved hCurr
  rw [same] at read again
  exact ⟨rfl, hValid.1.1, hValid.1.2, claim, ref, first, hSel, hBound.1, hBound.2, hValid.2,
    checked, _, _, _, _, _, _, _, _, prior, result, read, hPrior, again, hLive,
    (Handoff.observe_returns hLive).2, hEnc, result.roots, result.metadata_eq⟩

end

end Hydra.Store.NamedReceipt.Receiver

namespace Hydra.Controller.NamedDelivery.Publication.Managed

/-- The authorized root includes path, NAR hash and NAR size. -/
public theorem permits_iff {expected order} :
    permits expected order ↔ ∃ claim, order.check = .ok claim ∧ claim.root = expected := by
  unfold permits; cases order.check <;> simp [Except.toOption, Option.any]

end Hydra.Controller.NamedDelivery.Publication.Managed

namespace Hydra.Controller.NativePublication

open Hydra.Store

/-- The observation checked the exact root path, NAR hash and size. -/
public theorem Current.exactRoot {destination : Destination} {result : Completed}
    (current : Current destination result) :
    current.retained.observation.roots = #[result.receipt.result.artifact] :=
  ((box (Checked destination result)).get current).exactRoot

/-- For a version 2 worker receipt the live observation has the committed
closure digest. Identifying tables requires collision freedom on this pair. -/
public theorem Current.closure_digest {destination : Destination} {result : Completed}
    (current : Current destination result) {digest : String}
    (recorded : result.receipt.closureSha256? = some digest) :
    digest = PublicationEvidence.closureSha256 current.retained.observation.table := by
  have matched := ((box (Checked destination result)).get current).exactClosure
  rw [recorded, Option.all_some, beq_iff_eq] at matched
  exact matched

end Hydra.Controller.NativePublication
