module

public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraDeliveryNixLaws.NamedDelivery.Publication.Managed
public import HydraSystemLaws.Delivery.NamedDelivery.Publication
import all HydraDeliveryNix.NamedDelivery.Publication.Managed

namespace Hydra.Controller.NamedDelivery.Publication.Managed

open Lean Store Agent

local notation "World" => ST.Internal.Void IO.RealWorld

/-- Supply the authenticated registration, enrolled selection and successful
terminal receipt. The reader premises identify the protected issuance
entry and actual receiver for that order. An observation accepted at the
terminal NAR preserves the invocation, selected output, full dispatch,
launch and citation, first reference and complete receiving table. -/
public theorem received {origin project jobset trigger receiver route registration item}
    {h : Control.DispatchHandle} {receipt : NativeResult.Receipt h .named}
    {q : Query} {e : Entry} {order : Order} {reference : String}
    {lookup : Query → IO (Option Entry)} {call : Call}
    {registry : Retention.Registry} {transfer : NamedReceipt.Transfer} {a b s u t : World}
    (projected : query origin project jobset trigger receiver route registration item receipt = .ok q)
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (opened : NamedReceipt.Receiver.openCallWith order registry transfer a = .ok call b)
    (ok : reader lookup call q s = ⟨.observed receipt.result.artifact, t⟩) :
    item.origin.attempt.number = 0 ∧
    e.issued.request.selection = ⟨"/managed/" ++ origin, project, jobset, trigger,
      toString item.origin.attempt.invocation, item.origin.name, item.origin.selection⟩ ∧
    e.issued.request.receiver = receiver ∧ e.issued.request.history = route.history ∧
    e.issued.request.scope = route.scope ∧ handle e.winner = h ∧
    (e.registration? == some registration) = true ∧
    ∃ evidence, String.fromUTF8? item.evidence = some evidence ∧
      (e.issued.evidence == toJson (item.ordinal, evidence)) = true ∧
      (order == e.issued.order) = true ∧ order.checkReport e.first = .ok reference ∧
      permits receipt.result.artifact order ∧
      ∃ held claim, NamedReceipt.decode e.winner.retained e.issued.request.source = .ok held ∧
        order.check = .ok claim ∧ held.root = receipt.result.artifact ∧ claim.root = held.root ∧
        registry.destination = claim.destination ∧ registry.directory.toString = order.directory ∧
        ∃ x y result, NamedReceipt.observe claim registry reference x = .ok result y ∧
          result.retained.observation.roots = #[receipt.result.artifact] ∧
          (∀ p : String, held.table[p]? = result.retained.observation.table[p]?) ∧
          ∃ z, PublicationRefinement.Joint.VerifiedRead registry
            (NamedReceipt.Handoff.answer result).tag result.retained z := by
  obtain ⟨zero, selection, target, history, scope, winner, _, _, same, launch, _, issued, pinned⟩ :=
    bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, held, claim, decoded, checked, worker, root, dest, dir, active⟩ :=
    observed_read found bound opened ok
  unfold query at projected
  dsimp only at projected
  split at projected
  case isFalse => contradiction
  split at projected
  case h_2 => contradiction
  rename_i evidence text
  cases descriptor : LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor with
  | error => rw [descriptor] at projected; cases projected
  | ok pair =>
    rw [descriptor] at projected
    cases projected
    exact ⟨zero, selection.symm, target.symm, history.symm, scope.symm, winner.symm,
      launch, evidence, text, same, issued, pinned, permits_iff.mpr ⟨_, checked, root⟩,
      held, claim, decoded, checked, worker, root.trans worker.symm, dest, dir, active⟩

end Hydra.Controller.NamedDelivery.Publication.Managed
