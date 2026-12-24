module

public import HydraSystemLaws.Web.Jobsets.NamedPublication.History

/-!
# Named delivery deployment refinement

Composes cross-transport receiver confirmation agreement
(`Grpc.client_confirmed_agree`), cache installation and single-view transfer
(`Receiver.openCall_install`), and observation-only restart recovery against a
public read (`NamedPublication.Capture.restart`) over one decoded `claim`.
-/

namespace Hydra.Controller.NamedDelivery.DeploymentRefinement

open Hydra.Controller.NamedDelivery
open Hydra.Protocol.NamedDelivery
open Hydra.Store
open Hydra.Store.NamedReceipt
open Hydra.Store.PublicationEvidence (Artifact Coherent)
open Hydra.Store.PublicationRefinement (recordedView)
open Hydra.Store.PublicationRefinement.Joint (VerifiedRead Interprets)
open Hydra.Web.Jobsets
open Hydra.WP

/-- End-to-end refinement for a named delivery deployment over one order and
receiver registry, unifying the decoded `claim`, confirmed `report` JSON, and
post-install world `t₁` across:
1. Cross-transport confirmation agreement between a direct local receiver call
   and a paired unary gRPC call (`Grpc.client_confirmed_agree`).
2. Cache installation with verified capture, final live query, and single-view
   `Transfer` to any coherent receiver (`Receiver.openCall_install`).
3. Observation-only restart recovery starting from `t₁` under the same
   confirmed `report`, matching the same decoded handle as a public read with
   identical reachable closures and availability-loss criterion
   (`NamedPublication.Capture.restart`). -/
public theorem deployment_refinement
    {endpoint : Hydra.Transport.Grpc.Endpoint} {order : Order}
    {registry remote : Retention.Registry} {origin source : Nix.Client}
    {a b c d s₁ t₁ x y i j t₂ : World}
    {call peer : Call} {q : Request} {echoed echo : Request}
    {report reply restartReport : Lean.Json} {limit budget : Nat}
    {reference : String} {root : Artifact} {route : NamedPublication.Route}
    {publish : Publish} {state : System.FilePath}
    {direct : Option NamedDelivery.Command.DirectRoute}
    (opened : Receiver.openCall order registry origin a = .ok call b)
    (also : Receiver.openCall order remote source c = .ok peer d)
    (action : q.action = .install)
    (directOk : call q s₁ = .ok ⟨echoed, .confirmed report⟩ t₁)
    (returned : Grpc.client endpoint limit q i = .ok ⟨echo, .confirmed reply⟩ j)
    (decoded : Grpc.decodeRequest limit (Grpc.encodeRequest q) = some q)
    (pairedGrpc : Grpc.handle limit peer (Grpc.encodeRequest q) x =
      .ok (Grpc.encodeReply ⟨echo, .confirmed reply⟩, .ok) y)
    (captured : NamedPublication.Capture registry order reference root)
    (pairedRoute : route.Paired registry order reference)
    (first : order.checkReport report = .ok reference)
    (stable : ∀ prior u v, Issue.ReadConfirmation order direct state prior u v → prior = report)
    (restarted : NamedDelivery.Command.run order state true (route.call budget) publish direct t₁ =
      .ok restartReport t₂) :
    echoed = q ∧ echo = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ (actual : Lean.Json) (claim : Claim),
      order.check = .ok claim ∧ claim.root = root ∧
      registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      peer q x = .ok ⟨q, .confirmed actual⟩ y ∧
      Grpc.Received endpoint limit q (Grpc.encodeReply ⟨q, .confirmed actual⟩) ∧
      (reply == actual) = true ∧
      (∃ left right : Confirmed claim,
        NamedReceipt.encode left.retained = .ok report ∧
        NamedReceipt.encode right.retained = .ok actual ∧
        (Handoff.answer left).subject = (Handoff.answer right).subject ∧
        ∀ path : String,
          left.retained.original[path]? = right.retained.original[path]? ∧
          left.retained.observation.table[path]? = right.retained.observation.table[path]?) ∧
      Receiver.CacheInstallation order claim registry origin report s₁ t₁ ∧
      (∃ result : Confirmed claim,
        NamedReceipt.encode result.retained = .ok report ∧
        result.retained.handle.directory = registry.directory.toString ∧
        ∃ p u v w stdout before live,
          PublicationEvidence.capture registry.nix registry.client
            ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
            #[claim.root] (some result.retained.original) p =
            .ok result.retained.observation w ∧
          PublicationEvidence.Query registry.nix registry.client
            ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
            #[claim.root] before p u ∧
          PublicationEvidence.sameObservation before result.retained.observation.table = true ∧
          PublicationEvidence.Command registry.nix registry.client #["store", "verify", "--stdin"]
            (some (String.intercalate "\n" (claim.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
          PublicationEvidence.Query registry.nix registry.client
            ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
            #[claim.root] live v w ∧
          recordedView live = recordedView claim.table ∧
          ∀ worker receiver : JobPublication.DestinationObservation Artifact String,
            Coherent claim.table worker.references worker.resolve worker.accepted →
            (∀ path row, live[path]? = some row →
              receiver.resolve path = some (row.artifact path) ∧
              receiver.references (row.artifact path) = {r | r ∈ row.references}) →
            (∀ path ∈ claim.table.toList.map Prod.fst, ∀ artifact,
              receiver.resolve path = some artifact → artifact ∈ receiver.accepted) →
            JobPublication.Transfer worker receiver {claim.root}) ∧
      (∃ r₁ r₂, Issue.ReadConfirmation order direct state report r₁ r₂ ∧
        ∃ (retry publicRead : Confirmed claim), ∃ u₁ v₁ x₁ y₁ earlier later k₁ k₂,
          NamedReceipt.observe claim registry reference u₁ = .ok retry v₁ ∧
          NamedReceipt.observe claim registry reference x₁ = .ok publicRead y₁ ∧
          retry.retained.handle = publicRead.retained.handle ∧
          VerifiedRead registry earlier retry.retained k₁ ∧
          VerifiedRead registry later publicRead.retained k₂ ∧
          ∀ (previous view : JobPublication.DestinationObservation Artifact String),
            Interprets registry earlier retry.retained k₁ previous →
            Interprets registry later publicRead.retained k₂ view →
            Availability.referenceClosure view.resolved.refersTo {root} =
              Availability.referenceClosure previous.resolved.refersTo {root} ∧
            ∀ lost, Availability.usable view.resolved.refersTo (view.accepted \ lost) {root} ↔
              Disjoint (Availability.referenceClosure previous.resolved.refersTo {root}) lost) := by
  obtain ⟨echoedEq, echoEq, actual, claim, peerCall, recv, cmp, checked, agreePairs⟩ :=
    Grpc.client_confirmed_agree opened also directOk returned decoded pairedGrpc
  obtain ⟨_, orderEq, reqOk, claim', checked', dest', dir', install', instBody⟩ :=
    Receiver.openCall_install opened action directOk
  cases Except.ok.inj (checked'.symm.trans checked)
  obtain ⟨r₁, r₂, readConf, claim'', checked'', rootEq, restartBody⟩ :=
    NamedPublication.Capture.restart captured pairedRoute first stable restarted
  cases Except.ok.inj (checked''.symm.trans checked)
  exact ⟨echoedEq, echoEq, orderEq, reqOk, actual, claim, checked, rootEq, dest', dir',
    peerCall, recv, cmp, agreePairs, install', instBody, r₁, r₂, readConf, restartBody⟩

end Hydra.Controller.NamedDelivery.DeploymentRefinement
