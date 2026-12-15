module

public import HydraDeliveryLaws.NamedReceipt.Receiver
public import HydraStoreLaws.PublicationRefinement.Joint.Retention
import all HydraDeliveryLaws.NamedReceipt.Receiver
import all HydraDelivery.Store.NamedReceipt.Receiver
import all HydraStore.PublicationEvidence
import all Init.System.ST

/-! The cache supplies metadata and a route for missing bytes. The staged
capture and the confirmation are separate receiving observations. -/

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Controller.NamedDelivery PublicationEvidence PublicationRefinement

local notation "World" => ST.Internal.Void IO.RealWorld

variable {order : Order} {registry : Retention.Registry} {origin : Nix.Client}
  {a b s t : World} {call : Call} {q echoed : Request} {report : Json}

/-- A local hit, or a checked advertisement and copy followed by independent
receiving verification and a second local decision. The registry may find
another installer's pin at that decision. -/
public def CacheInstallation (order : Order) (claim : Claim) (registry : Retention.Registry)
    (origin : Nix.Client) (report : Json) (s t : World) : Prop :=
  localStep order claim registry none none s = .ok (some report) t ∨
    ∃ a b c d e f g h tag advertised stdout, ∃ evidence : Receipt, ∃ before after out,
      localStep order claim registry none none s = .ok none a ∧ Handoff.Tagged a tag b ∧
      Query registry.nix origin ⟨claim.reference, tag, registry.storeDir⟩
        #[claim.root] advertised b c ∧
      checkClosure advertised #[claim.root] = true ∧
      recordedView advertised = recordedView claim.table ∧
      Command registry.nix origin #["store", "verify", "--no-contents", "--stdin"]
        (some (String.intercalate "\n" (advertised.toList.map Prod.fst) ++ "\n")) stdout c d ∧
      origin.copyTo registry.nix registry.client claim.root.path d = .ok () e ∧
      capture registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
        #[claim.root] (some claim.table) e = .ok evidence h ∧
      Query registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
        #[claim.root] before e f ∧
      recordedView before = recordedView claim.table ∧
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (claim.table.toList.map Prod.fst) ++ "\n")) out f g ∧
      Query registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
        #[claim.root] after g h ∧
      recordedView after = recordedView claim.table ∧
      evidence.table.toList = claim.table.toList ∧
      localStep order claim registry none (some evidence) h = .ok (some report) t

private theorem cache_installation {claim : Claim}
    (steps : Installation order claim registry (cacheTransfer registry.nix origin registry.client)
      report s t) : CacheInstallation order claim registry origin report s t := by
  rcases steps with hit | ⟨_, _, _, _, tag, receipt, miss, generated, copied, captured, done⟩
  · exact .inl hit
  obtain ⟨_, check, copy⟩ := cacheTransfer_iff.mp copied
  obtain ⟨_, _, _, query, closed, ad, trust⟩ := checkAdvertisement_calls check
  obtain ⟨_, _, _, expected, _, _, _, _, _, first, left, verify, last, right⟩ := capture_calls captured
  have rows := expected claim.table rfl
  have same : sameMetadata receipt.table claim.table = true := decide_eq_true rows
  have views : recordedView receipt.table = recordedView claim.table :=
    Joint.recordedView_eq ((sameObservation_iff ..).mpr fun p => by rw [sameMetadata_lookup same])
  rw [rows] at verify
  exact .inr ⟨_, _, _, _, _, _, _, _, tag, _, _, receipt, _, _, _, miss, generated,
    query, closed, (Joint.recordedView_eq ad).symm, trust, copy, captured, first,
    (Joint.recordedView_eq left).trans views, verify, last,
    (Joint.recordedView_eq right).symm.trans views, rows, done⟩

/-- The actual confirmation verifies the same graph as the worker claim,
including on a local hit. Interpret the final registrations and acceptance
of the verified addresses in a single receiver view. A miss additionally
checks the supplying cache and stages a candidate before confirming. -/
public theorem openCall_install
    (opened : openCall order registry origin a = .ok call b)
    (action : q.action = .install)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    echoed = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      CacheInstallation order claim registry origin report s t ∧
      ∃ result : Confirmed claim, encode result.retained = .ok report ∧
        result.retained.handle.directory = registry.directory.toString ∧
        ∃ x u v w stdout before live,
          capture registry.nix registry.client
            ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
            #[claim.root] (some result.retained.original) x = .ok result.retained.observation w ∧
          Query registry.nix registry.client
            ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
            #[claim.root] before x u ∧
          sameObservation before result.retained.observation.table = true ∧
          Command registry.nix registry.client #["store", "verify", "--stdin"]
            (some (String.intercalate "\n" (claim.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
          Query registry.nix registry.client
            ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
            #[claim.root] live v w ∧
          recordedView live = recordedView claim.table ∧
          ∀ worker receiver : JobPublication.DestinationObservation Artifact String,
            Coherent claim.table worker.references worker.resolve worker.accepted →
            (∀ path row, live[path]? = some row →
              receiver.resolve path = some (row.artifact path) ∧
                receiver.references (row.artifact path) = {p | p ∈ row.references}) →
            (∀ path ∈ claim.table.toList.map Prod.fst, ∀ artifact,
              receiver.resolve path = some artifact → artifact ∈ receiver.accepted) →
            JobPublication.Transfer worker receiver {claim.root} := by
  unfold openCall at opened
  obtain ⟨echo, agreed, valid, claim, checked, dest, dir, steps⟩ :=
    openCallWith_install opened action accepted
  obtain ⟨_, _, _, other, checked', _, _, result, encoded, directory, _, _, _, captured⟩ :=
    openCallWith_confirmed opened accepted
  cases Except.ok.inj (checked'.symm.trans checked)
  obtain ⟨_, _, _, _, _, _, _, _, _, first, agreedRows, verify, last, same⟩ := capture_calls captured
  have rows := of_decide_eq_true result.exactMetadata
  rw [← rows] at verify
  refine ⟨echo, agreed, valid, _, checked, dest, dir, cache_installation steps,
    result, encoded, directory, _, _, _, _, _, _, _, captured, first, agreedRows, verify, last, ?_, ?_⟩
  · apply Eq.symm
    exact Joint.recordedView_eq ((sameObservation_iff ..).mpr fun p => by
      rw [result.metadata_eq p]
      exact (sameObservation_iff ..).mp same p)
  · intro worker receiver source registered trusted
    rw [rows] at trusted
    exact named_receipt_transfer result source (Joint.verified_rows same registered trusted)

open Availability

/-- A receiving capture checks every recorded path. Its final registrations
and verification must admit a common interpretation. The collection test
varies availability alone, keeping resolution and references fixed. -/
@[expose] public def VerifiedGraph (registry : Retention.Registry) {claim : Claim}
    (result : Confirmed claim) : Prop :=
  ∃ x u v w stdout before live,
    capture registry.nix registry.client
      ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
      #[claim.root] (some result.retained.original) x = .ok result.retained.observation w ∧
    Query registry.nix registry.client
      ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
      #[claim.root] before x u ∧
    sameObservation before result.retained.observation.table = true ∧
    Command registry.nix registry.client #["store", "verify", "--stdin"]
      (some (String.intercalate "\n" (claim.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
    Query registry.nix registry.client
      ⟨registry.destination, (Handoff.answer result).tag, registry.storeDir⟩
      #[claim.root] live v w ∧
    sameObservation result.retained.observation.table live = true ∧
    ∀ receiver : JobPublication.DestinationObservation Artifact String,
      (∀ path row, live[path]? = some row →
        receiver.resolve path = some (row.artifact path) ∧
          receiver.references (row.artifact path) = {p | p ∈ row.references}) →
      (∀ path ∈ claim.table.toList.map Prod.fst, ∀ artifact,
        receiver.resolve path = some artifact → artifact ∈ receiver.accepted) →
      let recorded := recordedView claim.table
      let reachable := referenceClosure recorded.resolved.refersTo {claim.root}
      referenceClosure receiver.resolved.refersTo {claim.root} = reachable ∧
        reachable ⊆ receiver.accepted ∧
        Set.EqOn (fun x => receiver.resolve x.path) some reachable ∧
        Set.EqOn receiver.references recorded.references reachable ∧
        ∀ lost : Set Artifact,
          usable receiver.resolved.refersTo (receiver.accepted \ lost) {claim.root} ↔
            Disjoint reachable lost

/-- Every positive reply carries the same graph guarantee, including a
probe or observation after a lost reply. The transfer supplies no proof
of continued custody. -/
public theorem openCallWith_graph {transfer : Transfer}
    (opened : openCallWith order registry transfer a = .ok call b)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    ∃ claim, order.check = .ok claim ∧
      ∃ result : Confirmed claim, encode result.retained = .ok report ∧
        VerifiedGraph registry result := by
  obtain ⟨_, _, _, claim, checked, _, _, result, encoded, _, _, _, _, captured⟩ :=
    openCallWith_confirmed opened accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, first, left, verify, last, same⟩ := capture_calls captured
  have rows := of_decide_eq_true result.exactMetadata
  rw [← rows] at verify
  refine ⟨claim, checked, result, encoded, _, _, _, _, _, _, _, captured,
    first, left, verify, last, same, ?_⟩
  intro receiver registered trusted
  rw [rows] at trusted
  obtain ⟨graph, available, resolves, references⟩ :=
    named_receipt_graph result (Joint.verified_rows same registered trusted)
  refine ⟨graph, available, resolves, references, fun lost => ?_⟩
  rw [usable_iff, graph, Set.subset_sdiff, and_iff_right available]

/-- The final verification and registrations of a confirmed cache install
determine the graph reachable from the claimed root, including its lookup.
The caller supplies a single faithful receiving view of these two calls. -/
public theorem openCall_graph
    (opened : openCall order registry origin a = .ok call b)
    (action : q.action = .install)
    (accepted : call q s = .ok ⟨echoed, .confirmed report⟩ t) :
    ∃ claim, order.check = .ok claim ∧ CacheInstallation order claim registry origin report s t ∧
      ∃ result : Confirmed claim, encode result.retained = .ok report ∧
        VerifiedGraph registry result := by
  unfold openCall at opened
  obtain ⟨_, _, _, claim, checked, _, _, steps⟩ := openCallWith_install opened action accepted
  obtain ⟨other, selected, result, encoded, graph⟩ := openCallWith_graph opened accepted
  cases Except.ok.inj (selected.symm.trans checked)
  exact ⟨claim, checked, cache_installation steps, result, encoded, graph⟩

end Hydra.Store.NamedReceipt.Receiver
