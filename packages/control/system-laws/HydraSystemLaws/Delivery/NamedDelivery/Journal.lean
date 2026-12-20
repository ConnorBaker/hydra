module

public import HydraDeliveryPostgres.NamedDelivery.Journal.Handoff
public import HydraDeliveryPostgres.NamedDelivery.Journal.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
public import HydraSystemLaws.Delivery.NamedDelivery.Grpc
public import HydraSystemLaws.Delivery.NamedDelivery.Publication
public import HydraSystemLaws.Delivery.ManagedPublication.Reclaim
public import HydraSystemLaws.Store.NamedReceipt.Guard
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Interval
public import HydraDeliveryPostgresLaws.NamedDelivery.Journal
public import HydraDeliveryPostgresLaws.NamedDelivery.Journal.Read
public import HydraDeliveryPostgresLaws.NamedDelivery.Journal.Group
public import HydraDeliveryPostgresLaws.NamedDelivery.Managed.PlacementQuery
public import HydraFoundationProof.WP
import all HydraDeliveryPostgres.NamedDelivery.Journal.Handoff
import all HydraDeliveryPostgres.NamedDelivery.Journal.Group
import all HydraDeliveryPostgres.NamedDelivery.Journal.Read
import all HydraDelivery.NamedDelivery
import all HydraDelivery.NamedDelivery.Publication
import all HydraStoreNixLaws.Runtime.NamedReceipt.Handoff
import all HydraStoreApi.NamedReceipt.Report
import all HydraSystemLaws.Delivery.NamedDelivery.Grpc
import all HydraSystemLaws.Delivery.ManagedPublication.Reclaim
import HydraStore.Retention
import HydraStore.PublicationEvidence

namespace Hydra.Controller.NamedDelivery.Postgres.Journal

open Lean Store Store.Retention Store.PublicationRefinement.Joint
open Store.NamedReceipt hiding observe
open Protocol.NamedDelivery NamedDelivery.Publication
open Hydra.WP Std.WP

/-- A successful handoff loads the exact protected issue and first report,
verifies its receiving closure afresh, and requests release of just the
authorized source under the receiving operation's shared use lock.
The release can finish or repeat an earlier retirement. -/
public theorem releaseSource_checked {j : Journal} {scope : Scope} {pin : ReleasePin}
    {receiver : Registry} {authority : ReleaseAuthority} {s t : World}
    (ok : j.releaseSource scope pin receiver authority s = .ok () t) :
    ∃ (state : State scope) (first : Json) (claim : Claim) (result : Confirmed claim) (a b c : World),
      j.load scope s = .ok (some state) a ∧ (toJson state.event).compress = (toJson pin.issue).compress ∧
      state.first = some first ∧ state.event.order.check = .ok claim ∧
      claim.root = scope.artifact ∧ claim.source = pin.source ∧
      claim.source.directory ≠ receiver.directory.toString ∧ state.event.order.checkReport first = .ok pin.reference ∧
      Handoff.recheck claim receiver first a = .ok result b ∧ (Handoff.answer result).reference = pin.reference.toUTF8 ∧
      result.retained.observation.roots = #[scope.artifact] ∧
      (∀ path : String, claim.table[path]? = result.retained.observation.table[path]?) ∧
      VerifiedRead receiver (Handoff.answer result).tag result.retained c ∧
      UsedBy receiver claim.key result.retained (RecordedRelease authority pin.source) b t := by
  apply Triple.of_ok ok; unfold releaseSource; set_option experimental.vcgen true in vcgen
  rename_i _ a loaded st hst first prior claim selected same ref reported accepted b seen res u held hres hu
  subst hst hres hu; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at same
  obtain ⟨⟨⟨⟨issue, handle⟩, dirEq⟩, dest⟩, dir⟩ := same
  obtain ⟨saved, checked, _, _, linked⟩ := Handoff.recheck_returns seen
  have report : st.event.order.checkReport first = .ok saved.reference := by
    unfold Handoff.checkSaved at checked; change order.checkReport first = _
    simp only [Order.checkReport, selected, bind, Except.bind, Receiver.checkReport, pure, Except.pure]
    rw [← dirEq, ← dest, checked]
  have refEq := (Except.ok.inj (report.symm.trans reported)).trans (beq_iff_eq.mp accepted)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, old, valid, root⟩ := st.bound
  cases Except.ok.inj (valid.symm.trans selected)
  have active := seen; unfold Handoff.recheck at active; rw [checked] at active
  obtain ⟨_, _, _, _, _, observed, tag⟩ := Handoff.observe_active active
  obtain ⟨_, _, c, captured⟩ := Handoff.active_capture observed
  refine ⟨st, first, claim, result, a, b, c, loaded, issue, prior, selected, root, handle, by rwa [dirEq],
    by rw [← refEq]; exact report, seen, by rw [linked, ← refEq]; exact saved.canonical,
    by rw [result.roots, root], result.metadata_eq, by rw [tag]; exact retained_read captured, ?_⟩
  refine (Registry.withUse_checked held).2.map fun x y ran => ?_
  apply Triple.of_ok ran; set_option experimental.vcgen true in vcgen
  rename_i _ released _ call hres hstate; cases released <;> cases hres; subst hstate
  exact ReleaseAuthority.release_recorded call

variable {j : Journal} {scope : Scope} {s t : World} {call : Call} {root : PublicationEvidence.Artifact}

/-- An unconfirmed issue ends the read at the journal, before any receiver call. -/
public theorem pending {state : State scope} (read : j.load scope s = .ok (some state) t)
    (noneYet : state.first = none) :
    reader (j.lookup scope.directory scope.artifact) call scope.query s = ⟨.missing, t⟩ := by
  apply Publication.missing; unfold lookup
  exact Triple.ok_of (by
    have hload : j.load ⟨scope.query, scope.directory, scope.artifact⟩ s = .ok (some state) t := read
    set_option experimental.vcgen true in vcgen <;> simp_all)

-- JSON comparison alone would not prove this. The assembler copies the
-- original receipt without reserializing it, and all other fields are strings.
private theorem assembled {q : Query} {entry : Entry} {order : Order} {reference : String}
    (bound : bindEntry q entry = some (order, reference)) : order = entry.issued.order := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, made, compared, _⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, same, _⟩ := Issue.attributed made
  cases original : entry.issued.order; cases order; simp_all [BEq.beq, instBEqOrder.beq]

private theorem returned {order : Order} {reference : String}
    (ok : observe order reference call s = .ok (.observed root) t) :
    ∃ claim nonce report u, order.check = .ok claim ∧ claim.root = root ∧
      let q : Request := ⟨order, nonce, .observe reference⟩; ∃ echo, call q u = .ok ⟨echo, .confirmed report⟩ t := by
  apply Triple.of_ok ok; unfold observe; set_option experimental.vcgen true in vcgen
  · contradiction
  · rename_i _ _ world hsend ack sent h1 h2; cases h1; cases h2; rw [sent] at hsend
    obtain ⟨same, expected, checked, _⟩ := confirmed (by assumption) ack
    obtain ⟨_, nonce, ⟨echo, _⟩, u', routed, request, reply, _⟩ := send_origin (call := call) (p := .observe) (exchange_iff.mpr hsend)
    rw [expected] at routed; rw [same] at request; subst_vars
    exact ⟨_, nonce, _, u', checked, rfl, echo, exchange_iff.mp request⟩

/-- The successful reader actually loaded a confirmed issue and challenged
its exact stored order at the first receiving reference. -/
public theorem observed (ok : reader (j.lookup scope.directory scope.artifact) call scope.query s = ⟨.observed root, t⟩) :
    ∃ state : State scope, ∃ first u reference claim,
      j.load scope s = .ok (some state) u ∧ state.first = some first ∧
      Issue.assemble scope.query.selection.job scope.query.selection.output scope.query.citation
        state.winner ⟨scope.query.receiver, state.event.request.directory⟩ state.event.request.source
        state.event.order.receipt = .ok state.event.order ∧
      state.event.order.checkReport first = .ok reference ∧
      state.event.order.check = .ok claim ∧ claim.root = root ∧ root = scope.artifact ∧
      observe state.event.order reference call u = .ok (.observed root) t := by
  obtain ⟨e, u, order, ref, found, bound, done⟩ := observed_iff.mp ok
  have same := assembled bound; obtain ⟨_, _, _, _, _, _, _, _, _, _, issued, _, pinned⟩ := bindEntry_iff.mp bound
  subst order
  have ⟨state, first, loaded, saved, horder⟩ : ∃ state : State scope, ∃ first,
      j.load scope s = .ok (some state) u ∧ state.first = some first ∧
      e = ⟨state.event.toRecord, state.winner, first, state.event.registration?⟩ := by
    apply Triple.of_ok found; unfold lookup; set_option experimental.vcgen true in vcgen
    · rename_i _ _ _ _ st _ _ _; cases hfirst : st.first <;> simp_all
    · contradiction
  subst horder
  obtain ⟨_, _, _, _, _, _, _, _, _, _, claim, checked, artifact⟩ := state.bound
  obtain ⟨_, _, _, _, checked', rootEq, _⟩ := returned done
  rw [show state.event.order.check = _ from checked] at checked'; cases checked'
  exact ⟨state, first, _, ref, claim, loaded, saved, issued, pinned, checked, rootEq, rootEq.symm.trans artifact, done⟩

/-- A successful client observation issued a challenge at the recovered
reference. Pair that exchange with the appointed handler to recover the
actual full-table capture. The handler pairing is external. -/
public theorem observed_client {endpoint limit order reference claim} (checked : Order.check order = .ok claim)
    (ok : observe order reference (Grpc.client endpoint limit) s = .ok (.observed root) t) :
    ∃ nonce report u,
      let q : Request := ⟨order, nonce, .observe reference⟩
      let bytes := Grpc.encodeReply ⟨q, .confirmed report⟩
      Grpc.client endpoint limit q u = .ok ⟨q, .confirmed report⟩ t ∧ Grpc.Received endpoint limit q bytes ∧
      ∀ registry transfer peer a b x y,
        Receiver.openCallWith order registry transfer a = .ok peer b →
        Grpc.handle limit peer (Grpc.encodeRequest q) x = .ok (bytes, .ok) y →
        registry.destination = claim.destination ∧ registry.directory.toString = order.directory ∧
        ∃ result : Confirmed claim, ∃ v w z,
          NamedReceipt.observe claim registry reference v = .ok result w ∧
          result.retained.handle.reference = reference.toUTF8 ∧ result.retained.observation.roots = #[root] ∧
          (∀ path : String, claim.table[path]? = result.retained.observation.table[path]?) ∧
          VerifiedRead registry (Handoff.answer result).tag result.retained z := by
  obtain ⟨_, nonce, report, u, check, rootEq, echo, invoked⟩ := returned ok
  rw [checked] at check; cases check
  obtain ⟨same, received, accepted⟩ := Grpc.client_received invoked
  change echo = _ at same; subst echo
  refine ⟨nonce, report, u, invoked, received, fun registry transfer peer a b x y opened paired => ?_⟩
  obtain ⟨_, decoded, _, _, _, action⟩ := Grpc.client_decoded invoked
  obtain ⟨_, _, _, _, _, _, _, _, _, selected, dest, dir, result, v, w, z, live, _, roots, rows, verified⟩ :=
    Grpc.handle_observe opened decoded action paired accepted
  rw [checked] at selected; cases selected
  exact ⟨dest, dir, result, v, w, z, live, (Handoff.observe_returns live).2, by rw [roots, rootEq], rows, verified⟩

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres.ManagedObservation

/-- A fresh read on a replacement process uses the original trigger
registration and the result at the successful index of the whole group.
The selected scope is independent of the journal being read. -/
public theorem observed_group {link render project jobset token placement id target a}
    (selected : scheduledGroup link render project jobset token placement id target a = .ok scope s)
    (ok : reader (j.lookup scope.directory scope.artifact) call scope.query s = ⟨.observed root, t⟩) :
    ∃ trigger b text registration grant item key c o result,
      Reconcile.groupTrigger link (toJson (project, jobset)).compress token.toUTF8 placement a = .ok trigger b ∧
      String.fromUTF8? trigger.run.binding = some text ∧ Json.parse text = .ok registration ∧
      Successor.Observation.inspectAnyGroup link render (toJson (project, jobset)).compress token.toUTF8
        placement id b = .ok (some (grant, some (item, key))) c ∧
      readPlacementResult (fun h bytes => Agent.NativeResult.read h bytes .named)
        (link.destination.writer · true) link.destination.config link.route.history link.route.scope
        link.rule item key c = .ok ⟨o, some result⟩ s ∧
      root = result.evidence.result.artifact ∧
      scope.query.citation.offers = Array.ofFn (Managed.placementOffer o) ∧ scope.query.registration = some registration ∧
      ∃ state : State scope, ∃ first u reference claim,
        j.load scope s = .ok (some state) u ∧ state.first = some first ∧
        (scope.query.citation == state.event.citation) = true ∧ (some registration == state.event.registration?) = true ∧
        state.event.order.receiver = target.receiver ∧ state.event.order.directory = target.directory ∧
        handle state.winner = dispatch result.grant.row.call result.grant.row.assignment ∧
        state.event.order.checkReport first = .ok reference ∧
        state.event.order.check = .ok claim ∧ claim.root = root ∧
        observe state.event.order reference call u = .ok (.observed root) t ∧
        ∃ held, NamedReceipt.decode state.winner.retained state.event.request.source = .ok held ∧
          held.root = root ∧ ∀ path : String, claim.table[path]? = held.table[path]? := by
  obtain ⟨_, _, _, reg, _, _, _, _, _, _, trigger, text, parsed, inspected, result, placed⟩ := scheduledGroup_read selected
  obtain ⟨q, directory, art, offers, winner⟩ := ofPlacement_checked placed
  obtain ⟨_, _, _, registered, receiver, _⟩ := Managed.placementQuery_checked q
  obtain ⟨state, first, _, ref, claim, loaded, saved, issued, pinned, checked, same, rootEq, live⟩ := observed ok
  obtain ⟨_, _, _, _, _, _, _, route, _, _, _, held, _, _, _, _, _, _, _, checked', decoded, _, _, _, heldRoot, rows⟩ :=
    Issue.attributed issued
  rw [checked] at checked'; cases checked'
  obtain ⟨_, _, _, dir, citation, _, binding, _, assigned, _⟩ := state.bound
  rw [registered] at binding
  exact ⟨_, _, _, reg, _, _, _, _, _, _, trigger, text, parsed, inspected, result, rootEq.trans art, offers, registered,
    state, first, _, ref, claim, loaded, saved, citation, binding, by rw [route]; exact receiver,
    by rw [route]; exact dir.symm.trans directory, assigned.symm.trans winner, pinned, checked, same, live,
    held, decoded, heldRoot.trans same, rows⟩

open PublicationEvidence Availability

/-- The receiver checked its own link immediately before acquiring shared
use under the registry lock. The source retirement finished before unlock. -/
public def RootedRelease (receiver : Registry) (held : Retained) (root : Artifact)
    (authority : ReleaseAuthority) (source : Handle) (s t : World) : Prop :=
  let key := held.handle.key
  ∃ lock u v w x, requireKey key s = .ok () u ∧
    IO.FS.Handle.mk (receiver.directory / (key ++ ".use")) .append u = .ok lock v ∧
    GuardedBy receiver key held (fun z a =>
      (∃ y, ManagedPublication.RootReport receiver key root.path y z) ∧ lock.tryLock false z = .ok true a) v w ∧
    RecordedRelease authority source w x ∧ lock.unlock x = .ok () t

/-- A successful journal handoff needs a second root check under the
receiver lock even if a previous read verified an identical closure. -/
public theorem releaseSource_rooted {pin : ReleasePin} {receiver : Registry} {authority : ReleaseAuthority}
    (ok : j.releaseSource scope pin receiver authority s = .ok () t) :
    ∃ held : Retained, ∃ tag c b,
      held.handle.reference = pin.reference.toUTF8 ∧ held.observation.roots = #[scope.artifact] ∧
      held.observation.scope = ⟨receiver.destination, tag, receiver.storeDir⟩ ∧
      held.observation.selector = receiver.client.store ∧ VerifiedRead receiver tag held c ∧
      RootedRelease receiver held scope.artifact authority pin.source b t := by
  obtain ⟨_, _, claim, result, _, _, _, _, _, _, _, _, _, _, _, rechecked, ref, roots, _, read, use⟩ :=
    releaseSource_checked ok
  obtain ⟨_, _, ⟨_, _, _, _, seen⟩, _⟩ := NamedReceipt.Handoff.recheck_recovery_iff result rechecked
  obtain ⟨_, _, _, capture⟩ := NamedReceipt.Handoff.active_capture seen
  obtain ⟨route, selector, _⟩ := PublicationEvidence.capture_result capture
  rw [← result.key] at use
  obtain ⟨lock, u, v, w, x, validKey, file, guard, action, unlock⟩ := use
  obtain ⟨dir, start, i, k, l, m, n, z, a, binding, valid, opened, entered, found, bound, active,
    matched, table, registered, taken, left⟩ := guard
  refine ⟨result.retained, _, _, _, ref, roots, route, selector, read, lock, u, v, w, x, validKey, file,
    ⟨dir, start, i, k, l, m, n, z, a, binding, valid, opened, entered, found, bound, active, matched, table,
      registered, ⟨⟨n, ?_⟩, taken⟩, left⟩, action, unlock⟩
  rw [roots] at matched; rw [← bound]; exact ManagedPublication.report (ManagedPublication.single matched registered)

local notation "View" => JobPublication.DestinationObservation Artifact String

/-- Interpret cuts from shared acquisition through source retirement.
The deployment identifies the reported registration at the first cut,
ties exclusive probes to actual changes and enforces OS lock exclusion.
Even an interrupted root removal needs its exclusive probe. -/
public theorem RootedRelease.interval {receiver : Registry} {authority : ReleaseAuthority}
    {held : Retained} {root : Artifact} {source : Handle} {tag : String} {c : World}
    (guard : RootedRelease receiver held root authority source s t) (one : held.observation.roots = #[root])
    (read : VerifiedRead receiver tag held c) (views : String → Nat → View) (last : Nat)
    (registered : Nat → System.FilePath → Option Artifact) (exclusive : Nat → System.FilePath → Prop)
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
          (atCut (i+1)).resolve a.path = some a ∧ (atCut i).references a = (atCut (i+1)).references a) :
    let atCut := views held.observation.scope.destination
    (∀ i ≤ last, registered i (receiver.directory / (held.handle.key ++ ".root-0")) = some root ∧ Present held.observation (atCut i)) ∧
    ((promise held.observation last).kept (fun dest i => (views dest i).resolved) ↔
      ∀ i < last, ∀ a ∈ required held.observation, a ∈ (atCut i).accepted → a ∈ (atCut (i+1)).accepted) := by
  intro atCut
  obtain ⟨lock, u, v, w, x, _, opened, guarded, action, unlocked⟩ := guard
  obtain ⟨initial, locks⟩ := physical lock u v w x opened guarded action unlocked
  have intact : ∀ i ≤ last, registered i (receiver.directory / (held.handle.key ++ ".root-0")) = some root := by
    intro i hi; induction i with
    | zero => exact initial
    | succ i ih => by_contra lost; exact locks i hi (loss i hi (ih (Nat.le_of_succ_le hi)) lost)
  have step : ∀ i < last, Protected {a | a ∈ held.observation.roots} {root} (atCut i) (atCut (i+1)) := by
    intro i hi; constructor
    · intro a ha; rw [one, Set.mem_ofPred_eq, Array.mem_singleton] at ha
      exact (mem_referenceClosure ..).mpr ⟨root, rfl, ha ▸ .refl⟩
    · intro a ha; obtain ⟨pin, rfl, path⟩ := (mem_referenceClosure ..).mp ha
      exact collector i hi _ _ (intact i (Nat.le_of_lt hi)) a path
  obtain ⟨all, trust⟩ := kept_iff (receipt := held.observation) views last (fun _ => {root}) (read.coherent meaning) step
  exact ⟨fun i hi => ⟨intact i hi, all i hi⟩, trust⟩

end Hydra.Controller.NamedDelivery.Postgres.Journal
