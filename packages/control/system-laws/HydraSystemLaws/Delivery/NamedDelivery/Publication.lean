module

public import HydraDelivery.NamedDelivery.Publication
public import HydraDeliveryFiles.NamedDelivery.Acknowledgement
public import HydraDeliveryFiles.NamedDelivery.Files
import all HydraDeliveryFiles.NamedDelivery.Acknowledgement
import all HydraSystemLaws.Store.NamedReceipt.Guard
public import HydraSystemLaws.Delivery.NamedReceipt.Receiver
public import HydraDeliveryLaws.NamedDelivery.Confirmation
public import HydraDeliveryLaws.Protocol.NamedDelivery
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
public import HydraDeliverySession.Protocol.NamedDelivery
import all HydraDelivery.NamedDelivery.Publication
import all HydraDelivery.NamedDelivery
public import HydraFoundationProof.WP

namespace Hydra.Controller.NamedDelivery.Publication
open Lean Store Protocol.NamedDelivery
open Hydra.WP Std.WP

variable {q : Query} {e : Entry} {order : Order} {reference : String}

/-- Identify the exact occurrence and dispatch checks, including both JSON comparisons. -/
public theorem bindEntry_iff :
    bindEntry q e = some (order, reference) ↔
      q.attempt = 0 ∧ q.selection = e.issued.request.selection ∧
      q.receiver = e.issued.request.receiver ∧
      q.citation.history = e.issued.request.history ∧ q.citation.scope = e.issued.request.scope ∧
      q.winner = handle e.winner ∧ q.workerPath.all (· == e.winner.path) = true ∧
      (e.issued.citation == q.citation) = true ∧ (e.issued.evidence == q.evidence) = true ∧
      (e.registration? == q.registration) = true ∧
      Issue.assemble q.selection.job q.selection.output q.citation e.winner
        ⟨q.receiver, e.issued.request.directory⟩ e.issued.request.source e.issued.order.receipt =
        .ok order ∧ (order == e.issued.order) = true ∧
      order.checkReport e.first = .ok reference := by
  have option {α : Type} (x : Except String α) (a : α) :
      x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]
  simp [bindEntry, guard, Option.bind_eq_some_iff, and_assoc, option]

variable {s t : World} {call : Call} {root : PublicationEvidence.Artifact}
  {lookup : Query → IO (Option Entry)}

private theorem reader_apply :
    reader lookup call q s = match read lookup call q s with
      | .ok answer u => ⟨answer, u⟩
      | .error _ u => ⟨.unavailable, u⟩ := by
  cases h : read lookup call q s <;> (
    apply Triple.BaseIO_of
    unfold reader
    set_option experimental.vcgen true in vcgen <;> simp_all [Except.toOption])

/-- Failure to read the protected event is inconclusive. -/
public theorem lookup_error {err : IO.Error} (failed : lookup q s = .error err t) :
    reader lookup call q s = ⟨.unavailable, t⟩ := by
  rw [reader_apply, read, EIO.bind_of_error _ failed]

/-- An absent association returns immediately without a receiver request. -/
public theorem missing (absent : lookup q s = .ok none t) :
    reader lookup call q s = ⟨.missing, t⟩ := by
  rw [reader_apply, read, EIO.bind_of_ok _ absent]
  simp only [EIO.pure_eq]

/-- A mismatched association cannot start a receiver request. -/
public theorem conflict (found : lookup q s = .ok (some e) t) (invalid : bindEntry q e = none) :
    reader lookup call q s = ⟨.conflict, t⟩ := by
  rw [reader_apply, read, EIO.bind_of_ok _ found]
  simp only [invalid, EIO.pure_eq]

private theorem observation {u : World}
    (found : lookup q s = .ok (some e) u)
    (bound : bindEntry q e = some (order, reference)) :
    read lookup call q s = observe order reference call u := by
  unfold read
  simp only [EIO.bind_of_ok _ found, bound]

/-- Every reported artifact comes from a bound entry and a successful observation. -/
public theorem observed_iff :
    reader lookup call q s = ⟨.observed root, t⟩ ↔
      ∃ e u order reference, lookup q s = .ok (some e) u ∧
        bindEntry q e = some (order, reference) ∧
        observe order reference call u = .ok (.observed root) t := by
  rw [reader_apply]
  constructor
  · intro h
    cases ok : read lookup call q s <;> rw [ok] at h <;> cases h
    apply Triple.of_ok ok
    unfold read
    set_option experimental.vcgen true in vcgen
    all_goals grind
  · rintro ⟨e, u, order, reference, found, bound, done⟩
    rw [observation found bound, done]

/-- An inconclusive receiving call cannot authorize publication. -/
public theorem unavailable {u : World} {err : IO.Error}
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (failed : observe order reference call u = .error err t) :
    reader lookup call q s = ⟨.unavailable, t⟩ := by
  rw [reader_apply, observation found bound, failed]

/-- Preserve an explicit refusal from the receiving call. -/
public theorem refused {u : World}
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (denied : observe order reference call u = .ok .refused t) :
    reader lookup call q s = ⟨.refused, t⟩ := by
  rw [reader_apply, observation found bound, denied]

open NamedReceipt hiding observe

private theorem active {registry : Retention.Registry} {transfer : Transfer} {a b : World}
    (opened : Receiver.openCallWith order registry transfer a = .ok call b)
    (run : observe order reference call s = .ok (.observed root) t) :
    ∃ claim, order.check = .ok claim ∧ root = claim.root ∧
      registry.destination = claim.destination ∧ registry.directory.toString = order.directory ∧
      ∃ u v result, NamedReceipt.observe claim registry reference u = .ok result v ∧
        ∃ y, PublicationRefinement.Joint.VerifiedRead registry (Handoff.answer result).tag result.retained y := by
  apply Triple.of_ok run
  unfold observe
  set_option experimental.vcgen true in vcgen
  · rename_i eq _; cases eq
  · rename_i sent ack hresp eq _
    cases eq
    cases hresp
    have prep : prepare order (some reference) = .ok session := by assumption
    obtain ⟨same, expected, checked, _⟩ := confirmed prep ack
    obtain ⟨action, nonce, ⟨echo, outcome⟩, _, routed, request, reply, _⟩ :=
      send_origin (session := session) (call := call) (p := .observe) (exchange_iff.mpr sent)
    rw [expected] at routed
    change action = .observe reference at routed
    change outcome = .confirmed ack.json at reply
    subst action outcome
    rw [same] at request
    obtain ⟨_, _, _, claim, ok, dest, dir, u, v, result, held, _,
      _, _, tag, _, _, _, tagEq, _, y, captured⟩ :=
      Receiver.openCallWith_observe opened rfl (exchange_iff.mp request)
    rw [checked] at ok
    cases ok
    exact ⟨_, checked, rfl, dest, dir, u, v, result, held, y,
      by rw [tagEq]; exact PublicationRefinement.Joint.retained_read captured⟩

/-- Under the protected issue event and the actual receiver callback, a
positive answer identifies the winning artifact, its exact held metadata,
and the receiving observation at the original reference. The two reads
need not be simultaneous. Physical identity, trust and later retention
remain deployment assumptions. -/
public theorem observed_read {registry : Retention.Registry} {transfer : Transfer}
    {a b u : World}
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (opened : Receiver.openCallWith order registry transfer a = .ok call b)
    (ok : reader lookup call q s = ⟨.observed root, t⟩) :
    q.winner = handle e.winner ∧ order.checkReport e.first = .ok reference ∧
    root.path = e.winner.path ∧ (q.citation.path = none ∨ q.citation.path = some root.path) ∧
    ∃ held claim, decode e.winner.retained e.issued.request.source = .ok held ∧
      order.check = .ok claim ∧ held.root = root ∧ claim.root = root ∧
      registry.destination = claim.destination ∧ registry.directory.toString = order.directory ∧
      ∃ x y result, NamedReceipt.observe claim registry reference x = .ok result y ∧
        result.retained.observation.roots = #[root] ∧
        (∀ p : String, held.table[p]? = result.retained.observation.table[p]?) ∧
        ∃ z, PublicationRefinement.Joint.VerifiedRead registry (Handoff.answer result).tag result.retained z := by
  obtain ⟨_, _, _, _, _, winner, _, _, _, _, issued, _, pin⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, original, held, _, _, _, _, _, _, cited, checked,
    decoded, _, _, path, rootEq, rows⟩ := Issue.attributed issued
  rw [reader_apply, observation found bound] at ok
  cases h : observe order reference call u <;> rw [h] at ok <;> cases ok
  obtain ⟨claim, valid, rfl, dest, dir, x, y, result, read, verified⟩ := active opened h
  rw [checked] at valid
  cases valid
  exact ⟨winner, pin, path, by rwa [path], held, original, decoded, checked, rootEq, rfl,
    dest, dir, x, y, result, read, result.roots,
    fun p => (rows p).symm.trans (result.metadata_eq p), verified⟩

/-- A different receiving handle cannot substitute for the original pin.
This requires the actual provisioned callback and excludes every successful
local read of that pin, even when the same bytes are available elsewhere. -/
public theorem no_observation {registry : Retention.Registry} {transfer : Transfer}
    {a b u : World} {claim : NamedReceipt.Claim}
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (opened : Receiver.openCallWith order registry transfer a = .ok call b)
    (checked : order.check = .ok claim)
    (absent : ∀ x y result, NamedReceipt.observe claim registry reference x ≠ .ok result y) :
    reader lookup call q s ≠ ⟨.observed root, t⟩ := by
  intro ok
  obtain ⟨_, _, _, _, _, _, _, valid, _, _, _, _, x, y, result, held, _⟩ :=
    observed_read found bound opened ok
  rw [checked] at valid
  cases valid
  exact absent x y result held

/-- The caller read both protected documents under one shared ACK lock.
The saved worker and registration came from the event. The checked report
came from the ACK. This records calls, without assuming filesystem durability. -/
public def ReadAck (path : System.FilePath) (entry : Entry) (s t : World) : Prop :=
  ∃ h a b c d f g i j event ack reference,
    Command.checkPath path.toString s = .ok () a ∧
    Command.regular (path.toString ++ ".lock") a = .ok true b ∧
    IO.FS.Handle.mk (path.toString ++ ".lock") .read b = .ok h c ∧
    h.tryLock false c = .ok true d ∧
    Command.regular (path.toString ++ ".publication") d = .ok true f ∧
    Command.regular path f = .ok true g ∧
    Command.readExact (α := Issuance.Stored) (path.toString ++ ".publication") g = .ok event i ∧
    Command.readExact (α := Command.Record) path i = .ok ack j ∧
    event.toRecord = entry.issued ∧ event.winner? = some entry.winner ∧
    event.registration? = entry.registration? ∧ entry.registration?.isSome ∧
    (event.order == ack.order) = true ∧ ack.report = some entry.first ∧
    event.order.checkReport entry.first = .ok reference ∧ h.unlock j = .ok () t

/-- A successful load joins the original occurrence and first report on
their checked order. Protection against replacement remains external. -/
public theorem loadAck_read {path : System.FilePath}
    (ok : loadAck path s = .ok (some e) t) : ReadAck path e s t := by
  apply Triple.of_ok ok
  unfold loadAck readPair Command.validateEvent
  set_option experimental.vcgen true in vcgen
  all_goals try contradiction
  simp_all [Bool.and_eq_true]
  subst e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?p1, ?p2, ?p3, ?p4, ?p5, ?p6, ?p7, ?p8, ?p9, ?p10, ?p11, ?p12, ?p13, ?p14, ?p15, ?p16⟩
  (case p1 => assumption); (case p2 => assumption); (case p3 => assumption); (case p4 => assumption)
  (case p5 => assumption); (case p6 => assumption); (case p7 => assumption); (case p8 => assumption)
  (case p15 => assumption)
  all_goals first | rfl | assumption | grind

end Hydra.Controller.NamedDelivery.Publication
