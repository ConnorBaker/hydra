module

public import HydraDelivery.NamedDelivery.Publication
public import HydraDeliveryLaws.NamedReceipt.Receiver
public import HydraDeliveryLaws.NamedDelivery.Confirmation
public import HydraStoreLaws.PublicationRefinement.Joint.Retention
public import HydraDeliveryLaws.Protocol.NamedDelivery
import all HydraDelivery.NamedDelivery.Publication
import all HydraDelivery.NamedDelivery
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST

namespace Hydra.Controller.NamedDelivery.Publication
open Lean Store Protocol.NamedDelivery

local notation "World" => ST.Internal.Void IO.RealWorld
variable {q : Query} {e : Entry} {order : Order} {reference : String}

/-- Identify the exact occurrence and dispatch checks, including both JSON comparisons. -/
public theorem bindEntry_iff :
    bindEntry q e = some (order, reference) ↔
      q.attempt = 0 ∧ q.selection = e.issued.request.selection ∧
      q.receiver = e.issued.request.receiver ∧
      q.citation.history = e.issued.request.history ∧ q.citation.scope = e.issued.request.scope ∧
      q.winner = handle e.winner ∧ q.workerPath.all (· == e.winner.path) = true ∧
      (e.issued.citation == q.citation) = true ∧ (e.issued.evidence == q.evidence) = true ∧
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
  change ST.Out.mk (σ := IO.RealWorld)
    (((read lookup call q).toBaseIO s).val.toOption.getD .unavailable)
    ((read lookup call q).toBaseIO s).state = _
  unfold EIO.toBaseIO
  cases read lookup call q s <;> rfl

private theorem step {α β : Type} {x : IO α} {a : α} (ok : x s = .ok a t) (f : α → IO β) :
    (x >>= f) s = f a t := EST.bind_of_ok f ok

/-- Failure to read the protected event is inconclusive. -/
public theorem lookup_error {err : IO.Error} (failed : lookup q s = .error err t) :
    reader lookup call q s = ⟨.unavailable, t⟩ := by
  rw [reader_apply]
  unfold read
  have stop (f : Option Entry → IO Answer) : (lookup q >>= f) s = .error err t :=
    EST.bind_error.mpr (.inl failed)
  rw [stop]

/-- An absent association returns immediately without a receiver request. -/
public theorem missing (absent : lookup q s = .ok none t) :
    reader lookup call q s = ⟨.missing, t⟩ := by
  rw [reader_apply]
  unfold read
  rw [step absent]
  rfl

/-- A mismatched association cannot start a receiver request. -/
public theorem conflict (found : lookup q s = .ok (some e) t) (invalid : bindEntry q e = none) :
    reader lookup call q s = ⟨.conflict, t⟩ := by
  rw [reader_apply]
  unfold read
  rw [step found]
  simp only [invalid]
  rfl

private theorem observation {u : World}
    (found : lookup q s = .ok (some e) u)
    (bound : bindEntry q e = some (order, reference)) :
    read lookup call q s = observe order reference call u := by
  unfold read
  rw [step found]
  simp only [bound]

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
    unfold read at ok
    obtain ⟨_ | e, u, found, rest⟩ := EST.bind_ok.mp ok
    · cases rest
    dsimp only at rest
    cases foundPin : bindEntry q e with
    | none => rw [foundPin] at rest; cases rest
    | some pair =>
      obtain ⟨order, reference⟩ := pair
      rw [foundPin] at rest
      exact ⟨_, _, _, _, found, foundPin, rest⟩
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
  unfold observe at run
  obtain ⟨session, _, init, rest⟩ := EST.bind_ok.mp run
  have prep : prepare order (some reference) = .ok session := by
    cases h : prepare order (some reference) <;> rw [h] at init <;> cases init
    rfl
  obtain ⟨response, _, sent, ret⟩ := EST.bind_ok.mp rest
  cases response with
  | refused => cases ret
  | confirmed ack =>
    cases ret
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
  obtain ⟨_, _, _, _, _, winner, _, _, _, issued, _, pin⟩ := bindEntry_iff.mp bound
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

end Hydra.Controller.NamedDelivery.Publication
