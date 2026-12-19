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
import HydraFoundationProof.WP
import all Init.System.IO

namespace Hydra.Controller.NamedDelivery.Publication
open Lean Store Protocol.NamedDelivery
open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : World}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_pure_eq {ε α : Type} (a : α) (s : World) :
    (pure a : EIO ε α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : World}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {b : α} {s t : World}
    (h : IO.ofExcept x s = .ok b t) : x = .ok b ∧ s = t := by
  cases x with
  | error e =>
    exfalso
    apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen
    contradiction
  | ok a =>
    have ⟨h1, h2⟩ : a = b ∧ s = t := by
      apply Triple.of_ok h
      set_option experimental.vcgen true in vcgen
      · rename_i _ heq _ _; cases heq; assumption
      · assumption
    exact ⟨congrArg Except.ok h1, h2⟩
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
  cases h : read lookup call q s with
  | ok answer u =>
    apply Triple.BaseIO_of
    unfold reader
    set_option experimental.vcgen true in vcgen <;> simp_all [Except.toOption]
  | error e u =>
    apply Triple.BaseIO_of
    unfold reader
    set_option experimental.vcgen true in vcgen <;> simp_all [Except.toOption]

private theorem step {α β : Type} {x : IO α} {a : α} (ok : x s = .ok a t) (f : α → IO β) :
    (x >>= f) s = f a t := EIO.bind_of_ok f ok

/-- Failure to read the protected event is inconclusive. -/
public theorem lookup_error {err : IO.Error} (failed : lookup q s = .error err t) :
    reader lookup call q s = ⟨.unavailable, t⟩ := by
  rw [reader_apply]
  unfold read
  have stop (f : Option Entry → IO Answer) : (lookup q >>= f) s = .error err t :=
    EIO.bind_of_error f failed
  rw [stop]

/-- An absent association returns immediately without a receiver request. -/
public theorem missing (absent : lookup q s = .ok none t) :
    reader lookup call q s = ⟨.missing, t⟩ := by
  rw [reader_apply]
  unfold read
  rw [step absent]
  dsimp only
  rw [eio_pure_eq]

/-- A mismatched association cannot start a receiver request. -/
public theorem conflict (found : lookup q s = .ok (some e) t) (invalid : bindEntry q e = none) :
    reader lookup call q s = ⟨.conflict, t⟩ := by
  rw [reader_apply]
  unfold read
  rw [step found]
  simp only [invalid]
  rw [eio_pure_eq]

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
    obtain ⟨_ | e, u, found, rest⟩ := eio_bind_ok ok
    · cases (eio_pure_ok rest).1
    dsimp only at rest
    cases foundPin : bindEntry q e with
    | none => rw [foundPin] at rest; cases (eio_pure_ok rest).1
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
  obtain ⟨session, _, init, rest⟩ := eio_bind_ok run
  have prep : prepare order (some reference) = .ok session := by
    obtain ⟨hInit, rfl⟩ := io_ofExcept_ok init
    cases h : prepare order (some reference) <;> rw [h] at hInit <;> cases hInit
    rfl
  obtain ⟨response, _, sent, ret⟩ := eio_bind_ok rest
  cases response with
  | refused => cases (eio_pure_ok ret).1
  | confirmed ack =>
    obtain ⟨heq, rfl⟩ := eio_pure_ok ret
    cases heq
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

private theorem sameToken {α : Type} {x : Except String α} {v : α}
    (ok : IO.ofExcept x s = .ok v t) : s = t :=
  (io_ofExcept_ok ok).2

/-- A successful load joins the original occurrence and first report on
their checked order. Protection against replacement remains external. -/
public theorem loadAck_read {path : System.FilePath}
    (ok : loadAck path s = .ok (some e) t) : ReadAck path e s t := by
  unfold loadAck at ok
  obtain ⟨_, _, pathOk, ok⟩ := eio_bind_ok ok
  obtain ⟨existsLock, _, lockOk, ok⟩ := eio_bind_ok ok
  cases existsLock
  · cases (eio_pure_ok ok).1
  unfold IO.FS.withFile at ok
  obtain ⟨lock, _, opened, ok⟩ := eio_bind_ok ok
  obtain ⟨acquired, _, enter, ok⟩ := eio_bind_ok ok
  dsimp +zetaHave only at ok
  cases acquired
  · obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok; exact (eio_throw_ok bad).elim
  simp only [↓reduceIte] at ok
  obtain ⟨_, ok, leave⟩ := Retention.finally_ok ok
  unfold readPair at ok
  obtain ⟨present, _, hasEvent, ok⟩ := eio_bind_ok ok
  cases present
  · cases (eio_pure_ok ok).1
  obtain ⟨present, _, hasAck, ok⟩ := eio_bind_ok ok
  cases present
  · cases (eio_pure_ok ok).1
  obtain ⟨event, _, eventRead, ok⟩ := eio_bind_ok ok
  obtain ⟨ack, _, ackRead, ok⟩ := eio_bind_ok ok
  obtain ⟨winner, _, valid, ok⟩ := eio_bind_ok ok
  cases report : ack.report with
  | none => rw [report] at ok; dsimp only at ok; cases (eio_pure_ok ok).1
  | some first =>
    rw [report] at ok
    obtain ⟨ref, _, pin, ok⟩ := eio_bind_ok ok
    obtain ⟨heq, rfl⟩ := eio_pure_ok ok
    cases heq
    obtain ⟨hPin, rfl⟩ := io_ofExcept_ok pin
    cases checked : event.order.checkReport first <;> rw [checked] at hPin <;> cases hPin
    unfold Command.validateEvent at valid
    dsimp +zetaHave only at valid
    split at valid
    case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok valid; exact (eio_throw_ok bad).elim
    rename_i registered
    cases won : event.winner? with
    | none => rw [won] at valid; exact (eio_throw_ok valid).elim
    | some w =>
      rw [won] at valid
      simp only at valid
      split at valid
      case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok valid; exact (eio_throw_ok bad).elim
      rename_i same
      obtain ⟨_, _, assembled, valid⟩ := eio_bind_ok valid
      cases sameToken assembled
      split at valid
      · obtain ⟨rfl, rfl⟩ := eio_pure_ok valid
        simp only [Bool.and_eq_true] at same
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, pathOk, lockOk, opened,
          enter, hasEvent, hasAck, eventRead, ackRead, rfl, won, rfl, registered,
          same.1.1, report, checked, leave⟩
      · obtain ⟨_, _, bad, _⟩ := eio_bind_ok valid
        exact (eio_throw_ok bad).elim

end Hydra.Controller.NamedDelivery.Publication
