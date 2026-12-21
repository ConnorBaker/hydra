module

public import Cslib.Foundations.Control.Monad.IsMonadHom
public import HydraDelivery.NamedDelivery
public import HydraDeliverySession.Protocol.NamedDelivery
public import HydraSessions.ReceiptHandoff.Retention
public import HydraFoundationProof.WP
import all HydraDeliveryApi.NamedDelivery.Core
import all HydraDelivery.NamedDelivery
import all HydraSessions.ReceiptHandoff
import all HydraStoreApi.NamedReceipt.Report

namespace Hydra.Controller.NamedDelivery

open Store.NamedReceipt

/-- A typed answer is bound to the caller's original order, including the
whole selected worker table, and to any prior receiving reference.
This checks the reply itself, without asserting a live store observation. -/
public theorem confirmed {order : Order} {expected : Option String} {s : Session}
    (h : prepare order expected = .ok s) (a : Ack s) :
    s.order = order ∧ s.expected = expected ∧ order.check = .ok s.claim ∧
    (∀ r, expected = some r → r = a.reference) ∧
    ∃ b : Handoff.Bound s.claim order.directory s.claim.destination a.json,
      b.reference = a.reference := by
  have binding : s.order = order ∧ s.expected = expected := by
    unfold prepare at h
    split at h
    · contradiction
    · split at h
      · simp only [bind, Except.bind] at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
      · cases h; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := binding
  refine ⟨rfl, rfl, s.checked, fun r e => by simpa [e] using a.pinned, ?_⟩
  have valid := a.valid
  unfold Receiver.checkReport at valid
  cases b : Handoff.checkBound s.claim s.order.directory s.claim.destination a.json with
  | error => simp [b] at valid
  | ok bound => exact ⟨bound, by simpa [b] using valid⟩

end Hydra.Controller.NamedDelivery

/-! One delivery attempt under a fixed order. The sender calls two
independent roles. We expose their successful returns in program order,
including refusals, without attributing any private transport events to
the caller. Each callback must still implement its own contract. -/

namespace Hydra.Protocol.NamedDelivery

open Hydra.Controller.NamedDelivery
open Hydra.WP Std.WP

variable {A Q : Type}

/-- A completed projected exchange of the sender with one service.
The answer relation records the return of this callback at this cut.
The initial contents of the remote process cell are irrelevant. -/
@[expose] public def Exchange (q : Q) (action : IO A) (answer : A) (s t : World) : Prop :=
  ∀ old : AuthorityCall.Value Q A, ∃ final,
    (AuthorityCall.serviceLts (Request := Q) (Reply := A)).MTr
      (AuthorityCall.initial (fun request reply => request = q ∧ action s = .ok reply t) q old)
      [.com .client .service (.request q : AuthorityCall.Value Q A),
       .com .service .client (.response q answer : AuthorityCall.Value Q A)] final ∧
    (∀ role, final.net role = .nil) ∧ final.store .client () = .response q answer

/-- The projected pair can finish on exactly the observed callback results. -/
public theorem exchange_iff {q : Q} {action : IO A} {answer : A} {s t : World} :
    Exchange q action answer s t ↔ action s = .ok answer t := by
  constructor
  · intro h
    obtain ⟨_, run, done, got⟩ := h (.request q)
    obtain ⟨_, _, heard, _, _, success⟩ := AuthorityCall.service_completed_trace run done
    exact (AuthorityCall.Value.response.inj (heard.symm.trans got)).2 ▸ success
  · intro h old
    obtain ⟨final, trace, got, done⟩ := AuthorityCall.service_trace
      (answers := fun request reply => request = q ∧ action s = .ok reply t)
      (request := q) (reply := answer) ⟨rfl, h⟩ old
    exact ⟨final, trace, done, got⟩

/-- The receiver may reject the call even if publication succeeded. -/
@[expose] public def terminal (p : Phase) : Option A → Response A p
  | none => .refused
  | some a => .confirmed a

variable (send : (p : Phase) → IO (Response A p)) (publish : IO Unit)

/-- With a known reference, observe only. Otherwise finish at the probe,
or obtain explicit permission, publish, then ask for installation.
Only calls made directly by the controller are visible here. -/
@[expose] public def Conversation (only : Bool) (answer : Option A) (s t : World) : Prop :=
  if only then Exchange Phase.observe (send .observe) (terminal .observe answer) s t
  else Exchange Phase.probe (send .probe) (terminal .probe answer) s t ∨
    ∃ u v, Exchange Phase.probe (send .probe) .need s u ∧
      Exchange () publish () u v ∧ Exchange Phase.install (send .install) (terminal .install answer) v t

variable {s t : World} {answer : Option A}

/-- Exact correspondence at the effect boundary, in both directions. -/
public theorem perform_iff (only : Bool) :
    perform send publish only s = .ok answer t ↔ Conversation send publish only answer s t := by
  cases only <;> cases answer <;>
    simp only [Conversation, exchange_iff, terminal, perform, Bool.false_eq_true, ↓reduceIte,
      EIO.bind_ok_iff]
  case true.none | true.some =>
    constructor
    · rintro ⟨r, u, hr, h⟩; cases r <;> simp_all [EIO.pure_ok_iff]
    · intro h; exact ⟨_, _, h, EIO.pure_ok_iff.mpr ⟨rfl, rfl⟩⟩
  all_goals
    constructor
    · rintro ⟨r, u, hr, h⟩
      cases r <;> simp_all [EIO.pure_ok_iff, EIO.bind_ok_iff]
      obtain ⟨⟨⟩, v, pushed, a, w, got, last⟩ := h
      cases a <;> simp [EIO.pure_ok_iff] at last; grind
    · rintro (direct | ⟨u, v, need, push, received⟩)
      · exact ⟨_, _, direct, EIO.pure_ok_iff.mpr ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, need, EIO.bind_ok_iff.mpr ⟨(), v, push,
          EIO.bind_ok_iff.mpr ⟨_, _, received, EIO.pure_ok_iff.mpr ⟨rfl, rfl⟩⟩⟩⟩

variable {session : Session} {call : Call} {p : Phase} {result : Response (Ack session) p}

/-- Outcome visible before the checked response acquires its evidence. -/
@[expose] public def raw : {p : Phase} → Response (Ack session) p → Outcome
  | _, .confirmed a => .confirmed a.json
  | _, .refused => .refused
  | _, .need => .need

private theorem decode_origin {a : Action} {nonce : String} {reply : Reply}
    (routed : session.action p = .ok a)
    (ok : session.decodeReply p nonce reply = .ok result) :
    reply.outcome = raw result ∧ (reply.request == Request.mk session.order nonce a) = true := by
  unfold Session.decodeReply at ok
  rw [routed] at ok
  simp only [bind, Except.bind] at ok
  split at ok
  case isFalse => cases ok
  rename_i valid
  refine ⟨?_, ((Bool.and_eq_true _ _).mp valid).2⟩
  cases h : reply.outcome with
  | refused => rw [h] at ok; cases ok; rfl
  | need => simp only [h] at ok; split at ok <;> [subst p; skip] <;> cases ok; rfl
  | confirmed json =>
    simp only [h] at ok
    cases chosen : session.confirm json <;> rw [chosen] at ok
    · cases ok
    cases ok
    unfold Session.confirm at chosen
    split at chosen <;> [cases chosen; (split at chosen <;> cases chosen; rfl)]

/-- A phase response came from a call on the fixed order, including
the indicated action and the exact challenge checked by the sender. -/
public theorem send_origin
    (h : Exchange p (session.send call p) result s t) :
    ∃ action nonce reply u,
      Routed session.expected p action ∧
      Exchange (Request.mk session.order nonce action)
        (call ⟨session.order, nonce, action⟩) reply u t ∧
      reply.outcome = raw result ∧
      (reply.request == Request.mk session.order nonce action) = true := by
  rw [exchange_iff] at h
  unfold Session.send at h
  simp only [EIO.bind_ok_iff, IO.ofExcept_ok_iff] at h
  obtain ⟨a, _, ⟨ha, rfl⟩, bytes, u, _, h⟩ := h
  split at h
  · simp only [EIO.bind_ok_iff, IO.ofExcept_ok_iff] at h
    obtain ⟨reply, _, callOk, decoded, rfl⟩ := h
    refine ⟨a, _, reply, u, ?_, exchange_iff.mpr callOk, decode_origin ha decoded⟩
    unfold Session.action at ha; split at ha <;> cases ha <;> simp_all [Routed]
  · exact (EIO.throw_bind_ok_absurd h).elim

variable {order : Order} {expected : Option String} {publisher : Publish} {json : Lean.Json}

/-- Every returned report follows the checked controller session. -/
public theorem delivered
    (h : deliver order expected call publisher s = .ok json t) :
    ∃ (c : Session) (a : Ack c), prepare order expected = .ok c ∧ a.json = json ∧
      c.order = order ∧ c.expected = expected ∧
      Conversation (c.send call) (publisher c.order) c.expected.isSome (some a) s t := by
  unfold deliver at h
  simp only [EIO.bind_ok_iff, IO.ofExcept_ok_iff] at h
  obtain ⟨c, _, ⟨prep, rfl⟩, a, _, run, h⟩ := h
  cases a with
  | none => exact (EIO.throw_ok_absurd h).elim
  | some a =>
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok_iff.mp h
    obtain ⟨ho, he, _⟩ := confirmed prep a
    exact ⟨c, a, prep, rfl, ho, he, (perform_iff ..).mp run⟩

end Hydra.Protocol.NamedDelivery
