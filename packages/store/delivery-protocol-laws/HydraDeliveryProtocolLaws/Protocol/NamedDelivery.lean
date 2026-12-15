module

public import Cslib.Foundations.Control.Monad.IsMonadHom
public import HydraDeliveryProtocolLaws.NamedDelivery.Confirmation
public import HydraSessions.ReceiptHandoff.Retention
import HydraFoundation.EST
import all HydraDelivery.NamedDelivery.Core
import all HydraDelivery.NamedDelivery
import all HydraSessions.ReceiptHandoff
import all Init.System.ST
import all Init.System.IO

/-! One delivery attempt under a fixed order. The sender calls two
independent roles. We expose their successful returns in program order,
including refusals, without attributing any private transport events to
the caller. Each callback must still implement its own contract. -/

namespace Hydra.Protocol.NamedDelivery

open Hydra.Controller.NamedDelivery

local notation "World" => ST.Internal.Void IO.RealWorld

variable {A Q : Type}

/-- A completed projected exchange of the sender with one service.
The answer relation records the return of this callback at this cut.
The initial contents of the remote process cell are irrelevant. -/
@[expose] public def Exchange (q : Q) (action : IO A) (answer : A) (s t : World) : Prop :=
  ∀ old : AuthorityCall.Value Q A, ∃ final,
    (AuthorityCall.serviceLts (fun request reply => request = q ∧ action s = .ok reply t)).MTr
      (AuthorityCall.initial q old)
      [.com .client .service (.request q), .com .service .client (.response q answer)] final ∧
    (∀ role, final.net role = .nil) ∧ final.store .client () = .response q answer

/-- The projected pair can finish on exactly the observed callback results. -/
public theorem exchange_iff {q : Q} {action : IO A} {answer : A} {s t : World} :
    Exchange q action answer s t ↔ action s = .ok answer t := by
  constructor
  · intro h
    obtain ⟨_, run, done, got⟩ := h (.request q)
    obtain ⟨reply, _, heard, _, _, success⟩ := AuthorityCall.service_completed_trace run done
    obtain rfl := (AuthorityCall.Value.response.inj (heard.symm.trans got)).2
    exact success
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

private theorem bind_ok {B : Type} {x : IO A} {f : A → IO B} {b : B} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t :=
  Hydra.EST.bind_ok

private theorem bind_error {B : Type} {x : IO A} {f : A → IO B} {e : IO.Error} :
    (x >>= f) s = .error e t ↔ x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t :=
  Hydra.EST.bind_error

private theorem pure_ok {a b : A} :
    (pure a : IO A) s = .ok b t ↔ a = b ∧ s = t := by
  exact EST.Out.ok.injEq .. |>.to_iff

/-- Exact correspondence at the effect boundary, in both directions. -/
public theorem perform_iff (only : Bool) :
    perform send publish only s = .ok answer t ↔ Conversation send publish only answer s t := by
  cases only <;> cases answer <;>
    simp only [Conversation, exchange_iff, terminal, perform, Bool.false_eq_true, ↓reduceIte]
  case true.none | true.some =>
    rw [bind_ok]
    constructor
    · rintro ⟨r, u, hr, h⟩
      cases r <;> simp_all [pure_ok]
    · intro h
      exact ⟨_, _, h, rfl⟩
  all_goals
    simp only [bind_ok]
    constructor
    · rintro ⟨r, u, hr, h⟩
      cases r <;> simp_all [pure_ok, bind_ok]
      obtain ⟨⟨⟩, v, pushed, a, w, got, last⟩ := h
      cases a <;> simp [pure_ok] at last
      grind
    · intro h
      rcases h with direct | ⟨u, v, need, push, received⟩
      · exact ⟨_, _, direct, rfl⟩
      · exact ⟨_, _, need, bind_ok.mpr ⟨(), v, push, bind_ok.mpr ⟨_, _, received, rfl⟩⟩⟩

/-- An exceptional attempt preserves the failing callback's error and
final state. A refusal is a completed conversation returning none.
Installation can fail after a successful publication. -/
public theorem perform_error_iff (only : Bool) {e : IO.Error} :
    perform send publish only s = .error e t ↔
      if only then send .observe s = .error e t
      else send .probe s = .error e t ∨
        ∃ u, send .probe s = .ok .need u ∧
          (publish u = .error e t ∨
            ∃ v, publish u = .ok () v ∧ send .install v = .error e t) := by
  cases only <;> simp only [perform, Bool.false_eq_true, ↓reduceIte] <;> rw [bind_error]
  · apply or_congr_right
    constructor
    · rintro ⟨r, u, probed, rest⟩
      cases r with
      | confirmed | refused => cases rest
      | need =>
        refine ⟨u, probed, ?_⟩
        rcases bind_error.mp rest with failed | ⟨_, v, pushed, installed⟩
        · exact .inl failed
        rcases bind_error.mp installed with failed | ⟨r, _, _, done⟩
        · exact .inr ⟨v, pushed, failed⟩
        cases r <;> cases done
    · rintro ⟨u, probed, failed | ⟨v, pushed, failed⟩⟩
      · exact ⟨_, u, probed, bind_error.mpr (.inl failed)⟩
      · exact ⟨_, u, probed, bind_error.mpr
          (.inr ⟨(), v, pushed, bind_error.mpr (.inl failed)⟩)⟩
  · apply or_iff_left_of_imp
    rintro ⟨r, _, _, done⟩
    cases r <;> cases done

/-- Translating a complete attempt agrees with translating its callbacks.
The same phase-indexed answers determine whether publication is needed. -/
public theorem map_perform {m n : Type → Type} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (send : (p : Phase) → m (Response A p)) (publish : m Unit) (only : Bool) :
    f (perform send publish only) =
      perform (fun p => f (send p)) (f publish) only := by
  cases only <;> simp only [perform, Bool.false_eq_true, ite_false, ite_true, h.map_bind]
  all_goals
    congr 1
    funext reply
    cases reply <;> simp only [h.map_pure, h.map_bind]
  congr 1
  funext _
  congr 1
  funext reply
  cases reply <;> exact h.map_pure _

/-- An interpreter preserving monadic operations exposes the same successful
conversation at the given IO worlds. The provider must still justify each
callback, including the binding of acknowledgements to the original order. -/
public theorem map_perform_iff {m : Type → Type} [Monad m]
    (f : ∀ {α}, m α → IO α) (h : Cslib.IsMonadHom m IO f)
    (send : (p : Phase) → m (Response A p)) (publish : m Unit) (only : Bool) :
    f (perform send publish only) s = .ok answer t ↔
      Conversation (fun p => f (send p)) (f publish) only answer s t := by
  rw [map_perform f h, perform_iff]

private theorem ofExcept_ok {x : Except String A} {a : A} :
    (IO.ofExcept x) s = .ok a t ↔ x = .ok a ∧ s = t := by
  cases x with
  | error => exact iff_of_false (by intro h; cases h) (by simp)
  | ok => simp [IO.ofExcept, pure_ok]

variable {session : Session} {call : Call} {p : Phase} {result : Response (Ack session) p}

/-- A call compatible with a previously confirmed reference can only observe. -/
@[expose] public def Routed (expected : Option String) (p : Phase) (a : Action) : Prop :=
  match p, expected with
  | .probe, none => a = .probe
  | .install, none => a = .install
  | .observe, some r => a = .observe r
  | _, _ => False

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
  simp [bind, Except.bind] at ok
  split at ok
  · rename_i valid
    refine ⟨?_, valid.2⟩
    cases h : reply.outcome with
    | refused => rw [h] at ok; cases ok; rfl
    | need =>
      simp only [h] at ok
      split at ok
      · subst p; cases ok; rfl
      · cases ok
    | confirmed json =>
      simp only [h] at ok
      cases chosen : session.confirm json with
      | error e => rw [chosen] at ok; cases ok
      | ok ack =>
        rw [chosen] at ok
        cases ok
        unfold Session.confirm at chosen
        split at chosen
        · cases chosen
        · split at chosen <;> cases chosen
          rfl
  · cases ok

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
  simp only [bind_ok, ofExcept_ok] at h
  obtain ⟨a, _, ⟨ha, rfl⟩, bytes, u, _, h⟩ := h
  split at h
  · simp only [bind_ok, ofExcept_ok] at h
    obtain ⟨reply, _, callOk, decoded, rfl⟩ := h
    refine ⟨a, _, reply, u, ?_, exchange_iff.mpr callOk, decode_origin ha decoded⟩
    unfold Session.action at ha
    split at ha <;> cases ha <;> simp_all [Routed]
  · simp only [bind_ok] at h
    obtain ⟨_, _, h, _⟩ := h
    cases h

variable {order : Order} {expected : Option String} {publisher : Publish} {json : Lean.Json}

/-- Every returned report follows the checked controller session. -/
public theorem delivered
    (h : deliver order expected call publisher s = .ok json t) :
    ∃ (c : Session) (a : Ack c), prepare order expected = .ok c ∧ a.json = json ∧
      c.order = order ∧ c.expected = expected ∧
      Conversation (c.send call) (publisher c.order) c.expected.isSome (some a) s t := by
  unfold deliver at h
  simp only [bind_ok, ofExcept_ok] at h
  obtain ⟨c, _, ⟨prep, rfl⟩, a, _, run, h⟩ := h
  cases a with
  | none => cases h
  | some a =>
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    obtain ⟨ho, he, _⟩ := confirmed prep a
    exact ⟨c, a, prep, rfl, ho, he, (perform_iff ..).mp run⟩

/-- Refusal rules out a successful conversation even if both remaining
callbacks could succeed in isolation. -/
public theorem refused_probe {a : A} {u v : World}
    (denied : send .probe s = .ok .refused u)
    (staged : publish u = .ok () v)
    (installed : send .install v = .ok (.confirmed a) t) :
    Exchange Phase.probe (send .probe) .refused s u ∧
    Exchange () publish () u v ∧
    Exchange Phase.install (send .install) (.confirmed a) v t ∧
    ¬ Conversation send publish false (some a) s t ∧
    perform send publish false s = .ok none u := by
  simp [perform_iff, Conversation, exchange_iff, terminal, denied, staged, installed]

/-- A cut during installation propagates even though publication returned.
A later confirmed probe on that same order needs no second publisher call.
A transport error alone cannot establish that installation committed. -/
public theorem retry_hit {a : Ack session} {e : IO.Error} {u v w : World}
    (new : session.expected = none)
    (need : session.send call .probe s = .ok .need u)
    (staged : publisher session.order u = .ok () v)
    (cut : session.send call .install v = .error e w)
    (hit : session.send call .probe w = .ok (.confirmed a) t) :
    session.run call publisher s = .error e w ∧
    ∀ other : Publish, session.run call other w = .ok (some a) t := by
  unfold Session.run
  rw [new]
  constructor
  · unfold perform
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    change EST.bind _ _ s = _
    unfold EST.bind
    rw [need]
    change EST.bind _ _ u = _
    unfold EST.bind
    rw [staged]
    change EST.bind _ _ v = _
    unfold EST.bind
    rw [cut]
  · intro other
    simp [perform_iff, Conversation, exchange_iff, terminal, hit]

section Receiving

open ReceiptHandoff.Retention (attempt)

/-- Interpret the order as the protected subject and the whole report
as evidence for a single check. An active probe looks up its reference
before observing. Only installation may supply an unpinned request. -/
@[expose] public def lookup (a : Ack session) (action : Action) :
    ReceiptHandoff.Request Order String :=
  ⟨session.order, match action with
    | .probe => some a.reference
    | .observe ref => some ref
    | .install => none⟩

/-- The caller's report is compatible with exactly these receiving
phases. The adapter must bind the order to the actual subject and
reference, establish the phase and supply a fresh store check. -/
public theorem receiving_iff {a : Ack session} {action : Action}
    (route : Routed session.expected p action) (before : ReceiptHandoff.Retention.Phase) :
    attempt session.order a.reference a.json before (lookup a action) =
      (some ⟨session.order, a.reference, a.json⟩, .active) ↔
      before = .active ∨ (p = .install ∧ before ≠ .released) := by
  have pin := a.pinned
  cases p <;> cases e : session.expected <;> simp [Routed, e] at route pin
  all_goals
    subst action
    cases before <;> simp_all [lookup, attempt, ReceiptHandoff.Accepts]

/-- A faithful positive decision projects to a completed unary exchange
and a legal handoff caller. A compatible message alone does not imply
that the deployed receiver was ever active. -/
public theorem handoff {a : Ack session} {action : Action}
    (route : Routed session.expected p action) (before : ReceiptHandoff.Retention.Phase)
    (allowed : before = .active ∨ (p = .install ∧ before ≠ .released)) :
    let q := lookup a action
    let ack : ReceiptHandoff.Ack Order String Lean.Json := ⟨session.order, a.reference, a.json⟩
    ReceiptHandoff.Delivered q ack ∧
      (RequestReply.caller q ReceiptHandoff.Accepts).MTr .ready
        [.request q, .response ack] (.accepted ack) := by
  have accepted := (ReceiptHandoff.Retention.projected
    ((receiving_iff (a := a) route before).mpr allowed)).2.2
  exact ⟨accepted, ReceiptHandoff.caller_iff.mpr ⟨rfl, accepted⟩⟩

end Receiving

end Hydra.Protocol.NamedDelivery
