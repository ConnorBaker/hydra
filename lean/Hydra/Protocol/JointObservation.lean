module

public import Hydra.Protocol.AuthorityCall
public import Hydra.Protocol.RequestReply
public import Mathlib.Data.Finset.Basic

/-! One request for a whole selection, one receiving certificate. The
caller checks the entire certificate against its retained request. The
service relation describes the positive exchanges. A provider must still
justify that the certificate describes a single observation. -/

namespace Hydra.Protocol.JointObservation

open AuthorityCall (Value initial serviceLts service_trace service_completed_trace)

variable {Q R : Type}

/-- Send the complete selection, then return the correlated certificate. -/
public abbrev exchange (Q R : Type) := AuthorityCall.exchange Q R

/-- The client and receiving service processes projected from the exchange. -/
public abbrev endpoints (Q R : Type) := AuthorityCall.endpoints Q R

/-- The logical reply cites the exact request. No wire echo is prescribed. -/
public def Accepts (check : Q → R → Bool) (q : Q) (answer : Q × R) : Prop :=
  answer.1 = q ∧ check q answer.2 = true

/-- The caller can accept one whole certificate, reject it or lose the call. -/
public abbrev Message (check : Q → R → Bool) (q : Q) :=
  RequestReply.Message (Accepts check q)

/-- A completed positive exchange of the projected endpoints, independent
of the initial contents of the receiving service's message cell. -/
public def Delivered (check : Q → R → Bool) (q : Q) (r : R) : Prop :=
  ∀ old : Value Q R, ∃ events final,
    (serviceLts (fun request receipt => check request receipt = true)).MTr (initial q old) events final ∧
    (∀ role, final.net role = .nil) ∧ final.store .client () = .response q r

variable {check : Q → R → Bool} {q sent : Q} {r : R}

/-- Successful projection gives exactly the checked certificates. -/
public theorem delivered_iff : Delivered check q r ↔ check q r = true := by
  constructor
  · intro delivery
    obtain ⟨_, _, trace, done, heard⟩ := delivery (.request q)
    obtain ⟨reply, _, stored, _, ok⟩ := service_completed_trace trace done
    obtain rfl := (Value.response.inj (stored.symm.trans heard)).2
    exact ok
  · intro ok old
    obtain ⟨final, trace, stored, done⟩ :=
      service_trace (answers := fun x y => check x y = true) (request := q) (reply := r) ok old
    exact ⟨_, final, trace, done, stored⟩

/-- Any accepting local trace is precisely one call and its matching
projected reply. Even a valid certificate for another call cannot
complete this pending exchange under that other call's identity. -/
public theorem caller_iff {events} :
    (RequestReply.caller q (Accepts check)).MTr .ready events (.accepted (sent, r)) ↔
      events = [.request q, .response (sent, r)] ∧ sent = q ∧ Delivered check q r := by
  rw [delivered_iff]
  refine ⟨RequestReply.accepted_trace, ?_⟩
  rintro ⟨rfl, same, ok⟩
  exact RequestReply.response_trace ⟨same, ok⟩

/-- A checker reflecting exact coverage has no successful projected
delivery of a strict subset or a superset. -/
public theorem covered {A : Type} (delivery : Delivered check q r)
    {required : Q → Finset A} {present : R → Finset A}
    (exactRoots : ∀ x y, check x y = true → present y = required x) :
    present r = required q :=
  exactRoots q r (delivered_iff.mp delivery)

/-- Even when the provider can send arbitrary certificates, the joint
successful traces require both permission to send and caller validation.
The two traces must name the same pending request and receipt. -/
public theorem exchange_iff {offers : Q → R → Prop} {old : Value Q R} {events localEvents} :
    ((∃ final, (serviceLts offers).MTr (initial q old) events final ∧
         (∀ role, final.net role = .nil) ∧ final.store .client () = .response sent r) ∧
       (RequestReply.caller q (Accepts check)).MTr .ready localEvents (.accepted (sent, r))) ↔
    events = [.com .client .service (.request q), .com .service .client (.response q r)] ∧
    localEvents = [.request q, .response (sent, r)] ∧ sent = q ∧ offers q r ∧ check q r = true := by
  rw [caller_iff, delivered_iff]
  constructor
  · rintro ⟨⟨final, path, done, got⟩, localEq, rfl, ok⟩
    obtain ⟨reply, shape, stored, _, allowed⟩ := service_completed_trace path done
    obtain rfl := (Value.response.inj (stored.symm.trans got)).2
    exact ⟨shape, localEq, rfl, allowed, ok⟩
  · rintro ⟨rfl, rfl, rfl, allowed, ok⟩
    obtain ⟨final, run, stored, done⟩ := service_trace allowed old
    exact ⟨⟨final, run, done, stored⟩, rfl, rfl, ok⟩

end Hydra.Protocol.JointObservation
