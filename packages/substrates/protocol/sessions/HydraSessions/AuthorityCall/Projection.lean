module

public import HydraSessions.AuthorityCall
public import HydraSessions.RequestReply

/-! The caller sees its submission and the returned payload. A separate
question is which fields of the submission suffice to validate the payload. -/

namespace Hydra.Protocol.AuthorityCall

open Cslib.StatefulProcesses

variable {Request Reply Key : Type}

/-- The response event omits the request already recorded on submission. -/
@[expose] public noncomputable def callerEvent : Cfg.TrLabel.{0} Role Empty →
    Option (RequestReply.Event Request Reply)
  | @Cfg.TrLabel.com _ _ α .client .service v => by
    classical
    exact if h : α = Value Request (fun _ => Reply) then
      match cast h v with
      | .request request => some (.request request)
      | _ => none
    else none
  | @Cfg.TrLabel.com _ _ α .service .client v => by
    classical
    exact if h : α = Value Request (fun _ => Reply) then
      match cast h v with
      | .response _ reply => some (.response reply)
      | _ => none
    else none
  | _ => none

/-- The caller's observations of a completed synchronous exchange. -/
public def Projected (answers : Request → Reply → Prop) (request : Request)
    (old : Value Request (fun _ => Reply)) (events : List (RequestReply.Event Request Reply)) : Prop :=
  ∃ labels final, (serviceLts (Request := Request) (Reply := fun _ => Reply)).MTr
    (initial answers request old) labels final ∧
    (∀ role, final.net role = .nil) ∧ labels.filterMap callerEvent = events

variable {answers : Request → Reply → Prop} {request : Request} {old : Value Request (fun _ => Reply)}
  {events : List (RequestReply.Event Request Reply)}

/-- With the same relation, the caller accepts exactly the projections of
terminating exchanges. A cut or a rejection is outside this language. -/
public theorem projected_iff :
    Projected answers request old events ↔
      ∃ reply, (RequestReply.caller request answers).MTr .ready events (.accepted reply) := by
  constructor
  · rintro ⟨labels, final, run, done, rfl⟩
    obtain ⟨reply, rfl, _, _, allowed⟩ := service_completed_trace run done
    exact ⟨reply, by simpa [callerEvent] using RequestReply.response_trace allowed⟩
  · rintro ⟨reply, accepted⟩
    obtain ⟨rfl, allowed⟩ := RequestReply.accepted_trace accepted
    obtain ⟨final, run, _, done⟩ := service_trace allowed old
    exact ⟨_, final, run, done, by simp [callerEvent]⟩

/-- Validate a reply against some request with the retained key. -/
@[expose] public def AcceptsBy (key : Request → Key) (answers : Request → Reply → Prop)
    (request : Request) (reply : Reply) : Prop :=
  ∃ other, key request = key other ∧ answers other reply

/-- Every accepted trace has a synchronous explanation for the original
request exactly when the key determines its permitted replies. -/
public theorem acceptsBy_sound_iff (key : Request → Key) (answers : Request → Reply → Prop) :
    (∀ request events reply, (RequestReply.caller request (AcceptsBy key answers)).MTr
      .ready events (.accepted reply) → Projected answers request old events) ↔
      Function.FactorsThrough answers key := by
  constructor
  · intro sound
    have transfer : ∀ a b, key a = key b → ∀ r, answers b r → answers a r := by
      intro a b same r allowed
      have valid : AcceptsBy key answers a r := ⟨b, same, allowed⟩
      obtain ⟨reply, trace⟩ := projected_iff.mp (sound a _ r (RequestReply.response_trace valid))
      obtain ⟨eq, ok⟩ := RequestReply.accepted_trace trace
      cases eq
      exact ok
    intro a b same
    funext r
    exact propext ⟨transfer b a same.symm r, transfer a b same r⟩
  · intro factors request events reply trace
    obtain ⟨rfl, other, same, allowed⟩ := RequestReply.accepted_trace trace
    rw [← factors same] at allowed
    exact projected_iff.mpr ⟨reply, RequestReply.response_trace allowed⟩

end Hydra.Protocol.AuthorityCall
