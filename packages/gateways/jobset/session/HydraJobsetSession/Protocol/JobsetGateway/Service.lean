module

public import HydraJobsetSession.Protocol.JobsetGateway

/-! Recover the command and result from the two projected communications. -/

namespace Hydra.Protocol.JobsetGateway

open Hydra.Jobset

/-- In any two-communication trace the caller sends its command and receives
a result allowed for that command. Both roles finish, and the result in the
caller’s cell determines a matching local session trace. -/
public theorem exchange_inv {observes : Observes} {request : Command} {old : Value}
    {p q r s : Role} {sent received : Value} {final : Configuration}
    (trace : (endpointLts observes).MTr (initial request old)
      [.com p q sent, .com r s received] final) :
    p = .caller ∧ q = .gateway ∧ r = .gateway ∧ s = .caller ∧
    sent = .command request ∧ ∃ answer : Result request,
      received = .result request answer ∧ observes request answer ∧
      final.store .caller () = received ∧ (∀ role, final.net role = .nil) ∧
      (caller request).MTr .ready [.request, .response answer] answer.phase := by
  cases trace with
  | stepL first rest =>
    obtain ⟨hl1, hnext1⟩ := Hydra.Sessions.RequestReplyChoreo.only_request
      Role.caller Role.gateway (by intro h; cases h) anyResult first.1
    cases hl1
    rw [hnext1] at rest
    cases rest with
    | stepL second done =>
      obtain ⟨resp, hrel, hl2, hnext2⟩ := Hydra.Sessions.RequestReplyChoreo.only_response
        Role.caller Role.gateway (by intro h; cases h) anyResult second.1
      cases hl2
      cases received with
      | command => cases hrel
      | result returned answer =>
        change returned = request at hrel
        subst returned
        have observed : observes request answer := second.2 request answer rfl
        cases done
        refine ⟨rfl, rfl, rfl, rfl, rfl, answer, rfl, observed, ?_, ?_, response_trace _⟩
        · rw [hnext2]
          rfl
        · intro role
          rw [hnext2]

end Hydra.Protocol.JobsetGateway
