module

public import HydraJobsetSession.Protocol.JobsetGateway
import all HydraJobsetSession.Protocol.JobsetGateway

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
    obtain ⟨first, _⟩ := first
    cases first with
    | com tr ev store =>
      cases tr with
      | com send recv net =>
        cases p <;> cases q <;> cases send
        cases recv
        rw [Cslib.Mech.LocalSig.Expr.Eval.var_iff] at ev
        subst ev
        cases rest with
        | stepL second done =>
          obtain ⟨second, obs2⟩ := second
          cases second with
          | com tr' ev' store' =>
            rw [net] at tr'
            cases tr' with
            | com send' recv' net' =>
              cases r <;> cases s <;> cases send'
              cases recv'
              rw [Cslib.Mech.LocalSig.Expr.Eval.call_iff] at ev'
              obtain ⟨argVal, harg, applied⟩ := ev'
              rw [Cslib.Mech.LocalSig.Expr.Eval.var_iff] at harg
              subst harg
              rw [store] at applied
              cases received with
              | command => cases applied
              | result returned answer =>
                change returned = request at applied
                subst returned
                have observed : observes request answer := obs2 request answer rfl
                cases done
                exact ⟨rfl, rfl, rfl, rfl, rfl, answer, rfl, observed, by rw [store']; rfl,
                  fun role => by rw [net']; cases role <;> rfl, response_trace _⟩

end Hydra.Protocol.JobsetGateway
