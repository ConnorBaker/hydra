import Hydra.Controller.Planning.Baseline.Relay.Core
import Hydra.Controller.WarmPool.Pressure.Verified
import Hydra.Controller.Planning.Baseline.Grpc
import Hydra.Protocol.AuthorityCall
import Init.System.ST
import Init.System.IO

/-!
Polling the latest baseline. The remote service can return the same interval
for many distinct challenges. The relay's retained file and the scheduler's
elapsed watermark supply independent limits on reuse.
-/

namespace Hydra.Controller.Planning.Baseline.Grpc

open Hydra.Protocol Hydra.Controller.WarmPool
open Cslib Cslib.StatefulProcesses

/-- Acceptance after a previous publication strictly advances the elapsed
endpoint on that meter. Changing the UTC stamp alone cannot suffice. -/
theorem advances {policy : Policy} {previous pair : Pair} {cutMs : Nat}
    (accepted : Relay.accepts policy (some previous) pair cutMs = true) :
    previous.meter = pair.meter ∧ previous.last.clockUsec < pair.last.clockUsec ∧
      previous.lastAtMs ≤ pair.lastAtMs := by
  unfold Relay.accepts at accepted
  split at accepted
  · contradiction
  simp only [Option.all, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at accepted
  exact ⟨accepted.2.1.1, accepted.2.1.2, accepted.2.2⟩

/-- With no retained file, a pressure signal satisfies the relay's checks
at that same cut, using that same policy. The relay also admits low CPU. -/
theorem eligible {rule : Pressure.Rule} {worker : Worker} {source : Demand}
    {pair : Pair} {cutMs seen value : Nat}
    (signal : (Pressure.evaluate rule worker source pair cutMs seen).2 = some value) :
    Relay.accepts rule.meter none pair cutMs = true := by
  obtain ⟨_, _, identified, incarnation, positive, duration, _, meter, past, age, delay,
    rate, _⟩ := (Pressure.accepted_iff ..).mp signal
  obtain ⟨b, bound, old, horizon⟩ := (bindAt_window_iff cutMs 0 rule.meter pair (by omega)).mpr
    ⟨meter, past, age, by rw [Nat.add_zero]; exact delay⟩
  rw [Nat.add_zero] at horizon
  simp [Relay.accepts, bound, Relay.compatible, identified, incarnation, rate, ← meter, old, horizon]

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {latest : IO (Option Pair)} {s t : Token} {request response : ByteArray}

/-- A successful handler invocation read an actual pair. Its response
decodes under this request's nonce to that very pair. -/
theorem handle_ok (ok : handle latest request s = .ok (response, .ok) t) :
    ∃ nonce pair, decodeRequest request = some nonce ∧ request = encodeRequest nonce ∧
      latest s = .ok (some pair) t ∧ response = encodeReply nonce pair ∧
      decodeReply nonce response = some pair := by
  unfold handle at ok
  cases h : decodeRequest request with
  | none => rw [h] at ok; cases ok
  | some nonce =>
    rw [h] at ok
    obtain ⟨value, u, read, rest⟩ := EST.bind_ok.mp ok
    have lift : (liftM latest.toBaseIO : IO (Except IO.Error (Option Pair))) s =
        match latest s with
        | .ok pair v => EST.Out.ok (Except.ok pair) v
        | .error e v => EST.Out.ok (Except.error e) v := by
      change EST.Out.ok (latest.toBaseIO s).val (latest.toBaseIO s).state = _
      unfold EIO.toBaseIO
      cases latest s <;> rfl
    rw [lift] at read
    cases result : latest s with
    | error =>
      rw [result] at read
      cases read
      cases rest
    | ok option =>
      rw [result] at read
      cases read
      cases option with
      | none => cases rest
      | some pair =>
        dsimp only at rest
        split at rest
        · rename_i checked
          cases rest
          exact ⟨nonce, pair, rfl, decodeRequest_exact h, rfl, rfl, checked⟩
        · cases rest

/-- Logical messages contain the request and response bodies. The
association of a response with a request is explicit in the choreography. -/
abbrev Value := AuthorityCall.Value ByteArray ByteArray

/-- A successful body exchange uses the read-only gRPC handler at fixed
input and output IO tokens. Failure has no successful endpoint trace. -/
def network (latest : IO (Option Pair)) (s t : Token) :=
  AuthorityCall.serviceLts fun request response =>
    handle latest request s = .ok (response, .ok) t

/-- Any successful handler reply admits a complete exchange from every
initial service cell. -/
theorem exchange_trace (ok : handle latest request s = .ok (response, .ok) t) (old : Value) :
    ∃ final, (network latest s t).MTr (AuthorityCall.initial request old)
      [.com .client .service (.request request), .com .service .client (.response request response)] final ∧
      final.store .client () = .response request response ∧ ∀ role, final.net role = .nil :=
  AuthorityCall.service_trace (answers := fun q r => handle latest q s = .ok (r, .ok) t)
    (request := request) (reply := response) ok old

/-- Every terminating projection returns the exact observation read by
the service, including the original meter identity and timestamps. -/
theorem completed_trace {old : Value} {events final}
    (run : (network latest s t).MTr (AuthorityCall.initial request old) events final)
    (done : ∀ role, final.net role = .nil) :
    ∃ nonce pair response,
      events = [.com .client .service (.request request), .com .service .client (.response request response)] ∧
      final.store .client () = .response request response ∧
      decodeRequest request = some nonce ∧ request = encodeRequest nonce ∧
      latest s = .ok (some pair) t ∧ response = encodeReply nonce pair ∧
      decodeReply nonce response = some pair := by
  obtain ⟨response, labels, heard, _, ok⟩ := AuthorityCall.service_completed_trace
    (answers := fun q r => handle latest q s = .ok (r, .ok) t) run done
  obtain ⟨nonce, pair, exactReply⟩ := handle_ok ok
  exact ⟨nonce, pair, response, labels, heard, exactReply⟩

/-- A fresh poll can return a previously consumed pair. At the original
cut both checks can pass again if both watermarks are forgotten. Retaining
the file excludes another publication at any cut. Retaining the scheduler
watermark excludes another positive signal even if source demand changes. -/
theorem repeated_read {rule : Pressure.Rule} {worker : Worker} {source : Demand}
    {pair : Pair} {cutMs seen value : Nat}
    (signal : (Pressure.evaluate rule worker source pair cutMs seen).2 = some value)
    (unchanged : latest s = .ok (some pair) t)
    (ok : handle latest request s = .ok (response, .ok) t) :
    (∃ nonce, decodeRequest request = some nonce ∧ decodeReply nonce response = some pair) ∧
    Relay.accepts rule.meter none pair cutMs = true ∧
    (Pressure.evaluate rule worker source pair cutMs 0).2 = some value ∧
    (∀ policy cut, Relay.accepts policy (some pair) pair cut = false) ∧
    ∀ next cut, (Pressure.evaluate rule worker next pair cut
      (Pressure.evaluate rule worker source pair cutMs seen).1).2 = none := by
  obtain ⟨nonce, _, challenge, _, read, _, decoded⟩ := handle_ok ok
  cases unchanged.symm.trans read
  obtain ⟨forgot, retained⟩ := Pressure.replay signal
  refine ⟨⟨nonce, challenge, decoded⟩, eligible signal, forgot, ?_, retained⟩
  intro policy cut
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact Nat.lt_irrefl _ (advances accepted).2.1

end Hydra.Controller.Planning.Baseline.Grpc
