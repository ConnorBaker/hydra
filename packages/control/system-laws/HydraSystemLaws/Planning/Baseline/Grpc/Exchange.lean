module

public import HydraElasticity.Planning.Baseline.Relay.Core
public import HydraElasticityFilesLaws.Elasticity.Planning.Baseline.Relay.Publication
public import HydraElasticityLaws.WarmPool.Pressure.Verified
public import HydraElasticityRpc.Planning.Baseline.Grpc
public import HydraElasticityRpcLaws.Planning.Baseline.Grpc
public import HydraSessions.AuthorityCall
import HydraFoundationProof.WP
import all HydraElasticity.Planning.Baseline.Relay.Core
import all HydraElasticityLaws.WarmPool.Pressure.Verified
import all HydraElasticityRpc.Planning.Baseline.Grpc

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
public theorem advances {policy : Policy} {previous pair : Pair} {cutMs : Nat}
    (accepted : Relay.accepts policy (some previous) pair cutMs = true) :
    previous.meter = pair.meter ∧ previous.last.clockUsec < pair.last.clockUsec ∧
      previous.lastAtMs ≤ pair.lastAtMs := by
  unfold Relay.accepts at accepted
  split at accepted
  · contradiction
  simp only [Option.all, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at accepted
  exact ⟨accepted.2.2.1.1, accepted.2.2.1.2, accepted.2.2.2⟩

/-- With no retained file, a pressure signal satisfies the relay's checks
at that same cut, using that same policy. The relay also admits low CPU. -/
public theorem eligible {rule : Pressure.Rule} {worker : Worker} {source : Demand}
    {pair : Pair} {cutMs seen value : Nat}
    (signal : (Pressure.evaluate rule worker source pair cutMs seen).2 = some value) :
    Relay.accepts rule.meter none pair cutMs = true := by
  obtain ⟨_, _, identified, incarnation, positive, duration, _, meter, past, age, delay,
    rate, _⟩ := (Pressure.accepted_iff ..).mp signal
  obtain ⟨b, bound, old, horizon⟩ := (bindAt_window_iff cutMs 0 rule.meter pair (by omega)).mpr
    ⟨meter, past, age, by rw [Nat.add_zero]; exact delay⟩
  rw [Nat.add_zero] at horizon
  simp [Relay.accepts, bound, Relay.compatible, identified, incarnation, rate, ← meter, old, horizon]

open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem tryCatch_ok {ε α : Type} {x : EIO ε α} {handle : ε → EIO ε α}
    {a : α} {s t : Token} (h : tryCatch x handle s = .ok a t) :
    x s = .ok a t ∨ ∃ e u, x s = .error e u ∧ handle e u = .ok a t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · left; assumption
  · right; exact ⟨_, _, by assumption, by assumption⟩

private theorem liftM_toBaseIO_eq {α : Type} (x : IO α) (s : Token) :
    (liftM x.toBaseIO : IO (Except IO.Error α)) s =
      match x s with
      | .ok answer v => .ok (Except.ok answer) v
      | .error e v => .ok (Except.error e) v := by
  cases hx : x s with
  | ok answer v =>
    apply Triple.ok_of
    set_option experimental.vcgen true in vcgen <;> simp_all
  | error e v =>
    apply Triple.ok_of
    set_option experimental.vcgen true in vcgen <;> simp_all

variable {latest : IO (Option Pair)} {s t : Token} {request response : ByteArray}

/-- A successful handler invocation read an actual pair. Its response
decodes under this request's nonce to that very pair. -/
public theorem handle_ok (ok : handle latest request s = .ok (response, .ok) t) :
    ∃ nonce pair, decodeRequest request = some nonce ∧ request = encodeRequest nonce ∧
      latest s = .ok (some pair) t ∧ response = encodeReply nonce pair ∧
      decodeReply nonce response = some pair := by
  unfold handle at ok
  cases h : decodeRequest request with
  | none => rw [h] at ok; cases (eio_pure_ok ok).1
  | some nonce =>
    rw [h] at ok
    obtain ⟨value, u, read, rest⟩ := eio_bind_ok ok
    rw [liftM_toBaseIO_eq latest s] at read
    cases result : latest s with
    | error =>
      rw [result] at read
      cases read
      obtain ⟨hEq, _⟩ := eio_pure_ok rest
      cases (Prod.mk.inj hEq).2
    | ok option =>
      rw [result] at read
      cases read
      cases option with
      | none =>
        obtain ⟨hEq, _⟩ := eio_pure_ok rest
        cases (Prod.mk.inj hEq).2
      | some pair =>
        dsimp only at rest
        split at rest
        · rename_i checked
          obtain ⟨hEq, rfl⟩ := eio_pure_ok rest
          cases (Prod.mk.inj hEq).1
          exact ⟨nonce, pair, rfl, decodeRequest_exact h, rfl, rfl, checked⟩
        · obtain ⟨hEq, _⟩ := eio_pure_ok rest
          cases (Prod.mk.inj hEq).2

/-- Logical messages contain the request and response bodies. The
association of a response with a request is explicit in the choreography. -/
public abbrev Value := AuthorityCall.Value ByteArray ByteArray

/-- A successful body exchange uses the read-only gRPC handler at fixed
input and output IO tokens. Failure has no successful endpoint trace. -/
public def answers (latest : IO (Option Pair)) (s t : Token) (request response : ByteArray) : Prop :=
  handle latest request s = .ok (response, .ok) t

/-- The synchronous endpoint network for the gRPC request/reply exchange. -/
public def network :
    LTS (AuthorityCall.Configuration ByteArray ByteArray) (Cfg.TrLabel.{0} AuthorityCall.Role Empty) :=
  AuthorityCall.serviceLts

/-- Any successful handler reply admits a complete exchange from every
initial service cell. -/
public theorem exchange_trace (ok : handle latest request s = .ok (response, .ok) t) (old : Value) :
    ∃ final, network.MTr (AuthorityCall.initial (answers latest s t) request old)
      [.com .client .service (.request request : Value),
       .com .service .client (.response request response : Value)] final ∧
      final.store .client () = .response request response ∧ ∀ role, final.net role = .nil :=
  AuthorityCall.service_trace (answers := answers latest s t)
    (request := request) (reply := response) ok old

/-- Every terminating projection returns the exact observation read by
the service, including the original meter identity and timestamps. -/
public theorem completed_trace {old : Value} {events final}
    (run : network.MTr (AuthorityCall.initial (answers latest s t) request old) events final)
    (done : ∀ role, final.net role = .nil) :
    ∃ nonce pair response,
      events = [.com .client .service (.request request : Value),
        .com .service .client (.response request response : Value)] ∧
      final.store .client () = .response request response ∧
      decodeRequest request = some nonce ∧ request = encodeRequest nonce ∧
      latest s = .ok (some pair) t ∧ response = encodeReply nonce pair ∧
      decodeReply nonce response = some pair := by
  obtain ⟨response, labels, heard, _, ok⟩ := AuthorityCall.service_completed_trace
    (answers := answers latest s t) run done
  obtain ⟨nonce, pair, exactReply⟩ := handle_ok ok
  exact ⟨nonce, pair, response, labels, heard, exactReply⟩

/-- A fresh poll can return a previously consumed pair. At the original
cut both checks can pass again if both watermarks are forgotten. Retaining
the file excludes another publication at any cut. Retaining the scheduler
watermark excludes another positive signal even if source demand changes. -/
public theorem repeated_read {rule : Pressure.Rule} {worker : Worker} {source : Demand}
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

variable {endpoint : Hydra.Transport.Grpc.Endpoint} {pair : Pair}

private theorem successful {action : IO (Option Pair)}
    (ok : (tryCatch action fun _ => pure none) s = .ok (some pair) t) :
    action s = .ok (some pair) t := by
  rcases tryCatch_ok ok with hx | ⟨_, _, _, hCatch⟩
  · exact hx
  · cases (eio_pure_ok hCatch).1

/-- Invert the polling client at its actual deadline, challenge draw,
bounded fetch and final clock observation. -/
private theorem optionLift_bind {α β : Type} {x : IO α} {f : α → OptionT IO β} {v : Option β}
    (ok : (OptionT.lift x >>= f).run s = .ok v t) :
    ∃ a u, x s = .ok a u ∧ (f a).run u = .ok v t := by
  change ((do let a ← x; pure (some a)) >>= fun | some a => (f a).run | none => pure none) s = .ok v t at ok
  obtain ⟨a?, u, hx, hf⟩ := eio_bind_ok ok
  obtain ⟨a, w, hx', hpure⟩ := eio_bind_ok hx
  obtain ⟨hEq, rfl⟩ := eio_pure_ok hpure
  cases hEq
  exact ⟨a, w, hx', hf⟩

private theorem optionGuard_bind {p : Prop} [Decidable p] {α : Type}
    {f : Unit → OptionT IO α} {v : α}
    (ok : (guard p >>= f).run s = .ok (some v) t) :
    p ∧ (f ()).run s = .ok (some v) t := by
  by_cases hp : p
  · refine ⟨hp, ?_⟩
    simp only [guard, hp, ↓reduceIte, bind, OptionT.bind, pure, OptionT.pure, OptionT.run, OptionT.mk] at ok
    obtain ⟨o, u, h1, h2⟩ := eio_bind_ok ok
    obtain ⟨hEq, rfl⟩ := eio_pure_ok h1
    cases hEq
    exact h2
  · simp only [guard, hp, ↓reduceIte, bind, OptionT.bind, failure, Alternative.failure,
      OptionT.fail, pure, OptionT.run, OptionT.mk] at ok
    obtain ⟨o, u, h1, h2⟩ := eio_bind_ok ok
    obtain ⟨hEq, rfl⟩ := eio_pure_ok h1
    cases hEq
    cases (eio_pure_ok h2).1

/-- Invert the polling client at its actual deadline, challenge draw,
bounded fetch and final clock observation. -/
public theorem read_ok (ok : read endpoint s = .ok (some pair) t) :
    ∃ limit u nonce a bytes b after,
      (liftM endpoint.deadline : IO Nat) s = .ok limit u ∧
      IO.getRandomBytes 32 u = .ok nonce a ∧
      fetch endpoint limit (encodeRequest nonce) a = .ok bytes b ∧
      (liftM IO.monoMsNow : IO Nat) b = .ok after t ∧
      after < limit ∧ decodeReply nonce bytes = some pair := by
  unfold read at ok
  have body := successful ok
  obtain ⟨limit, u, start, rest⟩ := optionLift_bind body
  obtain ⟨nonce, a, draw, rest⟩ := optionLift_bind rest
  obtain ⟨bytes, b, sent, rest⟩ := optionLift_bind rest
  dsimp only at rest
  obtain ⟨after, v, clock, rest⟩ := optionLift_bind (f := fun after => (do
    guard (after < limit)
    OptionT.mk (pure (decodeReply nonce bytes)) : OptionT IO Pair)) rest
  obtain ⟨early, rest⟩ := optionGuard_bind (f := fun _ => OptionT.mk (pure (decodeReply nonce bytes))) rest
  obtain ⟨decoded, rfl⟩ := eio_pure_ok rest
  exact ⟨limit, u, nonce, a, bytes, b, after, start, draw, sent, clock, early, decoded⟩

/-- A deployment identifies matching client and service calls by endpoint,
deadline, exact request and response bodies, then the IO boundaries of
the fetch and handler respectively. -/
public abbrev Correlation := Hydra.Transport.Grpc.Endpoint → Nat → ByteArray → ByteArray →
  Token → Token → Token → Token → Prop

/-- The transport supplies a corresponding successful invocation of the
configured handler for every body returned by a successful fetch. -/
public def Paired (endpoint : Hydra.Transport.Grpc.Endpoint) (latest : IO (Option Pair))
    (related : Correlation) : Prop :=
  ∀ limit request response a b, fetch endpoint limit request a = .ok response b →
    ∃ u v, related endpoint limit request response a b u v ∧
      handle latest request u = .ok (response, .ok) v

/-- A client poll with the corresponding handler and terminating
session execution. The outer boundaries belong to the client. -/
public def Delivered (endpoint : Hydra.Transport.Grpc.Endpoint) (latest : IO (Option Pair))
    (related : Correlation) (pair : Pair) (s t : Token) : Prop :=
    ∃ limit w nonce a bytes b after u v,
      (liftM endpoint.deadline : IO Nat) s = .ok limit w ∧
      IO.getRandomBytes 32 w = .ok nonce a ∧ nonce.size = 32 ∧
      fetch endpoint limit (encodeRequest nonce) a = .ok bytes b ∧
      (liftM IO.monoMsNow : IO Nat) b = .ok after t ∧ after < limit ∧
      related endpoint limit (encodeRequest nonce) bytes a b u v ∧
      handle latest (encodeRequest nonce) u = .ok (bytes, .ok) v ∧
      latest u = .ok (some pair) v ∧ bytes = encodeReply nonce pair ∧
      ∀ old : Value, ∃ final, network.MTr (AuthorityCall.initial (answers latest u v) (encodeRequest nonce) old)
        [.com .client .service (.request (encodeRequest nonce) : Value),
         .com .service .client (.response (encodeRequest nonce) bytes : Value)] final ∧
        final.store .client () = .response (encodeRequest nonce) bytes ∧ ∀ role, final.net role = .nil

/-- A successful paired poll delivers the very pair read by the service.
The challenge belongs to this client draw, and the projected service and
relay exchange the corresponding request and response bodies. -/
public theorem read_trace {related : Correlation} (paired : Paired endpoint latest related)
    (ok : read endpoint s = .ok (some pair) t) :
    Delivered endpoint latest related pair s t := by
  obtain ⟨limit, w, nonce, a, bytes, b, after, start, draw, sent, clock, early, decoded⟩ := read_ok ok
  obtain ⟨u, v, link, served⟩ := paired _ _ _ _ _ sent
  obtain ⟨other, measured, request, _, sample, encoded, checked⟩ := handle_ok served
  obtain ⟨rfl, width⟩ := same_nonce request decoded
  cases decoded.symm.trans checked
  exact ⟨limit, w, nonce, a, bytes, b, after, u, v, start, draw, width, sent, clock, early,
    link, served, sample, encoded, exchange_trace served⟩

/-- Even an otherwise acceptable body cannot rescue a poll whose final
clock sample reaches its deadline. -/
public theorem expired {limit after : Nat} {nonce bytes : ByteArray} {w a b : Token}
    (start : (liftM endpoint.deadline : IO Nat) s = .ok limit w)
    (draw : IO.getRandomBytes 32 w = .ok nonce a)
    (sent : fetch endpoint limit (encodeRequest nonce) a = .ok bytes b)
    (last : (liftM IO.monoMsNow : IO Nat) b = .ok after t)
    (late : limit ≤ after) :
    ∀ p v, read endpoint s ≠ .ok (some p) v := by
  intro p v ok
  obtain ⟨_, _, _, _, _, _, _, pre, rand, actual, clock, early, _⟩ := read_ok ok
  rw [start] at pre
  cases pre
  rw [draw] at rand
  cases rand
  rw [sent] at actual
  cases actual
  rw [last] at clock
  cases clock
  exact (Nat.not_lt_of_le late) early

/-- A previous answer still decodes with its original challenge, even
when a different sample prevents the handler from producing it now. -/
public theorem old_reply (ok : handle latest request s = .ok (response, .ok) t) :
    ∃ nonce measured, decodeRequest request = some nonce ∧
      decodeReply nonce response = some measured ∧ latest s = .ok (some measured) t ∧
      ∀ (later : IO (Option Pair)) u v, later u ≠ .ok (some measured) v →
        handle later request u ≠ .ok (response, .ok) v := by
  obtain ⟨nonce, measured, challenge, _, sample, _, accepted⟩ := handle_ok ok
  refine ⟨nonce, measured, challenge, accepted, sample, ?_⟩
  intro later u v changed current
  obtain ⟨_, _, challenge', _, sample', _, accepted'⟩ := handle_ok current
  cases challenge.symm.trans challenge'
  cases accepted.symm.trans accepted'
  exact changed sample'

/-- The relay's successful publication with its configured gRPC reader
uses exactly this paired poll between the retained read and policy checks. -/
public theorem published_trace {config : Relay.Config} {related : Correlation} :
    let remote : Hydra.Transport.Grpc.Endpoint := ⟨config.host, config.port.toUInt16, config.timeoutMs⟩
    Paired remote latest related →
      Relay.relayOnce config (read remote) s = .ok (some pair) t →
      ∃ a b, Delivered remote latest related pair a b ∧ Relay.Published config pair s a b t := by
  intro remote paired ok
  obtain ⟨a, b, polled, published⟩ := Relay.publication ok
  exact ⟨a, b, read_trace paired polled, published⟩

end Hydra.Controller.Planning.Baseline.Grpc
