import HydraRegistryRpcLaws.JobsetRunRegistry.Inventory

/-! Lookup at the installed trigger listener. A miss carries no trigger.
Pair the invocation and response separately from the provider's history. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup

open Hydra.Transport.Grpc (AddressResolver oneRequest)
open Hydra.Controller.JobsetRunRegistry.Grpc (ByteRegistry ObservedRows)
open private handle execute Grpc.Method.lookup Grpc.Command.lookup Grpc.Method.decode
  Grpc.Result.observed maxRequestBytes encodeScope putNumber encodeCommand encodeReply receive call decodeReply
  Grpc.observed single from HydraRegistryRpc.JobsetRunRegistry.Grpc

local notation "Answer" => Option (Run ByteArray ByteArray)
local notation "Token" => ST.Internal.Void IO.RealWorld

def callback (authority : ByteArray) (registry : ByteRegistry) :=
  oneRequest (handle authority registry Grpc.Method.lookup)

theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    Hydra.Transport.Grpc.Routes.lookup (Inventory.listener authority registry)
      "/hydra.registry.v1.JobsetRunRegistry/Lookup" = some (.clientStream (callback authority registry)) := by
  exact rfl

def request (authority scope trigger : ByteArray) :=
  encodeCommand authority scope (Grpc.Command.lookup trigger)

def Admitted (authority scope trigger : ByteArray) : Prop :=
  (request authority scope trigger).size ≤ maxRequestBytes ∧ authority.isEmpty = false ∧
  Grpc.Method.decode Grpc.Method.lookup (request authority scope trigger) =
    .ok (authority, scope, Grpc.Command.lookup trigger)

def entries (trigger : ByteArray) (answer : Answer) := answer.toArray.map (trigger, ·)

def response (authority scope trigger : ByteArray) (answer : Answer) :=
  encodeReply authority scope Grpc.Result.observed (entries trigger answer)

/-- The reply to an absent lookup omits the trigger, even for distinct
requests to the same authority, scope and method. -/
theorem miss_omits_trigger (authority scope : ByteArray) :
    ∃ bytes, ∀ trigger, response authority scope trigger none = .ok bytes := by
  refine ⟨putNumber (encodeScope authority scope) 3 1, fun trigger => ?_⟩
  rw [response, show entries trigger none = #[] by simp [entries]]
  rfl

variable {authority scope trigger body : ByteArray} {registry : ByteRegistry}
  {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : Token}

theorem invoked
    (valid : Admitted authority scope trigger)
    (sent : callback authority registry #[request authority scope trigger] u = .ok (body, .ok) v) :
    ∃ result, registry.lookup scope trigger u = .ok result v ∧
      response authority scope trigger result = .ok body := by
  obtain ⟨size, named, decoded⟩ := valid
  simp only [callback, Transport.Grpc.oneRequest_singleton, handle, not_lt.mpr size,
    ite_false, decoded, named, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true] at sent
  have liftBind {α β} (x : BaseIO α) (k : α → IO β) :
      (liftM x >>= k) u = k (x u).val (x u).state := rfl
  simp only [execute, liftBind, EIO.toBaseIO] at sent
  erw [EST.bind_apply] at sent
  cases port : registry.lookup scope trigger u with
  | error e w => rw [port] at sent; cases sent
  | ok result w =>
    rw [port] at sent
    have runPure {α} (a : α) (z : Token) : (pure a : IO α) z = .ok a z := rfl
    simp only [runPure] at sent
    cases encoded : encodeReply authority scope Grpc.Result.observed (result.toArray.map (trigger, ·)) <;>
      rw [encoded] at sent <;> cases sent
    exact ⟨_, rfl, encoded⟩

/-- Supply the actual invocation and receive at their own IO boundaries.
These equalities cannot establish physical delivery, authentication,
or the order of this receive relative to any commit. -/
structure Exchange (authority scope trigger : ByteArray) (registry : ByteRegistry)
    (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) (u v s t : Token) : Prop where
  /-- The request decodes as Lookup on exactly this authority, scope and trigger. -/
  valid : Admitted authority scope trigger
  /-- The designated invocation and receive share a successful response body.
  The actual encoded reply must decode to the rows of this lookup. -/
  transferred : ∃ body,
    callback authority registry #[request authority scope trigger] u = .ok (body, .ok) v ∧
    receive authority endpoint resolve scope (Grpc.Command.lookup trigger) s = .ok body t ∧
    ∀ result, registry.lookup scope trigger u = .ok result v →
      response authority scope trigger result = .ok body →
      ObservedRows authority scope body (entries trigger result)

/-- Recover the exact result of this provider invocation, including absence.
Only the codec round trip for its actual response is needed. -/
theorem Exchange.client
    (exchange : Exchange authority scope trigger registry endpoint resolve u v s t) :
    ∃ result, registry.lookup scope trigger u = .ok result v ∧
      (Grpc.client authority endpoint resolve).lookup scope trigger s = .ok result t := by
  obtain ⟨body, sent, received, codec⟩ := exchange.transferred
  obtain ⟨result, port, encoded⟩ := invoked exchange.valid sent
  have decoded := codec result port encoded
  unfold ObservedRows at decoded
  have read : Grpc.observed (call authority endpoint resolve scope (Grpc.Command.lookup trigger)) s =
      .ok (entries trigger result) t := by
    unfold Grpc.observed
    refine EST.bind_ok.mpr ⟨(Grpc.Result.observed, entries trigger result), t, ?_, rfl⟩
    unfold call
    refine EST.bind_ok.mpr ⟨body, t, received, ?_⟩
    rw [decoded]
    rfl
  have point : single (call authority endpoint resolve scope (Grpc.Command.lookup trigger)) s =
      .ok (result.map (trigger, ·)) t := by
    delta single
    refine EST.bind_ok.mpr ⟨_, _, read, ?_⟩
    cases result
    · rw [show entries trigger none = #[] by simp [entries]]; rfl
    · rename_i run
      rw [show entries trigger (some run) = #[(trigger, run)] by simp [entries]]; rfl
  refine ⟨result, port, ?_⟩
  delta Grpc.client
  refine EST.bind_ok.mpr ⟨_, _, point, ?_⟩
  cases result <;> simp only [Option.map, Option.mapM, beq_self_eq_true, ite_true] <;> rfl

open Hydra.Protocol.JobsetRegistration

variable {calls : List Invocation} {cut : Promotion.Cut (Issued authority calls) scope}

/-- Justify this port read against the applied rows for the queried scope.
A listener name and an echoed trigger supply no such evidence. -/
def AtCut (registry : ByteRegistry) (trigger : ByteArray) (u v : Token)
    (cut : Promotion.Cut (Issued authority calls) scope) : Prop :=
  ∀ result, registry.lookup scope trigger u = .ok result v →
    ∀ run, result = some run ↔ (trigger, run) ∈ cut.rows

/-- A miss excludes exactly the entries at this serving cut. A hit has an
issued registration for the original submission, binding and attempt.
This does not require an answer to that registration. -/
theorem Exchange.observation
    (exchange : Exchange authority scope trigger registry endpoint resolve u v s t)
    (served : AtCut registry trigger u v cut) :
    let read := (Grpc.client authority endpoint resolve).lookup scope trigger s
    (read = .ok none t ↔ ∀ run, (trigger, run) ∉ cut.rows) ∧
    ∀ run, (read = .ok (some run) t ↔ (trigger, run) ∈ cut.rows) ∧
      (read = .ok (some run) t →
        Issued authority calls ⟨⟨(scope, trigger), run.request⟩, run.binding⟩ run.attempt) := by
  obtain ⟨result, port, returned⟩ := exchange.client
  have entries := served result port
  simp only [returned, EST.Out.ok.injEq, and_true]
  refine ⟨?_, fun run => ⟨entries run, fun hit => cut.origin ((entries run).mp hit)⟩⟩
  simp only [← entries]
  cases result <;> simp

/-- Protect the row separately. Any covered serving cut then forces the
native client to return the original run, ruling out an old miss. -/
theorem Exchange.retained {run : Run ByteArray ByteArray} {before}
    (exchange : Exchange authority scope trigger registry endpoint resolve u v s t)
    (served : AtCut registry trigger u v cut)
    (steps : Relation.ReflTransGen (Promotion.Step (Issued authority calls) scope) before cut.active)
    (protectedRow : (trigger, run) ∈ before.protectedLog) :
    (Grpc.client authority endpoint resolve).lookup scope trigger s = .ok (some run) t := by
  have retained := AuthorityPromotion.State.served_prefix_of_steps (Promotion.history steps) cut.served
  exact ((exchange.observation served).2 run).1.mpr (retained.subset protectedRow)

end Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup
