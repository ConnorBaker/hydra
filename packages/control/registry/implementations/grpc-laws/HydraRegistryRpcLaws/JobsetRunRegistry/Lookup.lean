module

public import HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
public import HydraFoundationProof.WP

/-! Lookup at the installed trigger listener. A miss carries no trigger.
Pair the invocation and response separately from the provider's history. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup

open Hydra.Transport.Grpc (AddressResolver oneRequest)
open Hydra.Controller.JobsetRunRegistry.Grpc
open Hydra.WP

local notation "Answer" => Option (Run ByteArray ByteArray)

public def callback (authority : ByteArray) (registry : ByteRegistry) :=
  oneRequest (handle authority registry Grpc.Method.lookup)

public theorem installed (authority : ByteArray) (registry : ByteRegistry) :
    Hydra.Transport.Grpc.Routes.lookup (Inventory.listener authority registry)
      "/hydra.registry.v1.JobsetRunRegistry/Lookup" = some (.clientStream (callback authority registry)) := by
  exact rfl

public def request (authority scope trigger : ByteArray) :=
  encodeCommand authority scope (Grpc.Command.lookup trigger)

public def Admitted (authority scope trigger : ByteArray) : Prop :=
  (request authority scope trigger).size ≤ maxRequestBytes ∧ authority.isEmpty = false ∧
  Grpc.Method.decode Grpc.Method.lookup (request authority scope trigger) =
    .ok (authority, scope, Grpc.Command.lookup trigger)

public def entries (trigger : ByteArray) (answer : Answer) := answer.toArray.map (trigger, ·)

public def response (authority scope trigger : ByteArray) (answer : Answer) :=
  encodeReply authority scope Grpc.Result.observed (entries trigger answer)

/-- The reply to an absent lookup omits the trigger, even for distinct
requests to the same authority, scope and method. -/
public theorem miss_omits_trigger (authority scope : ByteArray) :
    ∃ bytes, ∀ trigger, response authority scope trigger none = .ok bytes := by
  refine ⟨putNumber (encodeScope authority scope) 3 1, fun trigger => ?_⟩
  rw [response, show entries trigger none = #[] by simp [entries]]
  rfl

variable {authority scope trigger body : ByteArray} {registry : ByteRegistry}
  {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver} {u v s t : World}

public theorem invoked
    (valid : Admitted authority scope trigger)
    (sent : callback authority registry #[request authority scope trigger] u = .ok (body, .ok) v) :
    ∃ result, registry.lookup scope trigger u = .ok result v ∧
      response authority scope trigger result = .ok body := by
  obtain ⟨size, named, decoded⟩ := valid
  simp only [callback, Transport.Grpc.oneRequest_singleton, handle, not_lt.mpr size,
    ite_false, decoded, named, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true,
    execute, EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq] at sent
  cases port : registry.lookup scope trigger u with
  | error e w =>
    rw [EIO.bind_of_error _ port] at sent
    dsimp only at sent
    cases (EIO.pure_ok sent).1
  | ok result w =>
    rw [EIO.bind_of_ok _ port, EIO.pure_eq] at sent
    dsimp only at sent
    cases encoded : encodeReply authority scope Grpc.Result.observed (result.toArray.map (trigger, ·)) <;>
      rw [encoded] at sent
    · dsimp only at sent; cases (EIO.pure_ok sent).1
    · dsimp only at sent
      obtain ⟨heq, rfl⟩ := EIO.pure_ok sent
      cases heq
      exact ⟨_, rfl, encoded⟩

/-- Supply the actual invocation and receive at their own IO boundaries.
These equalities cannot establish physical delivery, authentication,
or the order of this receive relative to any commit. -/
public structure Exchange (authority scope trigger : ByteArray) (registry : ByteRegistry)
    (endpoint : IO Grpc.Endpoint) (resolve : AddressResolver) (u v s t : World) : Prop where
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
public theorem Exchange.client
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
    refine EIO.bind_ok_iff.mpr ⟨(Grpc.Result.observed, entries trigger result), t, ?_, EIO.pure_eq _ _⟩
    unfold call
    refine EIO.bind_ok_iff.mpr ⟨body, t, received, ?_⟩
    rw [decoded, IO.ofExcept_ok_eq]
    exact EIO.pure_eq _ _
  have point : single (call authority endpoint resolve scope (Grpc.Command.lookup trigger)) s =
      .ok (result.map (trigger, ·)) t := by
    delta single
    refine EIO.bind_ok_iff.mpr ⟨_, _, read, ?_⟩
    cases result
    · rw [show entries trigger none = #[] by simp [entries]]; exact EIO.pure_eq _ _
    · rename_i run
      rw [show entries trigger (some run) = #[(trigger, run)] by simp [entries]]; exact EIO.pure_eq _ _
  refine ⟨result, port, ?_⟩
  delta Grpc.client
  refine EIO.bind_ok_iff.mpr ⟨_, _, point, ?_⟩
  cases result
  · simp only [Option.map, Option.mapM]
    exact EIO.pure_eq _ _
  · simp only [Option.map, Option.mapM, beq_self_eq_true, ite_true]
    exact EIO.map_of_ok _ (EIO.pure_eq _ _)

open Hydra.Protocol.JobsetRegistration

variable {calls : List Invocation} {cut : Promotion.Cut (Issued authority calls) scope}

/-- Justify this port read against the applied rows for the queried scope.
A listener name and an echoed trigger supply no such evidence. -/
public def AtCut (registry : ByteRegistry) (trigger : ByteArray) (u v : World)
    (cut : Promotion.Cut (Issued authority calls) scope) : Prop :=
  ∀ result, registry.lookup scope trigger u = .ok result v →
    ∀ run, result = some run ↔ (trigger, run) ∈ cut.rows

/-- A miss excludes exactly the entries at this serving cut. A hit has an
issued registration for the original submission, binding and attempt.
This does not require an answer to that registration. -/
public theorem Exchange.observation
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
public theorem Exchange.retained {run : Run ByteArray ByteArray} {before}
    (exchange : Exchange authority scope trigger registry endpoint resolve u v s t)
    (served : AtCut registry trigger u v cut)
    (steps : Relation.ReflTransGen (Promotion.Step (Issued authority calls) scope) before cut.active)
    (protectedRow : (trigger, run) ∈ before.protectedLog) :
    (Grpc.client authority endpoint resolve).lookup scope trigger s = .ok (some run) t := by
  have retained := AuthorityPromotion.State.served_prefix_of_steps (Promotion.history steps) cut.served
  exact ((exchange.observation served).2 run).1.mpr (retained.subset protectedRow)

end Hydra.Controller.JobsetRunRegistry.GrpcObservation.Lookup
