module

public import HydraRegistryRpc.JobsetRunRegistry.Grpc
public import HydraFoundationProof.WP
public import HydraRegistryApi.JobsetRunRegistry
public import HydraTransport.Grpc
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
public import HydraTransportLaws.Proto.Strict
public import Grpc.Health
import Proto
import Std.Data.HashSet.Lemmas
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Routes
import all Grpc.Health
import all Grpc.Server

namespace Hydra.Controller.JobsetRunRegistry.Grpc

open Proto.Wire (Field WireType)
open Hydra.Transport.Grpc (AddressResolver oneRequest UnaryHandlerSpec)
open Hydra.Transport.Grpc.Routes (lookup Unique registerUnaryList unique_registerUnary_list)
open Hydra.WP

/-- The registry executable registers the five application methods after health. -/
public def listener (authority : ByteArray) (registry : ByteRegistry) : _root_.Grpc.Server :=
  register (_root_.Grpc.Health.register _root_.Grpc.Server.empty) authority registry

/-- The buffered unary callback installed for a `JobsetRunRegistry` method. -/
public def methodCallback (authority : ByteArray) (registry : ByteRegistry) (method : Method) :
    _root_.Grpc.Stream.ClientStreamHandler :=
  oneRequest (handle authority registry method)

/-- Registering the five `JobsetRunRegistry` methods onto `Server.empty` produces
unique routing and resolves every method path. -/
public theorem register_empty_unique (authority : ByteArray) (registry : ByteRegistry) :
    Unique (register _root_.Grpc.Server.empty authority registry) ∧
    ∀ m ∈ [Method.register, .lookup, .latest, .page, .inventory],
      lookup (register _root_.Grpc.Server.empty authority registry)
        s!"/{service}/{m.name}" = some (.clientStream (methodCallback authority registry m)) := by
  have hnodup : ((methodEntries authority registry).map fun e => s!"/{e.1}/{e.2.1}").Nodup := by
    change ["/hydra.registry.v1.JobsetRunRegistry/Register", "/hydra.registry.v1.JobsetRunRegistry/Lookup",
      "/hydra.registry.v1.JobsetRunRegistry/Latest", "/hydra.registry.v1.JobsetRunRegistry/Page",
      "/hydra.registry.v1.JobsetRunRegistry/Inventory"].Nodup
    decide
  have ⟨uniq, resolves⟩ := unique_registerUnary_list (methodEntries authority registry) hnodup
  exact ⟨uniq, fun m hm => resolves service m.name (handle authority registry m) (List.mem_map.mpr ⟨m, hm, rfl⟩)⟩

/-- Every registered route on `listener` (health plus the five registry methods) is unique. -/
public theorem listener_unique (authority : ByteArray) (registry : ByteRegistry) :
    Unique (listener authority registry) := by
  change ["/grpc.health.v1.Health/Check", "/hydra.registry.v1.JobsetRunRegistry/Register",
    "/hydra.registry.v1.JobsetRunRegistry/Lookup", "/hydra.registry.v1.JobsetRunRegistry/Latest",
    "/hydra.registry.v1.JobsetRunRegistry/Page", "/hydra.registry.v1.JobsetRunRegistry/Inventory"].Nodup
  decide

/-- Every `JobsetRunRegistry` method on `listener` resolves to its `methodCallback`. -/
public theorem listener_lookup (authority : ByteArray) (registry : ByteRegistry) (method : Method) :
    lookup (listener authority registry) s!"/{service}/{method.name}" =
      some (.clientStream (methodCallback authority registry method)) := by
  cases method <;> rfl

/-- Generic admission predicate for any `JobsetRunRegistry` method and decoded command. -/
public def AdmittedCommand (authority bytes scope : ByteArray) (method : Method) (command : Command) : Prop :=
  bytes.size ≤ maxRequestBytes ∧ authority.isEmpty = false ∧
    method.decode bytes = .ok (authority, scope, command)

/-- Typed `UnaryHandlerSpec` capturing the admitted execution and reply encoding of `handle`. -/
public def executeSpec (authority scope : ByteArray) (registry : ByteRegistry)
    (command : Command) : UnaryHandlerSpec Unit ByteArray where
  decode := fun _ => .ok ()
  action := fun _ => do
    let (result, entries) ← execute registry scope command
    match encodeReply authority scope result entries with
    | .ok encoded => return .ok encoded
    | .error message => return .error (.resourceExhausted message)
  encode := id

/-- For any admitted request, `handle` reduces directly to executing `command` and encoding its reply. -/
public theorem handle_admitted {authority bytes scope : ByteArray} {registry : ByteRegistry}
    {method : Method} {command : Command}
    (admitted : AdmittedCommand authority bytes scope method command) :
    handle authority registry method bytes = (do
      match ← (execute registry scope command).toBaseIO with
      | .error _ => return (ByteArray.empty, .unavailable "trigger registry operation could not be confirmed")
      | .ok (result, entries) =>
        match encodeReply authority scope result entries with
        | .ok encoded => return (encoded, .ok)
        | .error message => return (ByteArray.empty, .resourceExhausted message)) := by
  obtain ⟨size, named, decoded⟩ := admitted
  simp only [handle, Nat.not_lt.mpr size, ite_false, decoded, named, beq_self_eq_true,
    Bool.not_false, Bool.and_self, ite_true]
  rfl

/-- An admitted callback returns an OK reply body iff `execute` succeeds and `encodeReply` fits.
Routes through `executeSpec` and `UnaryHandlerSpec.handler_ok` on the forward direction. -/
public theorem callback_ok_iff {authority bytes scope : ByteArray} {registry : ByteRegistry}
    {method : Method} {command : Command} {body : ByteArray} {u v : World}
    (admitted : AdmittedCommand authority bytes scope method command) :
    methodCallback authority registry method #[bytes] u = .ok (body, .ok) v ↔
      ∃ result entries, execute registry scope command u = .ok (result, entries) v ∧
        encodeReply authority scope result entries = .ok body := by
  rw [methodCallback, Hydra.Transport.Grpc.oneRequest_singleton, handle_admitted admitted,
    EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq]
  cases port : execute registry scope command u with
  | error e w => simp [EIO.pure_ok_iff, _root_.Grpc.Status.unavailable, _root_.Grpc.Status.ok]
  | ok pair w =>
    dsimp only
    cases encoded : encodeReply authority scope pair.1 pair.2 with
    | error msg =>
      simp only [EIO.pure_ok_iff]
      exact ⟨(fun h => by cases h.1), (fun ⟨_, _, h, henc⟩ => by cases h; rw [encoded] at henc; cases henc)⟩
    | ok out =>
      constructor
      · intro h
        obtain ⟨heq, rfl⟩ := EIO.pure_ok h; cases heq
        have hspec : oneRequest (executeSpec authority scope registry command).handler
            #[ByteArray.empty] u = .ok (body, .ok) w := by
          rw [Hydra.Transport.Grpc.oneRequest_singleton]
          simp [UnaryHandlerSpec.handler, executeSpec, EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _),
            EIO.toBaseIO_eq, EIO.bind_of_ok _ port, encoded, EIO.pure_eq]
        obtain ⟨_, _, _, _, _, _, henc, _⟩ := UnaryHandlerSpec.handler_ok hspec rfl
        cases henc; exact ⟨pair.1, pair.2, rfl, encoded⟩
      · rintro ⟨_, _, h, henc⟩; cases h; rw [encoded] at henc; cases henc; exact EIO.pure_eq _ _

/-- Helper for read-only methods whose `execute` wraps an `IO α` as `(.observed, f answer)`. -/
public theorem callback_read_ok {authority bytes scope : ByteArray} {registry : ByteRegistry}
    {method : Method} {command : Command} {body : ByteArray} {u v : World}
    {act : IO α} {f : α → Array Entry}
    (admitted : AdmittedCommand authority bytes scope method command)
    (heq : execute registry scope command = (do return (.observed, f (← act))))
    (sent : methodCallback authority registry method #[bytes] u = .ok (body, .ok) v) :
    ∃ x, act u = .ok x v ∧ encodeReply authority scope .observed (f x) = .ok body := by
  obtain ⟨_, _, port, encoded⟩ := (callback_ok_iff admitted).mp sent
  rw [heq] at port
  obtain ⟨x, _, hact, hpure⟩ := EIO.bind_ok port
  obtain ⟨hpair, rfl⟩ := EIO.pure_ok hpure
  cases hpair; exact ⟨_, hact, encoded⟩

/-- The actual size, decoding and authority checks for a Register request.
Identities here are bytes at the port, after wire decoding. -/
public def Admitted (authority bytes scope trigger submission candidate : ByteArray) : Prop :=
  AdmittedCommand authority bytes scope .register (.register trigger submission candidate)

/-- The admitted native method performs exactly the requested port call.
Capture its result before the wire response is considered. -/
public theorem registerHandler_eq (authority bytes scope trigger submission candidate : ByteArray)
    (registry : ByteRegistry) (h : Admitted authority bytes scope trigger submission candidate) :
    registerHandler authority registry bytes = (do
      let answer ← (registry.ensure scope trigger submission candidate).toBaseIO
      return registrationResponse authority scope trigger answer) := by
  rw [registerHandler, handle_admitted h]
  funext s; unfold execute; dsimp only
  rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _),
    EIO.toBaseIO_eq, EIO.toBaseIO_eq]
  cases result : registry.ensure scope trigger submission candidate s with
  | error _ _ => rw [EIO.bind_of_error _ result]; simp [registrationResponse, EIO.pure_eq]
  | ok answer _ =>
    rw [EIO.bind_of_ok _ result]
    cases answer <;> dsimp only <;>
      simp only [EIO.pure_eq, registrationResponse, encodeRegistration] <;>
      split <;> simp_all only [EIO.pure_eq]

/-- One admitted body chooses just one operation. -/
public theorem Admitted.unique {authority bytes scope trigger submission candidate s t r c : ByteArray}
    (h : Admitted authority bytes scope trigger submission candidate)
    (h' : Admitted authority bytes s t r c) :
    scope = s ∧ trigger = t ∧ submission = r ∧ candidate = c := by
  simpa using h.2.2.symm.trans h'.2.2

private theorem uniqueBy_iff {α β : Type} [BEq β] [Hashable β] [LawfulBEq β] (key : α → β)
    (seen : Std.HashSet β) (rows : List α) :
    uniqueBy key seen rows = true ↔
      (rows.map key).Nodup ∧ ∀ x ∈ rows, key x ∉ seen := by
  induction rows generalizing seen with
  | nil => simp [uniqueBy]
  | cons x xs ih =>
    simp [uniqueBy, ih, List.nodup_cons, Std.HashSet.mem_insert]
    grind

public theorem distinct_iff (rows : Array (ByteArray × Run ByteArray ByteArray)) :
    distinct rows = true ↔
      (rows.toList.map Prod.fst).Nodup ∧ (rows.toList.map (·.2.attempt.invocation)).Nodup := by
  simp [distinct, uniqueBy_iff]

/-- A successful `checkBatch` preserves the row array and guarantees `distinct`. -/
public theorem batch_ok {found rows : Array Entry}
    {s t : World} (ok : checkBatch found s = .ok rows t) :
    found = rows ∧ distinct rows = true := by
  unfold checkBatch at ok
  split at ok
  · obtain ⟨ho, _⟩ := EIO.pure_ok ok; cases ho; exact ⟨rfl, by assumption⟩
  · obtain ⟨_, _, ht, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd ht).elim

/-- The body read by this page call, before decoding the scoped reply. -/
public def PageBody (authority : ByteArray) (endpoint : IO Endpoint) (resolve : AddressResolver)
    (scope : ByteArray) (after : UInt64) (limit : Nat) (start : World)
    (body : ByteArray) : Prop :=
  ∃ finish, receive authority endpoint resolve scope (.page after limit) start = .ok body finish

/-- The client sends the capped limit. Different requested limits can
therefore give exactly the same body at the same initial IO state. -/
public theorem pageBody_cap (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : AddressResolver) (scope : ByteArray) (after : UInt64) (limit : Nat)
    (start : World) (body : ByteArray) :
    PageBody authority endpoint resolve scope after limit start body ↔
      PageBody authority endpoint resolve scope after (min limit maxPageSize) start body := by
  simp only [PageBody, receive, encodeCommand, Command.method, Nat.min_assoc, Nat.min_self]
  rfl

/-- A scoped read reply carries rows but no page cursor or requested limit. -/
public def ObservedRows (authority scope body : ByteArray) (rows : Array (ByteArray × Run ByteArray ByteArray)) : Prop :=
  decodeReply authority scope body = .ok (.observed, rows)

/-- Any received body that decodes as `.observed` rows yields `observed (call ...) = .ok rows`. -/
public theorem observed_of_receive {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : AddressResolver} {scope body : ByteArray}
    {command : Command} {rows : Array Entry} {s t : World}
    (received : receive authority endpoint resolve scope command s = .ok body t)
    (decoded : ObservedRows authority scope body rows) :
    observed (call authority endpoint resolve scope command) s = .ok rows t := by
  unfold ObservedRows at decoded; unfold observed call
  exact EIO.bind_ok_iff.mpr ⟨(.observed, rows), t, EIO.bind_ok_iff.mpr ⟨body, t, received,
    by rw [decoded, IO.ofExcept_ok_eq, EIO.pure_eq]⟩, EIO.pure_eq _ _⟩

/-- Any received body that decodes as `entry.toArray` yields `single (call ...) = .ok entry`. -/
public theorem single_of_receive {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : AddressResolver} {scope body : ByteArray}
    {command : Command} {entry : Option Entry} {s t : World}
    (received : receive authority endpoint resolve scope command s = .ok body t)
    (decoded : ObservedRows authority scope body entry.toArray) :
    single (call authority endpoint resolve scope command) s = .ok entry t := by
  delta single
  refine EIO.bind_ok_iff.mpr ⟨entry.toArray, t, observed_of_receive received decoded, ?_⟩
  cases entry <;> exact EIO.pure_eq _ _

/-- The returned page contains exactly the rows decoded from this call's
body. The admission checks can reject a page but cannot change its rows. -/
public theorem client_page {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : AddressResolver} {scope : ByteArray}
    {after : UInt64} {limit : Nat} {rows : Array (ByteArray × Run ByteArray ByteArray)}
    {s t : World}
    (returned : (client authority endpoint resolve).page scope after limit s = .ok rows t) :
    distinct rows = true ∧ rows.size ≤ min limit maxPageSize ∧
    ∃ body, PageBody authority endpoint resolve scope after limit s body ∧
      ∀ found, ObservedRows authority scope body found ↔ rows = found := by
  unfold client at returned; dsimp only at returned
  obtain ⟨entries, _, read, rest⟩ := EIO.bind_ok returned
  have checked : entries = rows ∧ distinct rows = true ∧ entries.size ≤ min limit maxPageSize := by
    split at rest
    · obtain ⟨_, _, _, checked⟩ := EIO.bind_ok rest
      exact ⟨(batch_ok checked).1, (batch_ok checked).2, by assumption⟩
    · obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok rest; exact (EIO.throw_ok_absurd impossible).elim
  obtain ⟨rfl, unique, size⟩ := checked
  unfold observed call at read
  obtain ⟨⟨result, found⟩, _, called, obs⟩ := EIO.bind_ok read
  cases result with
  | observed =>
    dsimp only at obs
    obtain ⟨ho, rfl⟩ := EIO.pure_ok obs; cases ho
    obtain ⟨body, finish, received, decoded⟩ := EIO.bind_ok called
    refine ⟨unique, size, body, ⟨finish, received⟩, fun f => ?_⟩
    obtain ⟨hd, _⟩ := IO.ofExcept_ok decoded
    simp [ObservedRows, hd]
  | _ => exact (EIO.throw_ok_absurd obs).elim

/-- The two multi-row reads reject repetition before returning any rows.
The provider must still establish completeness for the requested snapshot. -/
public theorem client_distinct {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : AddressResolver} {scope : ByteArray}
    {rows : Array (ByteArray × Run ByteArray ByteArray)}
    {s t : World}
    (returned : (client authority endpoint resolve).inventory scope s = .ok rows t ∨
      ∃ after limit, (client authority endpoint resolve).page scope after limit s = .ok rows t) :
    distinct rows = true := by
  rcases returned with inventory | ⟨after, limit, page⟩
  · unfold client at inventory
    obtain ⟨_, _, _, checked⟩ := EIO.bind_ok inventory
    exact (batch_ok checked).2
  · exact (client_page page).1

/-- The unary adapter decoded a replay for this invocation. Correlating
that reply with one server response needs separate transport evidence. -/
public def DecodedReplay (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : AddressResolver)
    (scope trigger submission candidate : ByteArray) (run : Run ByteArray ByteArray)
    (s t : World) : Prop :=
  call authority endpoint resolve scope (.register trigger submission candidate) s =
    .ok (.replayed, #[(trigger, run)]) t

private theorem validRegistration_ok_iff {trigger submission : ByteArray} {entry : Entry}
    {u : Unit} {s t : World} :
    validRegistration trigger submission entry s = .ok u t ↔
      entry.1 = trigger ∧ entry.2.request = submission ∧ s = t := by
  unfold validRegistration
  split <;> [simp_all [EIO.pure_ok_iff]; exact ⟨fun h => (EIO.throw_ok_absurd h).elim, fun h => by simp_all⟩]

private theorem ensure_iff_of_call {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : AddressResolver} {scope trigger submission candidate : ByteArray}
    {s t : World} {answer result : Registration ByteArray ByteArray}
    (called : call authority endpoint resolve scope (.register trigger submission candidate) s =
      .ok (entriesFor trigger answer) t) :
    (client authority endpoint resolve).ensure scope trigger submission candidate s = .ok result t ↔
      result = answer ∧ match answer with
        | .accepted run => run.request = submission ∧ run.binding = candidate
        | .replayed run => run.request = submission
        | _ => True := by
  unfold client; dsimp only; rw [EIO.bind_of_ok _ called]
  cases answer with
  | accepted run =>
    change (validRegistration trigger submission (trigger, run) >>= fun _ => if (run.binding == candidate) = true
      then pure (Registration.accepted run) else throw (IO.userError "fresh trigger registry reply changed the candidate binding") >>= fun _ =>
      pure (Registration.accepted run)) t = .ok result t ↔ _
    simp only [EIO.bind_ok_iff, validRegistration_ok_iff]
    constructor
    · rintro ⟨_, _, ⟨_, hreq, rfl⟩, h⟩; split at h
      · obtain ⟨rfl, _⟩ := EIO.pure_ok h; exact ⟨rfl, hreq, beq_iff_eq.mp ‹_›⟩
      · obtain ⟨_, _, ht, _⟩ := EIO.bind_ok h; exact (EIO.throw_ok_absurd ht).elim
    · rintro ⟨rfl, hreq, hbind⟩; exact ⟨(), t, ⟨trivial, hreq, rfl⟩, by simp [hbind, EIO.pure_eq]⟩
  | replayed run =>
    change (validRegistration trigger submission (trigger, run) >>= fun _ => pure (Registration.replayed run)) t = .ok result t ↔ _
    simp only [EIO.bind_ok_iff, validRegistration_ok_iff, EIO.pure_ok_iff]
    exact ⟨(fun ⟨_, _, ⟨_, hreq, rfl⟩, hr, _⟩ => ⟨hr.symm, hreq⟩), (fun ⟨hr, hreq⟩ => ⟨(), t, ⟨trivial, hreq, rfl⟩, hr.symm, rfl⟩)⟩
  | conflict => change (pure Registration.conflict : IO _) t = .ok result t ↔ _; simp only [EIO.pure_ok_iff, and_true]; exact eq_comm
  | exhausted => change (pure Registration.exhausted : IO _) t = .ok result t ↔ _; simp only [EIO.pure_ok_iff, and_true]; exact eq_comm

/-- The client returns the recovered run intact. Its candidate can differ
from the original binding. -/
public theorem client_replay {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : AddressResolver}
    {scope trigger submission candidate : ByteArray} {run : Run ByteArray ByteArray}
    {s t : World}
    (received : DecodedReplay authority endpoint resolve scope trigger submission candidate run s t)
    (same : run.request = submission) :
    (client authority endpoint resolve).ensure scope trigger submission candidate s = .ok (.replayed run) t :=
  (ensure_iff_of_call (answer := .replayed run) received).mpr ⟨rfl, same⟩

/-- No definitive response was obtained from the native adapter. -/
public def Unanswered (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : AddressResolver)
    (scope trigger submission candidate : ByteArray) (s : World)
    (e : IO.Error) (t : World) : Prop :=
  call authority endpoint resolve scope (.register trigger submission candidate) s = .error e t

/-- An interrupted call supplies no receipt. It need not have reached a listener. -/
public theorem client_uncertain {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : AddressResolver}
    {scope trigger submission candidate : ByteArray} {e : IO.Error}
    {s t : World}
    (failed : Unanswered authority endpoint resolve scope trigger submission candidate s e t) :
    (client authority endpoint resolve).ensure scope trigger submission candidate s = .error e t := by
  unfold client
  dsimp only
  exact EIO.bind_of_error _ failed

/-- The successful body actually consumed by this Register call, before
reply decoding or the client's submission and binding checks. -/
public def RegisterBody (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : AddressResolver) (scope trigger submission candidate body : ByteArray)
    (s t : World) : Prop :=
  receive authority endpoint resolve scope (.register trigger submission candidate) s = .ok body t

private theorem registration_call {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : AddressResolver}
    {scope trigger submission candidate body : ByteArray}
    {s t : World} {answer : Registration ByteArray ByteArray}
    (heard : RegisterBody authority endpoint resolve scope trigger submission candidate body s t)
    (decoded : DecodesRegistration authority scope trigger body answer) :
    call authority endpoint resolve scope (.register trigger submission candidate) s =
      .ok (entriesFor trigger answer) t := by
  unfold RegisterBody at heard; unfold DecodesRegistration at decoded; unfold call
  rw [EIO.bind_of_ok _ heard, decoded, IO.ofExcept_ok_eq, EIO.pure_eq]

/-- A successful client can reject malformed runs, but cannot substitute a
different registration for the one decoded from the body it consumed. -/
public theorem registration_of_client {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : AddressResolver}
    {scope trigger submission candidate body : ByteArray}
    {s t : World} {answer : Registration ByteArray ByteArray}
    (heard : RegisterBody authority endpoint resolve scope trigger submission candidate body s t)
    (decoded : DecodesRegistration authority scope trigger body answer)
    {result : Registration ByteArray ByteArray}
    (got : (client authority endpoint resolve).ensure scope trigger submission candidate s =
      .ok result t) : result = answer :=
  ((ensure_iff_of_call (registration_call heard decoded)).mp got).1

/-- A decoded result survives the remaining checks if successful runs
match the submission and fresh acceptances bind the offered candidate.
A replay is allowed to recover a different binding. -/
public theorem client_registration {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : AddressResolver}
    {scope trigger submission candidate body : ByteArray}
    {s t : World} {answer : Registration ByteArray ByteArray}
    (heard : RegisterBody authority endpoint resolve scope trigger submission candidate body s t)
    (decoded : DecodesRegistration authority scope trigger body answer)
    (valid : match answer with
      | .accepted run => run.request = submission ∧ run.binding = candidate
      | .replayed run => run.request = submission
      | _ => True) :
    (client authority endpoint resolve).ensure scope trigger submission candidate s = .ok answer t :=
  (ensure_iff_of_call (registration_call heard decoded)).mpr ⟨rfl, by cases answer <;> exact valid⟩

/-- Correlating the authority, scope and decoded result cannot distinguish
two triggers whose requests were refused in the same way. -/
public theorem refusal_omits_trigger (authority scope first second : ByteArray) :
    encodeRegistration authority scope first .conflict =
      encodeRegistration authority scope second .conflict ∧
    encodeRegistration authority scope first .exhausted =
      encodeRegistration authority scope second .exhausted := ⟨rfl, rfl⟩

end Hydra.Controller.JobsetRunRegistry.Grpc
