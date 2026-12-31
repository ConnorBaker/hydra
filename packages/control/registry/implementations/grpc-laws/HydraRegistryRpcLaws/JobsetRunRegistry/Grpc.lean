module

public import HydraRegistryRpc.JobsetRunRegistry.Grpc
public import HydraFoundationProof.WP
public import HydraRegistryApi.JobsetRunRegistry
public import HydraTransport.Grpc
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
public import HydraTransportLaws.Proto.Strict
public import Grpc.Health
import Std.Data.HashSet.Lemmas
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Routes
import all Grpc.Health
import all Grpc.Server

namespace Hydra.Controller.JobsetRunRegistry.Grpc

open Hydra.Transport.Grpc (AddressResolver oneRequest UnaryHandlerSpec)
open Hydra.Transport.Grpc.Routes (lookup Unique)
open Hydra.WP

/-- The registry executable registers the five application methods after health. -/
public def listener (authority : ByteArray) (registry : ByteRegistry) : _root_.Grpc.Server :=
  register (_root_.Grpc.Health.register _root_.Grpc.Server.empty) authority registry

/-- The buffered unary callback installed for a `JobsetRunRegistry` method. -/
public def methodCallback (authority : ByteArray) (registry : ByteRegistry) (method : Method) :
    _root_.Grpc.Stream.ClientStreamHandler :=
  oneRequest (handle authority registry method)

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

variable {authority bytes scope body : ByteArray} {registry : ByteRegistry}
  {m : Method} {q : Command m} {u v : World}

/-- Admission concerns the actual bytes, not their canonical re-encoding. -/
public def AdmittedCommand (authority bytes scope : ByteArray) (q : Command m) : Prop :=
  bytes.size ≤ maxRequestBytes ∧ authority.isEmpty = false ∧
    m.decode bytes = .ok (authority, scope, q)

/-- A Register occurrence is identified by its decoded arguments. -/
public def Admitted (authority bytes scope trigger submission candidate : ByteArray) : Prop :=
  AdmittedCommand authority bytes scope (.register trigger submission candidate)

public theorem Admitted.unique {trigger submission candidate s t r c : ByteArray}
    (h : Admitted authority bytes scope trigger submission candidate)
    (h' : Admitted authority bytes s t r c) :
    scope = s ∧ trigger = t ∧ submission = r ∧ candidate = c := by
  simpa using h.2.2.symm.trans h'.2.2

/-- The observable status distinguishes an uncertain port outcome from an
encoding refusal after a successful operation. -/
public def response (authority scope : ByteArray) (q : Command m) :
    Except IO.Error (Reply m) → ByteArray × _root_.Grpc.Status
  | .error _ => (ByteArray.empty, .unavailable "trigger registry operation could not be confirmed")
  | .ok value => match encodeAnswer authority scope q value with
    | .ok encoded => (encoded, .ok)
    | .error message => (ByteArray.empty, .resourceExhausted message)

/-- After admission the listener executes exactly one width-checked action.
Even a failure or post-action refusal returns that action's final world. -/
public theorem handle_admitted (admitted : AdmittedCommand authority bytes scope q) :
    handle authority registry m bytes = (do
      let outcome ← (execute registry scope q).toBaseIO
      return response authority scope q outcome) := by
  obtain ⟨size, named, decoded⟩ := admitted
  funext u
  simp only [handle, UnaryHandlerSpec.handler_eq, handleSpec, Option.any_some, Nat.not_lt.mpr size,
    decide_false, Bool.false_eq_true, ite_false, decoded, named, Bool.not_false, beq_self_eq_true,
    Bool.and_self, ite_true, Hydra.Transport.Grpc.checkedAction_eq,
    EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq]
  cases execute registry scope q u with
  | error => simp only [EIO.pure_eq]; rfl
  | ok value => cases h : encodeAnswer authority scope q value <;> simp only [response, h, EIO.pure_eq] <;> rfl

/-- An OK response is possible exactly when this command fits before
invocation and the complete answer fits after the port has succeeded. -/
public theorem callback_ok_iff (admitted : AdmittedCommand authority bytes scope q) :
    methodCallback authority registry m #[bytes] u = .ok (body, .ok) v ↔
      tooWide registry q = false ∧
      ∃ result, port registry scope q u = .ok result v ∧ encodeAnswer authority scope q result = .ok body := by
  obtain ⟨size, named, decoded⟩ := admitted
  rw [methodCallback, Hydra.Transport.Grpc.oneRequest_singleton, handle, UnaryHandlerSpec.handler_ok_iff rfl]
  cases h : tooWide registry q <;>
    simp [handleSpec, size, decoded, named, Hydra.Transport.Grpc.checkedAction_ok_iff, execute, h, EIO.throw_eq]

private theorem unique_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (key : Entry → α) (rows : Array Entry) :
    unique key rows = true ↔ (rows.toList.map key).Nodup := by
  unfold unique
  rw [← Array.foldlM_toList]
  suffices ∀ seen : Std.HashSet α, (rows.toList.foldlM (remember key) seen).isSome ↔
      (rows.toList.map key).Nodup ∧ ∀ k ∈ rows.toList.map key, k ∉ seen by
    simpa using this ∅
  induction rows.toList with
  | nil => simp
  | cons row rest ih =>
    intro seen
    rw [List.foldlM_cons, remember, List.map_cons, List.nodup_cons, List.forall_mem_cons]
    simp only [Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd, Std.HashSet.contains_iff_mem]
    split
    · rename_i old; simp [old]
    · simp only [Option.bind_eq_bind, Option.bind_some, ih, Std.HashSet.mem_insert]; grind

public theorem distinct_iff (rows : Array Entry) :
    distinct rows = true ↔
      (rows.toList.map Prod.fst).Nodup ∧ (rows.toList.map (·.2.attempt.invocation)).Nodup := by
  simp only [distinct, Bool.and_eq_true, unique_iff]

private theorem ordered_iff (after : UInt64) (rows : Array Entry) :
    ordered after rows ↔ (after :: rows.toList.map (·.2.attempt.invocation)).Pairwise (· < ·) := by
  unfold ordered; rw [← Array.foldlM_toList]
  induction rows.toList generalizing after with
  | nil => simp
  | cons row rest ih =>
    rw [List.foldlM_cons, List.map_cons, List.pairwise_cons]
    dsimp only
    split
    · rename_i less
      rw [Option.bind_eq_bind, Option.bind_some, ih]
      exact ⟨fun h => ⟨fun _ mem => (List.mem_cons.mp mem).elim (fun e => e ▸ less)
        (fun hr => UInt64.lt_trans less ((List.pairwise_cons.mp h).1 _ hr)), h⟩, And.right⟩
    · rename_i bad; simp [bad]

/-- Independent of wire tags and decoding: only a fresh allocation must
match the candidate. Inventory may reorder; a page must extend its cursor. -/
@[expose] public def Valid {m : Method} : Command m → Reply m → Prop
  | .register _ submission candidate, reply => match reply with
    | .accepted run => run.request = submission ∧ run.binding = candidate
    | .replayed run => run.request = submission
    | .conflict | .exhausted => True
  | .lookup _, _ | .latest, _ => True
  | .inventory, rows => (rows.toList.map Prod.fst).Nodup ∧ (rows.toList.map (·.2.attempt.invocation)).Nodup
  | .page after limit, rows => rows.size ≤ min limit maxPageSize ∧
      (after :: rows.toList.map (·.2.attempt.invocation)).Pairwise (· < ·) ∧ (rows.toList.map Prod.fst).Nodup

private theorem observed_iff (wire : Result × Array Entry) (rows : Array Entry) :
    observed wire = .ok rows ↔ wire = (.observed, rows) := by
  rcases wire with ⟨tag, entries⟩; cases tag <;> simp [observed]

private theorem point_iff (rows : Array Entry) (msg : String) (answer : Option Entry) :
    point rows msg = .ok answer ↔ rows = answer.toArray := by
  constructor
  · intro ok; unfold point at ok; split at ok
    · cases ok
      rcases Nat.eq_zero_or_pos rows.size with zero | pos
      · rw [Array.size_eq_zero_iff.mp zero]; rfl
      · obtain ⟨entry, rfl⟩ := Array.size_eq_one_iff.mp (show rows.size = 1 by omega); rfl
    · cases ok
  · rintro rfl; cases answer <;> rfl

private theorem single_iff (wire : Result × Array Entry) (answer : Option Entry) :
    single wire = .ok answer ↔ wire = (.observed, answer.toArray) := by
  simp only [single, Except.bind_ok_iff, observed_iff, point_iff, exists_eq_right]

/-- Both directions, including every wrong tag, cardinality or identity. -/
public theorem accept_ok_iff (q : Command m) (wire : Result × Array Entry) (answer : Reply m) :
    accept q wire = .ok answer ↔ wire = pack q answer ∧ Valid q answer := by
  delta pack Valid accept
  cases q with
  | register trigger submission candidate =>
    rcases wire with ⟨kind, rows⟩
    dsimp only; rw [Except.bind_ok_iff]
    simp only [point_iff]
    constructor
    · rintro ⟨entry, rfl, ok⟩; split at ok
      · simp only [Except.unless_throw_ok_iff, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨⟨eq, req⟩, bind, ok⟩ := ok; cases ok; subst trigger; exact ⟨rfl, req, bind⟩
      · simp only [Except.unless_throw_ok_iff, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨⟨eq, req⟩, ok⟩ := ok; cases ok; subst trigger; exact ⟨rfl, req⟩
      · cases ok; exact ⟨rfl, trivial⟩
      · cases ok; exact ⟨rfl, trivial⟩
      · cases ok
    · rintro ⟨eq, valid⟩; cases answer <;> cases eq
      · refine ⟨some (trigger, _), rfl, ?_⟩
        simp only [Except.unless_throw_ok_iff, Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨trivial, valid.1⟩, valid.2, rfl⟩
      · refine ⟨some (trigger, _), rfl, ?_⟩
        simp only [Except.unless_throw_ok_iff, Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨trivial, valid⟩, rfl⟩
      · exact ⟨none, rfl, rfl⟩
      · exact ⟨none, rfl, rfl⟩
  | lookup trigger =>
    simp only [Except.bind_ok_iff, single_iff, and_true]
    constructor
    · rintro ⟨_ | ⟨received, run⟩, rfl, ok⟩
      · cases ok; rfl
      · simp only [Except.unless_throw_ok_iff, beq_iff_eq] at ok
        obtain ⟨rfl, ok⟩ := ok; cases ok; rfl
    · rintro rfl; cases answer with
      | none => exact ⟨none, rfl, rfl⟩
      | some run => exact ⟨some (trigger, run), rfl, by simp; rfl⟩
  | latest => simp only [single_iff, and_true]
  | inventory =>
    simp only [Except.bind_ok_iff, observed_iff, Except.unless_throw_ok_iff, distinct_iff]
    exact ⟨fun ⟨_, h, valid, ok⟩ => by cases ok; exact ⟨h, valid⟩, fun ⟨h, valid⟩ => ⟨_, h, valid, rfl⟩⟩
  | page =>
    simp only [Except.bind_ok_iff, observed_iff, Except.unless_throw_ok_iff,
      ordered_iff, unique_iff]
    exact ⟨fun ⟨_, h, size, order, keys, ok⟩ => by cases ok; exact ⟨h, size, order, keys⟩,
      fun ⟨h, size, order, keys⟩ => ⟨_, h, size, order, keys, rfl⟩⟩

/-- Even an invalid receipt has a unique representation for a fixed command. -/
public theorem pack_injective (q : Command m) : Function.Injective (pack q) := by
  intro x y e; delta pack at e
  cases q with
  | register | lookup | latest => cases x <;> cases y <;> cases e <;> rfl
  | page | inventory => exact (Prod.mk.inj e).2

variable {endpoint : IO Endpoint} {resolve : AddressResolver} {s t : World}

/-- All five projections preserve the entire action, including transport
errors and the first diagnostic when the peer returns a malformed body. -/
public theorem port_client (q : Command m) :
    port (client authority endpoint resolve) scope q = call authority endpoint resolve scope q := by
  cases q <;> rfl

/-- No invented successes. A decoded envelope can fail validation, but
validation cannot change the receipt, rows, order or final IO world. -/
public theorem client_ok_iff (q : Command m) (answer : Reply m) :
    port (client authority endpoint resolve) scope q s = .ok answer t ↔
      (∃ body, receive authority endpoint resolve scope q s = .ok body t ∧
        decodeReply authority scope body = .ok (pack q answer)) ∧ Valid q answer := by
  rw [port_client, call, IO.bind_ofExcept_ok_iff]
  simp only [Except.bind_ok_iff, accept_ok_iff, ← and_assoc, exists_and_right, exists_eq_right]

/-- Refusals preserve either the exact transport error or the first wire or
validation diagnostic at the world where the body was received. -/
public theorem client_error_iff (q : Command m) (cause : IO.Error) :
    port (client authority endpoint resolve) scope q s = .error cause t ↔
      receive authority endpoint resolve scope q s = .error cause t ∨
      ∃ body msg, receive authority endpoint resolve scope q s = .ok body t ∧
        (decodeReply authority scope body >>= accept q) = .error msg ∧ IO.userError msg = cause := by
  rw [port_client, call, EIO.bind_error_iff]
  simp only [IO.ofExcept_error_iff]
  exact or_congr Iff.rfl ⟨fun ⟨b, _, received, msg, bad, eq, rfl⟩ => ⟨b, msg, received, bad, eq⟩,
    fun ⟨b, msg, received, bad, eq⟩ => ⟨b, _, received, msg, bad, eq, rfl⟩⟩

/-- Only Page changes its arguments between the caller and provider. -/
@[expose] public def effective {m : Method} : Command m → Command m
  | .page after limit => .page after (min limit maxPageSize)
  | q => q

/-- The actual caller and listener must be paired independently. Require
codec agreement only for this occurrence's successful answer. Register can
admit noncanonical bytes; reads use the encoded query. -/
public structure Exchange (authority scope : ByteArray) (q : Command m) (registry : ByteRegistry)
    (endpoint : IO Endpoint) (resolve : AddressResolver) (u v s t : World)
    (bytes : ByteArray := encodeCommand authority scope q) : Prop where
  /-- The listener decodes the effective command, not the uncapped Page. -/
  admitted : AdmittedCommand authority bytes scope (effective q)
  /-- The same invocation supplied this receive. Only its own answer needs
  to round-trip; a Page body on its own does not identify the query. -/
  transferred : ∃ body,
    methodCallback authority registry m #[bytes] u = .ok (body, .ok) v ∧
    receive authority endpoint resolve scope q s = .ok body t ∧
    ∀ value, port registry scope (effective q) u = .ok value v →
      encodeAnswer authority scope (effective q) value = .ok body →
      decodeReply authority scope body = .ok (pack q value)

/-- Keep both occurrences, their shared body and its interpretation. The
client outcome includes rejection by its final validation checks. -/
public theorem Exchange.transfer (exchange : Exchange authority scope q registry endpoint resolve u v s t bytes) :
    ∃ value body, port registry scope (effective q) u = .ok value v ∧
      encodeAnswer authority scope (effective q) value = .ok body ∧
      receive authority endpoint resolve scope q s = .ok body t ∧
      decodeReply authority scope body = .ok (pack q value) ∧
      port (client authority endpoint resolve) scope q s = IO.ofExcept (accept q (pack q value)) t := by
  obtain ⟨b, sent, received, codec⟩ := exchange.transferred
  obtain ⟨_, value, ran, encoded⟩ := (callback_ok_iff exchange.admitted).mp sent
  have decoded := codec value ran encoded
  refine ⟨value, b, ran, encoded, received, decoded, ?_⟩
  rw [port_client, call, EIO.bind_of_ok _ received, decoded]; rfl

/-- Success can neither substitute another answer nor lose the provider's
world, even when the receive's final world was not specified by the caller. -/
public theorem Exchange.provider {answer : Reply m} {finish : World}
    (exchange : Exchange authority scope q registry endpoint resolve u v s t bytes)
    (got : port (client authority endpoint resolve) scope q s = .ok answer finish) :
    port registry scope (effective q) u = .ok answer v := by
  obtain ⟨value, _, ran, _, _, _, client⟩ := exchange.transfer
  rw [client, IO.ofExcept_ok_iff, accept_ok_iff] at got
  exact pack_injective q got.1.1 ▸ ran

/-- To force success, validate just this provider's answer. -/
public theorem Exchange.client (exchange : Exchange authority scope q registry endpoint resolve u v s t bytes)
    (valid : ∀ value, port registry scope (effective q) u = .ok value v → Valid q value) :
    ∃ value, port registry scope (effective q) u = .ok value v ∧
      port (client authority endpoint resolve) scope q s = .ok value t := by
  obtain ⟨value, _, ran, _, _, _, client⟩ := exchange.transfer
  exact ⟨value, ran, client.trans (IO.ofExcept_ok_iff.mpr ⟨(accept_ok_iff ..).mpr ⟨rfl, valid _ ran⟩, rfl⟩)⟩

/-- Page order suffices for invocation uniqueness. The successful read
uses exactly the decoded rows, without sorting or truncating them. -/
public theorem client_page {after : UInt64} {limit : Nat} {rows : Array Entry}
    (returned : (client authority endpoint resolve).page scope after limit s = .ok rows t) :
    distinct rows = true ∧ rows.size ≤ min limit maxPageSize ∧
    ∃ body, receive authority endpoint resolve scope (.page after limit) s = .ok body t ∧
      ∀ found, decodeReply authority scope body = .ok (.observed, found) ↔ rows = found := by
  obtain ⟨⟨b, heard, decoded⟩, size, order, keys⟩ := (client_ok_iff (.page after limit) rows).mp returned
  exact ⟨(distinct_iff _).mpr ⟨keys, order.tail.imp UInt64.ne_of_lt⟩, size,
    b, heard, fun found => by
      rw [decoded]; exact ⟨fun e => (Prod.mk.inj (Except.ok.inj e)).2, fun e => e ▸ rfl⟩⟩

end Hydra.Controller.JobsetRunRegistry.Grpc
