module

public import HydraRegistryRpc.JobsetRunRegistry.Grpc
import HydraFoundationProof.WP
public import HydraRegistryApi.JobsetRunRegistry
public import HydraTransport.Grpc
import Proto
import Std.Data.HashSet.Lemmas
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraTransport.Grpc

namespace Hydra.Controller.JobsetRunRegistry.Grpc

open Proto.Wire (Field WireType)

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Hydra.WP.World} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_refl {ε α : Type} (a : α) (s : Hydra.WP.World) :
    (Pure.pure a : EIO ε α) s = .ok a s :=
  Hydra.WP.Triple.ok_of (by vcgen)

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem eio_throw_ne_ok {ε α : Type} {e : ε} {a : α} {s t : Hydra.WP.World}
    (h : (throw e : EIO ε α) s = .ok a t) : False := by
  apply Hydra.WP.Triple.of_ok h
  vcgen

private theorem io_ofExcept_ok_refl {α : Type} (a : α) (s : Hydra.WP.World) :
    IO.ofExcept (.ok a : Except String α) s = .ok a s := by
  apply Hydra.WP.Triple.ok_of
  vcgen
  all_goals grind

private theorem io_ofExcept_error_ne_ok {α : Type} {e : String} {a : α} {s t : Hydra.WP.World}
    (h : IO.ofExcept (.error e : Except String α) s = .ok a t) : False := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem io_ofExcept_ok {α : Type} {x : Except String α} {a : α} {s t : Hydra.WP.World}
    (h : IO.ofExcept x s = .ok a t) : x = .ok a ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem eio_toBaseIO_bind {ε α β : Type} (x : EIO ε α) (k : Except ε α → IO β)
    (u : ST.Internal.Void IO.RealWorld) :
    (liftM (m := BaseIO) x.toBaseIO >>= k) u =
      match x u with
      | .ok a w => k (.ok a) w
      | .error e w => k (.error e) w := by
  have hlift : ∀ {γ : Type} (b : BaseIO γ) (s : Hydra.WP.World),
      (liftM (m := BaseIO) b : IO γ) s = .ok (b s).val (b s).state := by
    intro γ b s
    apply Hydra.WP.Triple.ok_of
    vcgen
    all_goals (cases hbs : b s; simp_all)
  rw [Hydra.WP.EIO.bind_of_ok k (hlift x.toBaseIO u)]
  cases hx : x u with
  | ok a w => rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr hx]
  | error e w => rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr hx]

end

/-- The actual size, decoding and authority checks for a Register request.
Identities here are bytes at the port, after wire decoding. -/
public def Admitted (authority bytes scope trigger submission candidate : ByteArray) : Prop :=
  bytes.size ≤ maxRequestBytes ∧ authority.isEmpty = false ∧
    Method.register.decode bytes = .ok (authority, scope, .register trigger submission candidate)

/-- The admitted native method performs exactly the requested port call.
Capture its result before the wire response is considered. -/
public theorem registerHandler_eq (authority bytes scope trigger submission candidate : ByteArray)
    (registry : ByteRegistry) (h : Admitted authority bytes scope trigger submission candidate) :
    registerHandler authority registry bytes = (do
      let answer ← (registry.ensure scope trigger submission candidate).toBaseIO
      return registrationResponse authority scope trigger answer) := by
  obtain ⟨size, named, decoded⟩ := h
  simp only [registerHandler, handle, Nat.not_lt.mpr size, ite_false, decoded, named, beq_self_eq_true,
    Bool.not_false, Bool.and_self, ite_true]
  funext s
  unfold execute
  simp only [eio_toBaseIO_bind]
  cases result : registry.ensure scope trigger submission candidate s with
  | error e t =>
    rw [Hydra.WP.EIO.bind_of_error _ result]
    dsimp only
    simp only [registrationResponse, eio_pure_refl]
  | ok answer t =>
    rw [Hydra.WP.EIO.bind_of_ok _ result]
    cases answer <;> dsimp only <;>
      simp only [eio_pure_refl, registrationResponse, encodeRegistration]
    all_goals split <;> simp_all only [eio_pure_refl]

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

private theorem batch_ok {found rows : Array Entry}
    {s t : ST.Internal.Void IO.RealWorld} (ok : checkBatch found s = .ok rows t) :
    found = rows ∧ distinct rows = true := by
  unfold checkBatch at ok
  split at ok
  · obtain ⟨ho, _⟩ := eio_pure_ok ok
    cases ho
    exact ⟨rfl, by assumption⟩
  · obtain ⟨_, _, ht, _⟩ := io_bind_ok.mp ok
    exact False.elim (eio_throw_ne_ok ht)

/-- The body read by this page call, before decoding the scoped reply. -/
public def PageBody (authority : ByteArray) (endpoint : IO Endpoint) (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope : ByteArray) (after : UInt64) (limit : Nat) (start : ST.Internal.Void IO.RealWorld)
    (body : ByteArray) : Prop :=
  ∃ finish, receive authority endpoint resolve scope (.page after limit) start = .ok body finish

/-- The client sends the capped limit. Different requested limits can
therefore give exactly the same body at the same initial IO state. -/
public theorem pageBody_cap (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : Hydra.Transport.Grpc.AddressResolver) (scope : ByteArray) (after : UInt64) (limit : Nat)
    (start : ST.Internal.Void IO.RealWorld) (body : ByteArray) :
    PageBody authority endpoint resolve scope after limit start body ↔
      PageBody authority endpoint resolve scope after (min limit maxPageSize) start body := by
  simp only [PageBody, receive, encodeCommand, Command.method, Nat.min_assoc, Nat.min_self]
  rfl

/-- A scoped read reply carries rows but no page cursor or requested limit. -/
public def ObservedRows (authority scope body : ByteArray) (rows : Array (ByteArray × Run ByteArray ByteArray)) : Prop :=
  decodeReply authority scope body = .ok (.observed, rows)

/-- The returned page contains exactly the rows decoded from this call's
body. The admission checks can reject a page but cannot change its rows. -/
public theorem client_page {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver} {scope : ByteArray}
    {after : UInt64} {limit : Nat} {rows : Array (ByteArray × Run ByteArray ByteArray)}
    {s t : ST.Internal.Void IO.RealWorld}
    (returned : (client authority endpoint resolve).page scope after limit s = .ok rows t) :
    distinct rows = true ∧ rows.size ≤ min limit maxPageSize ∧
    ∃ body, PageBody authority endpoint resolve scope after limit s body ∧
      ∀ found, ObservedRows authority scope body found ↔ rows = found := by
  unfold client at returned
  dsimp only at returned
  obtain ⟨entries, _, read, rest⟩ := io_bind_ok.mp returned
  have checked : entries = rows ∧ distinct rows = true ∧ entries.size ≤ min limit maxPageSize := by
    split at rest
    · obtain ⟨_, _, _, checked⟩ := io_bind_ok.mp rest
      exact ⟨(batch_ok checked).1, (batch_ok checked).2, by assumption⟩
    · obtain ⟨_, _, impossible, _⟩ := io_bind_ok.mp rest
      exact False.elim (eio_throw_ne_ok impossible)
  obtain ⟨rfl, unique, size⟩ := checked
  unfold observed at read
  obtain ⟨⟨result, found⟩, _, called, observed⟩ := io_bind_ok.mp read
  cases result with
  | observed =>
    dsimp only at observed
    obtain ⟨ho, rfl⟩ := eio_pure_ok observed
    cases ho
    unfold call at called
    obtain ⟨body, finish, received, decoded⟩ := io_bind_ok.mp called
    refine ⟨unique, size, body, ⟨finish, received⟩, ?_⟩
    cases h : decodeReply authority scope body with
    | error =>
      rw [h] at decoded
      exact False.elim (io_ofExcept_error_ne_ok decoded)
    | ok pair =>
      rw [h] at decoded
      obtain ⟨hd, _⟩ := io_ofExcept_ok decoded
      cases hd.symm
      simp [ObservedRows, h]
  | _ =>
    dsimp only at observed
    exact False.elim (eio_throw_ne_ok observed)

/-- The two multi-row reads reject repetition before returning any rows.
The provider must still establish completeness for the requested snapshot. -/
public theorem client_distinct {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver} {scope : ByteArray}
    {rows : Array (ByteArray × Run ByteArray ByteArray)}
    {s t : ST.Internal.Void IO.RealWorld}
    (returned : (client authority endpoint resolve).inventory scope s = .ok rows t ∨
      ∃ after limit, (client authority endpoint resolve).page scope after limit s = .ok rows t) :
    distinct rows = true := by
  rcases returned with inventory | ⟨after, limit, page⟩
  · unfold client at inventory
    obtain ⟨_, _, _, checked⟩ := io_bind_ok.mp inventory
    exact (batch_ok checked).2
  · exact (client_page page).1

/-- The unary adapter decoded a replay for this invocation. Correlating
that reply with one server response needs separate transport evidence. -/
public def DecodedReplay (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope trigger submission candidate : ByteArray) (run : Run ByteArray ByteArray)
    (s t : ST.Internal.Void IO.RealWorld) : Prop :=
  call authority endpoint resolve scope (.register trigger submission candidate) s =
    .ok (.replayed, #[(trigger, run)]) t

/-- The client returns the recovered run intact. Its candidate can differ
from the original binding. -/
public theorem client_replay {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {scope trigger submission candidate : ByteArray} {run : Run ByteArray ByteArray}
    {s t : ST.Internal.Void IO.RealWorld}
    (received : DecodedReplay authority endpoint resolve scope trigger submission candidate run s t)
    (same : run.request = submission) :
    (client authority endpoint resolve).ensure scope trigger submission candidate s = .ok (.replayed run) t := by
  unfold DecodedReplay at received
  unfold client
  dsimp only
  rw [Hydra.WP.EIO.bind_of_ok _ received]
  change (validRegistration trigger submission (trigger, run) >>= fun _ =>
    pure (Registration.replayed run)) t = _
  simp [validRegistration, same]
  exact eio_pure_refl _ _

/-- No definitive response was obtained from the native adapter. -/
public def Unanswered (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : Hydra.Transport.Grpc.AddressResolver)
    (scope trigger submission candidate : ByteArray) (s : ST.Internal.Void IO.RealWorld)
    (e : IO.Error) (t : ST.Internal.Void IO.RealWorld) : Prop :=
  call authority endpoint resolve scope (.register trigger submission candidate) s = .error e t

/-- An interrupted call supplies no receipt. It need not have reached a listener. -/
public theorem client_uncertain {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {scope trigger submission candidate : ByteArray} {e : IO.Error}
    {s t : ST.Internal.Void IO.RealWorld}
    (failed : Unanswered authority endpoint resolve scope trigger submission candidate s e t) :
    (client authority endpoint resolve).ensure scope trigger submission candidate s = .error e t := by
  unfold client
  dsimp only
  exact Hydra.WP.EIO.bind_of_error _ failed

/-- The successful body actually consumed by this Register call, before
reply decoding or the client's submission and binding checks. -/
public def RegisterBody (authority : ByteArray) (endpoint : IO Endpoint)
    (resolve : Hydra.Transport.Grpc.AddressResolver) (scope trigger submission candidate body : ByteArray)
    (s t : ST.Internal.Void IO.RealWorld) : Prop :=
  receive authority endpoint resolve scope (.register trigger submission candidate) s = .ok body t

private theorem registration_call {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {scope trigger submission candidate body : ByteArray}
    {s t : ST.Internal.Void IO.RealWorld} {answer : Registration ByteArray ByteArray}
    (heard : RegisterBody authority endpoint resolve scope trigger submission candidate body s t)
    (decoded : DecodesRegistration authority scope trigger body answer) :
    call authority endpoint resolve scope (.register trigger submission candidate) s =
      .ok (entriesFor trigger answer) t := by
  unfold RegisterBody at heard
  unfold DecodesRegistration at decoded
  unfold call
  rw [Hydra.WP.EIO.bind_of_ok _ heard]
  rw [decoded]
  exact io_ofExcept_ok_refl _ _

/-- A successful client can reject malformed runs, but cannot substitute a
different registration for the one decoded from the body it consumed. -/
public theorem registration_of_client {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {scope trigger submission candidate body : ByteArray}
    {s t : ST.Internal.Void IO.RealWorld} {answer : Registration ByteArray ByteArray}
    (heard : RegisterBody authority endpoint resolve scope trigger submission candidate body s t)
    (decoded : DecodesRegistration authority scope trigger body answer)
    {result : Registration ByteArray ByteArray}
    (got : (client authority endpoint resolve).ensure scope trigger submission candidate s =
      .ok result t) : result = answer := by
  unfold client at got
  dsimp only at got
  rw [Hydra.WP.EIO.bind_of_ok _ (registration_call heard decoded)] at got
  cases answer with
  | accepted run =>
    change (do
      validRegistration trigger submission (trigger, run)
      unless run.binding == candidate do
        throw (IO.userError "fresh trigger registry reply changed the candidate binding")
      pure (Registration.accepted run)) t = _ at got
    obtain ⟨_, _, _, checked⟩ := io_bind_ok.mp got
    split at checked
    · obtain ⟨hc, _⟩ := eio_pure_ok checked
      exact hc.symm
    · obtain ⟨_, _, ht, _⟩ := io_bind_ok.mp checked
      exact False.elim (eio_throw_ne_ok ht)
  | replayed run =>
    change (validRegistration trigger submission (trigger, run) >>= fun _ =>
      pure (Registration.replayed run)) t = _ at got
    obtain ⟨_, _, _, returned⟩ := io_bind_ok.mp got
    obtain ⟨hr, _⟩ := eio_pure_ok returned
    exact hr.symm
  | conflict | exhausted =>
    obtain ⟨hg, _⟩ := eio_pure_ok got
    exact hg.symm

/-- A decoded result survives the remaining checks if successful runs
match the submission and fresh acceptances bind the offered candidate.
A replay is allowed to recover a different binding. -/
public theorem client_registration {authority : ByteArray} {endpoint : IO Endpoint}
    {resolve : Hydra.Transport.Grpc.AddressResolver}
    {scope trigger submission candidate body : ByteArray}
    {s t : ST.Internal.Void IO.RealWorld} {answer : Registration ByteArray ByteArray}
    (heard : RegisterBody authority endpoint resolve scope trigger submission candidate body s t)
    (decoded : DecodesRegistration authority scope trigger body answer)
    (valid : match answer with
      | .accepted run => run.request = submission ∧ run.binding = candidate
      | .replayed run => run.request = submission
      | _ => True) :
    (client authority endpoint resolve).ensure scope trigger submission candidate s = .ok answer t := by
  have called := registration_call heard decoded
  unfold client
  dsimp only
  rw [Hydra.WP.EIO.bind_of_ok _ called]
  cases answer with
  | accepted run =>
    obtain ⟨request, binding⟩ := valid
    change (do
      validRegistration trigger submission (trigger, run)
      unless run.binding == candidate do
        throw (IO.userError "fresh trigger registry reply changed the candidate binding")
      pure (Registration.accepted run)) t = _
    simp [validRegistration, request, binding]
    exact eio_pure_refl _ _
  | replayed run =>
    change run.request = submission at valid
    change (validRegistration trigger submission (trigger, run) >>= fun _ =>
      pure (Registration.replayed run)) t = _
    simp [validRegistration, valid]
    exact eio_pure_refl _ _
  | conflict | exhausted => exact eio_pure_refl _ _

/-- Correlating the authority, scope and decoded result cannot distinguish
two triggers whose requests were refused in the same way. -/
public theorem refusal_omits_trigger (authority scope first second : ByteArray) :
    encodeRegistration authority scope first .conflict =
      encodeRegistration authority scope second .conflict ∧
    encodeRegistration authority scope first .exhausted =
      encodeRegistration authority scope second .exhausted := ⟨rfl, rfl⟩

end Hydra.Controller.JobsetRunRegistry.Grpc
