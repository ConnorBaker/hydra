import Batteries.Tactic.OpenPrivate
import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
import HydraFoundation.EST

/-! A successful loopback attachment fixes the identity for each retry. -/

namespace Hydra.Controller.JobsetRunRegistry.ColocatedSQLite

open private across Listener.endpoint in Route.open

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Result" => EST.Out IO.Error IO.RealWorld

/-- The route attempts listener slots in cyclic order, starting at a single
read of the shared preference. IO errors allow a retry of the same operation.
Every definitive response ends the search, including a typed refusal. -/
inductive Attempts {α : Type} (clients : Array Grpc.ByteRegistry) (preferred : IO.Ref Nat)
    (invoke : Grpc.ByteRegistry → IO α) (start : Nat) :
    List Nat → IO.Error → Token → Result α → Prop where
  | exhausted {err s} : Attempts clients preferred invoke start [] err s (.error err s)
  | retry {offset rest err s t cause client result}
      (slot : clients[(start + offset) % clients.size]? = some client)
      (lost : invoke client s = .error cause t)
      (next : Attempts clients preferred invoke start rest cause t result) :
      Attempts clients preferred invoke start (offset :: rest) err s result
  | answered {offset rest err s t value client}
      (slot : clients[(start + offset) % clients.size]? = some client)
      (answer : invoke client s = .ok value t) :
      Attempts clients preferred invoke start (offset :: rest) err s
        (.ok value ((preferred.set ((start + offset) % clients.size) : BaseIO Unit) t).state)

/-- Each operation reads its own preferred slot. Distinct slots may name
the same listener. An error leaves delivery and commit uncertain. -/
def Routed {α : Type} (clients : Array Grpc.ByteRegistry) (preferred : IO.Ref Nat)
    (invoke : Grpc.ByteRegistry → IO α) (s : Token) (out : Result α) : Prop :=
  let p := (preferred.get : BaseIO Nat) s
  Attempts clients preferred invoke p.val (List.range clients.size)
    (IO.userError "no attached trigger registry listener is configured") p.state out

private theorem across_routed {α : Type} (clients : Array Grpc.ByteRegistry)
    (preferred : IO.Ref Nat) (invoke : Grpc.ByteRegistry → IO α)
    (s : Token) :
    Routed clients preferred invoke s (across clients preferred invoke s) := by
  let p := (preferred.get : BaseIO Nat) s
  have read (f : Nat → IO α) : ((preferred.get : IO Nat) >>= f) s = f p.val p.state := rfl
  unfold Routed across
  rw [read]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range_eq_range']
  by_cases nonempty : 0 < clients.size
  case neg =>
    rw [Nat.eq_zero_of_not_pos nonempty]
    exact .exhausted
  generalize List.range' 0 clients.size = offsets
  generalize IO.userError "no attached trigger registry listener is configured" = initial
  generalize p.state = u
  induction offsets generalizing initial u with
  | nil =>
    rw [List.forIn_nil]
    exact .exhausted
  | cons i tail ih =>
    rw [List.forIn_cons]
    have bound := Nat.mod_lt (p.val + i) nonempty
    have slot := Array.getElem?_eq_getElem (xs := clients) bound
    rw [slot]
    dsimp only
    have lifted {β} (k : Except IO.Error α → IO β) (client : Grpc.ByteRegistry) :
        (liftM (invoke client).toBaseIO >>= k) u =
        match invoke client u with
        | .ok value t => k (.ok value) t
        | .error err t => k (.error err) t := by
      change k ((invoke client).toBaseIO u).val ((invoke client).toBaseIO u).state = _
      unfold EIO.toBaseIO
      cases invoke client u <;> rfl
    have bind_assoc {β γ δ} (x : IO β) (f : β → IO γ) (g : γ → IO δ) :
        ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
      funext z
      change EST.bind (EST.bind x f) g z = EST.bind x (fun a => EST.bind (f a) g) z
      unfold EST.bind
      cases x z <;> rfl
    rw [bind_assoc, bind_assoc, lifted]
    cases attempt : invoke clients[(p.val + i) % clients.size] u with
    | error e t => exact .retry slot attempt (ih e t)
    | ok value t => exact .answered slot attempt

variable {α : Type} {cs : Array Grpc.ByteRegistry} {p : IO.Ref Nat} {op : Grpc.ByteRegistry → IO α}
  {i : Nat} {xs : List Nat} {e : IO.Error} {s : Token} {z w : Result α}

/-- The same attempts from the same IO input explain only one result. -/
theorem Attempts.deterministic (left : Attempts cs p op i xs e s z)
    (right : Attempts cs p op i xs e s w) : z = w := by
  induction left generalizing w with
  | exhausted => cases right; rfl
  | retry first lost _ ih =>
    cases right with
    | retry second lost' rest =>
      cases Option.some.inj (first.symm.trans second)
      cases lost.symm.trans lost'
      exact ih rest
    | answered second ok =>
      cases Option.some.inj (first.symm.trans second)
      cases lost.symm.trans ok
  | answered first ok =>
    cases right with
    | retry second lost _ =>
      cases Option.some.inj (first.symm.trans second)
      cases ok.symm.trans lost
    | answered second ok' =>
      cases Option.some.inj (first.symm.trans second)
      cases ok.symm.trans ok'
      rfl

private theorem across_iff {α : Type} {clients : Array Grpc.ByteRegistry} {preferred : IO.Ref Nat}
    {invoke : Grpc.ByteRegistry → IO α} {s : Token} {out : Result α} :
    across clients preferred invoke s = out ↔ Routed clients preferred invoke s out :=
  ⟨fun eq => eq ▸ across_routed clients preferred invoke s,
    fun h => Attempts.deterministic (across_routed clients preferred invoke s) h⟩

/-- Every configured endpoint receives the same attachment identity. -/
def native (history : History) (endpoints : Array Grpc.Endpoint) : Array Grpc.ByteRegistry :=
  endpoints.map fun endpoint => Grpc.client history.authority (pure endpoint)

/-- What a successful open establishes for future registration, lookup and page
operations. The startup probe may already have changed the preference. -/
structure Attached (route : Route) (history : History) (registry : Grpc.ByteRegistry)
    (s t : Token) (endpoints : Array Grpc.Endpoint) (preferred : IO.Ref Nat) : Prop where
  configured : route.listeners.isEmpty = false
  named : route.authority.toUTF8 = history.attachment.authority
  prepared : ∃ u v reply, route.listeners.mapM Listener.endpoint s = .ok endpoints u ∧
    (liftM (IO.mkRef 0) : IO (IO.Ref Nat)) u = .ok preferred v ∧
    Routed (native history endpoints) preferred
      (fun client => client.lookup ByteArray.empty ByteArray.empty) v (.ok reply t)
  ensure : ∀ scope trigger request candidate start out,
    registry.ensure scope trigger request candidate start = out ↔
      Routed (native history endpoints) preferred
        (fun client => client.ensure scope trigger request candidate) start out
  lookup : ∀ scope trigger start out,
    registry.lookup scope trigger start = out ↔
      Routed (native history endpoints) preferred
        (fun client => client.lookup scope trigger) start out
  page : ∀ scope after limit start out,
    registry.page scope after limit start = out ↔
      Routed (native history endpoints) preferred
        (fun client => client.page scope after limit) start out

/-- Opening the route successfully requires a routed startup lookup. -/
theorem Route.opened {route : Route} {history : History} {registry : Grpc.ByteRegistry} {s t : Token}
    (opened : route.open history s = .ok registry t) :
    ∃ endpoints preferred, Attached route history registry s t endpoints preferred := by
  unfold Route.open at opened
  split at opened
  case isFalse => cases opened
  rename_i configured
  split at opened
  case isFalse => cases opened
  rename_i named
  obtain ⟨endpoints, u, prepared, more⟩ := Hydra.EST.bind_ok.mp opened
  obtain ⟨preferred, v, created, next⟩ := Hydra.EST.bind_ok.mp more
  obtain ⟨_, _, probe, finish⟩ := Hydra.EST.bind_ok.mp next
  cases finish
  obtain ⟨reply, _, called, done⟩ := Hydra.EST.bind_ok.mp probe
  cases done
  exact ⟨endpoints, preferred, by simpa using configured, by simpa using named,
    ⟨u, v, reply, prepared, created, across_iff.mp called⟩,
    fun _ _ _ _ _ _ => across_iff, fun _ _ _ _ => across_iff, fun _ _ _ _ _ => across_iff⟩

/-- A successful traversal ends at a configured slot. Preserve both
client call boundaries and the subsequent write of the preference. -/
theorem Attempts.selected {α : Type} {clients : Array Grpc.ByteRegistry} {preferred : IO.Ref Nat}
    {invoke : Grpc.ByteRegistry → IO α} {i : Nat} {offsets : List Nat} {cause : IO.Error}
    {s t : Token} {value : α} (attempts : Attempts clients preferred invoke i offsets cause s (.ok value t)) :
    ∃ index client a b, clients[index]? = some client ∧ invoke client a = .ok value b ∧
      ((preferred.set index : BaseIO Unit) b).state = t := by
  generalize eq : EST.Out.ok value t = result at attempts
  induction attempts with
  | exhausted => cases eq
  | retry _ _ _ ih => exact ih eq
  | answered slot answer =>
    cases eq
    exact ⟨_, _, _, _, slot, answer, rfl⟩

/-- Even an empty page came from a native client at a configured
slot using the original attachment and the caller's exact cursor.
The slot need not be the one that answered the startup probe. -/
theorem Attached.selected_page {route : Route} {history : History} {registry : Grpc.ByteRegistry}
    {s t a b : Token} {endpoints : Array Grpc.Endpoint} {preferred : IO.Ref Nat}
    {scope : ByteArray} {after : UInt64} {limit : Nat} {rows : Array (ByteArray × Run ByteArray ByteArray)}
    (attached : Attached route history registry s t endpoints preferred)
    (returned : registry.page scope after limit a = .ok rows b) :
    ∃ index endpoint u v, endpoints[index]? = some endpoint ∧
      (Grpc.client history.authority (pure endpoint)).page scope after limit u = .ok rows v ∧
      ((preferred.set index : BaseIO Unit) v).state = b := by
  have routed := (attached.page scope after limit a _).mp returned
  obtain ⟨index, client, u, v, slot, called, final⟩ := Attempts.selected routed
  rw [native, Array.getElem?_map, Option.map_eq_some_iff] at slot
  obtain ⟨ep, found, rfl⟩ := slot
  exact ⟨index, ep, u, v, found, called, final⟩

end Hydra.Controller.JobsetRunRegistry.ColocatedSQLite
