import HydraRegistryRpc.JobsetRunRegistry.Grpc
import HydraRegistrySql.SQLiteJobsetRunRegistry
import HydraFoundation.EST
import Lean.Data.Json

/-! Attach native trigger listeners to the exact SQLite history used by the
gateway's direct ports. This mode assumes the same local filesystem namespace
and a protected database path shared by the listeners and gateway. -/

namespace Hydra.Controller.JobsetRunRegistry.ColocatedSQLite

open Lean
open Hydra.Controller.SQLiteJobsetRunRegistry (Attachment)

/-- The same protected registry can be served by more than one local listener. -/
structure Listener where
  host : Option String := none
  port : Nat
  timeoutMs : Option Nat := none
  deriving FromJson

/-- Select physical listeners for one stable logical registry. -/
structure Route where
  authority : String
  listeners : Array Listener
  deriving FromJson

/-- Attached listeners and the gateway share this local filesystem. -/
def localAddress (host : String) : Bool :=
  host == "127.0.0.1" || host == "localhost"

private def Listener.endpoint (listener : Listener) : IO Grpc.Endpoint := do
  let host := listener.host.getD "127.0.0.1"
  let timeout := listener.timeoutMs.getD 1000
  unless localAddress host && 0 < listener.port && listener.port < UInt16.size && timeout > 0 do
    throw (IO.userError "attached trigger listeners require a loopback address, valid port, and positive deadline")
  return ⟨"127.0.0.1", listener.port.toUInt16, timeout⟩

private def wireName (attachment : Attachment) : ByteArray :=
  (toJson (
    "hydra.sqlite.trigger-attachment.v1", attachment.database.toString,
    attachment.authority.data.map UInt8.toNat, attachment.identity.data.map UInt8.toNat
  )).compress.toUTF8

/-- A local registry handle and its exact native listener binding. -/
structure History where
  registry : Grpc.ByteRegistry
  attachment : Attachment

/-- The opaque authority bytes used by the native adapter. -/
def History.authority (history : History) : ByteArray :=
  wireName history.attachment

/-- Bind the same logical name and canonical path on both sides. An opaque
correlation token remains stable when either listener process restarts. -/
def openRegistry (sqlite database : System.FilePath) (authority : String) :
    IO History := do
  unless !authority.trimAscii.isEmpty && authority.utf8ByteSize ≤ 1024 do
    throw (IO.userError "expected a nonempty logical trigger registry authority of at most 1024 UTF-8 bytes")
  let (registry, attachment) ← SQLiteJobsetRunRegistry.openAttachedRegistry sqlite database authority.toUTF8
  return ⟨registry, attachment⟩

private def across (clients : Array Grpc.ByteRegistry) (preferred : IO.Ref Nat)
    (invoke : Grpc.ByteRegistry → IO α) : IO α := do
  let start ← preferred.get
  let mut failure := IO.userError "no attached trigger registry listener is configured"
  for offset in [:clients.size] do
    let index := (start + offset) % clients.size
    let some client := clients[index]? | throw failure
    match ← (invoke client).toBaseIO with
    | .ok result =>
      preferred.set index
      return result
    | .error cause => failure := cause
  throw failure

/-- Use only listeners that can observe the gateway's own registry binding.
A failure supplies no local fallback. Another listener can retry the exact
operation under the same binding and its original durable identity. -/
def Route.open (route : Route) (history : History) : IO Grpc.ByteRegistry := do
  unless !route.listeners.isEmpty do throw (IO.userError "configure at least one attached trigger listener")
  unless route.authority.toUTF8 == history.attachment.authority do
    throw (IO.userError "the trigger listener route names a different local registry authority")
  let endpoints ← route.listeners.mapM Listener.endpoint
  let clients := endpoints.map fun endpoint => Grpc.client history.authority (pure endpoint)
  let preferred ← IO.mkRef 0
  let call := fun {α : Type} (invoke : Grpc.ByteRegistry → IO α) => across clients preferred invoke
  let registry : Grpc.ByteRegistry := {
    ensure := fun scope trigger request binding => call fun client => client.ensure scope trigger request binding
    lookup := fun scope trigger => call fun client => client.lookup scope trigger
    latest := fun scope => call fun client => client.latest scope
    inventory := fun scope => call fun client => client.inventory scope
    page := fun scope after limit => call fun client => client.page scope after limit }
  discard (registry.lookup ByteArray.empty ByteArray.empty)
  return registry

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

/-- What a successful open establishes for future registration and lookup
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
    fun _ _ _ _ _ _ => across_iff, fun _ _ _ _ => across_iff⟩

end Hydra.Controller.JobsetRunRegistry.ColocatedSQLite
