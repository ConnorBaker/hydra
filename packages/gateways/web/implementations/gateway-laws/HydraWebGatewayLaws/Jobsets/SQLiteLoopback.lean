module

public import HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite
import HydraFoundationProof.WP
import HydraFoundationProof.Mutex
import all HydraRegistryColocated.JobsetRunRegistry.ColocatedSQLite

/-! A successful loopback attachment fixes the identity for each retry. -/

namespace Hydra.Controller.JobsetRunRegistry.ColocatedSQLite


local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Result" => EST.Out IO.Error IO.RealWorld

/-- The route attempts listener slots in cyclic order, starting at a single
read of the shared preference. IO errors allow a retry of the same operation.
Every definitive response ends the search, including a typed refusal. -/
public inductive Attempts {α : Type} (clients : Array Grpc.ByteRegistry) (preferred : IO.Ref Nat)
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
public def Routed {α : Type} (clients : Array Grpc.ByteRegistry) (preferred : IO.Ref Nat)
    (invoke : Grpc.ByteRegistry → IO α) (s : Token) (out : Result α) : Prop :=
  let p := (preferred.get : BaseIO Nat) s
  Attempts clients preferred invoke p.val (List.range clients.size)
    (IO.userError "no attached trigger registry listener is configured") p.state out

private theorem across_routed {α : Type} (clients : Array Grpc.ByteRegistry)
    (preferred : IO.Ref Nat) (invoke : Grpc.ByteRegistry → IO α)
    (s : Token) :
    Routed clients preferred invoke s (across clients preferred invoke s) := by
  let p := (preferred.get : BaseIO Nat) s
  have read (f : Nat → IO α) : ((preferred.get : IO Nat) >>= f) s = f p.val p.state := by
    open Hydra.WP Std.WP in
    have htr := (Spec.atomicT_get_EIO (ε := IO.Error) (α := Nat)
      (fun a _ u => a = p.val ∧ u = p.state) (fun _ _ => False)).le_wp preferred s
      (by
        intro a u h
        have hp : (preferred.get : BaseIO Nat) s = ⟨p.val, p.state⟩ := rfl
        rw [hp] at h; cases h; exact ⟨rfl, rfl⟩)
    rw [AtomicT.wp_apply_eq, EIO.wp_apply_eq, AtomicT.get_apply] at htr
    cases hget : (preferred.get : IO Nat) s with
    | ok a u =>
      rw [hget] at htr
      obtain ⟨rfl, rfl⟩ := htr
      exact Hydra.WP.EIO.bind_of_ok f hget
    | error e u =>
      rw [hget] at htr
      exact False.elim htr
  unfold Routed across
  rw [read]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range_eq_range']
  have h_throw (init : IO.Error) (v : Token) :
      (throw init : IO α) v = .error init v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    exact Triple.error_of (by vcgen)
  by_cases nonempty : 0 < clients.size
  case neg =>
    rw [Nat.eq_zero_of_not_pos nonempty]
    rw [List.range'_zero, List.forIn_nil]
    simp only [pure_bind]
    rw [h_throw]
    exact .exhausted
  generalize List.range' 0 clients.size = offsets
  generalize IO.userError "no attached trigger registry listener is configured" = initial
  generalize p.state = u
  induction offsets generalizing initial u with
  | nil =>
    rw [List.forIn_nil]
    simp only [pure_bind]
    rw [h_throw]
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
      cases h : invoke client u with
      | ok value t =>
        exact Hydra.WP.EIO.bind_of_ok k (by
          open Hydra.WP Std.WP in set_option experimental.vcgen true in
          apply Triple.ok_of; vcgen <;> (first | (rename_i h'; rw [h] at h'; cases h'; rfl) | (rename_i h'; rw [h] at h'; cases h')))
      | error err t =>
        exact Hydra.WP.EIO.bind_of_ok k (by
          open Hydra.WP Std.WP in set_option experimental.vcgen true in
          apply Triple.ok_of; vcgen <;> (first | (rename_i h'; rw [h] at h'; cases h'; rfl) | (rename_i h'; rw [h] at h'; cases h')))
    rw [bind_assoc, bind_assoc, lifted]
    cases attempt : invoke clients[(p.val + i) % clients.size] u with
    | error e t =>
      dsimp only
      simp only [pure_bind]
      exact .retry slot attempt (ih e t)
    | ok value t =>
      dsimp only
      have hset : (preferred.set ((p.val + i) % clients.size) : IO Unit) t =
          .ok () ((preferred.set ((p.val + i) % clients.size) : BaseIO Unit) t).state := by
        open Hydra.WP Std.WP in
        have htr := (Spec.atomicT_set_EIO (ε := IO.Error) ((p.val + i) % clients.size)
          (fun _ _ u' => u' = ((preferred.set ((p.val + i) % clients.size) : BaseIO Unit) t).state)
          (fun _ _ => False)).le_wp preferred t
          (by
            intro u' h
            have hp : (preferred.set ((p.val + i) % clients.size) : BaseIO Unit) t =
                ⟨(), ((preferred.set ((p.val + i) % clients.size) : BaseIO Unit) t).state⟩ := rfl
            rw [hp] at h; cases h; rfl)
        rw [AtomicT.wp_apply_eq, EIO.wp_apply_eq, AtomicT.set_apply] at htr
        cases hcall : (preferred.set ((p.val + i) % clients.size) : IO Unit) t with
        | ok a u' => rw [hcall] at htr; cases a; subst htr; rfl
        | error e u' => rw [hcall] at htr; exact False.elim htr
      rw [bind_assoc, Hydra.WP.EIO.bind_of_ok _ hset]
      simp only [pure_bind]
      rw [show (pure value : IO α)
          ((preferred.set ((p.val + i) % clients.size) : BaseIO Unit) t).state =
          .ok value ((preferred.set ((p.val + i) % clients.size) : BaseIO Unit) t).state from by
        open Hydra.WP Std.WP in set_option experimental.vcgen true in
        exact Triple.ok_of (by vcgen)]
      exact .answered slot attempt

variable {α : Type} {cs : Array Grpc.ByteRegistry} {p : IO.Ref Nat} {op : Grpc.ByteRegistry → IO α}
  {i : Nat} {xs : List Nat} {e : IO.Error} {s : Token} {z w : Result α}

/-- The same attempts from the same IO input explain only one result. -/
public theorem Attempts.deterministic (left : Attempts cs p op i xs e s z)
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
public def native (history : History) (endpoints : Array Grpc.Endpoint) : Array Grpc.ByteRegistry :=
  endpoints.map fun endpoint => Grpc.client history.authority (pure endpoint)

/-- What a successful open establishes for future registration, lookup and page
operations. The startup probe may already have changed the preference. -/
public structure Attached (route : Route) (history : History) (registry : Grpc.ByteRegistry)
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
public theorem Route.opened {route : Route} {history : History} {registry : Grpc.ByteRegistry} {s t : Token}
    (opened : route.open history s = .ok registry t) :
    ∃ endpoints preferred, Attached route history registry s t endpoints preferred := by
  unfold Route.open at opened
  split at opened
  case isFalse => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok opened; vcgen
  rename_i configured
  split at opened
  case isFalse => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok opened; vcgen
  rename_i named
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  obtain ⟨endpoints, u, prepared, more⟩ := step opened
  obtain ⟨preferred, v, created, next⟩ := step more
  obtain ⟨_, w, probe, finish⟩ := step next
  open Hydra.WP Std.WP in set_option experimental.vcgen true in
  apply Triple.of_ok finish; vcgen; rename_i hreg hw; rw [← hreg, ← hw]
  obtain ⟨reply, u2, called, done⟩ := step probe
  have hu2 : u2 = w := by
    change (pure PUnit.unit : IO PUnit) u2 = .ok _ w at done
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok done; vcgen; subst_vars; rfl
  rw [hu2] at called
  exact ⟨endpoints, preferred, by simpa using configured, by simpa using named,
    ⟨u, v, reply, prepared, created, across_iff.mp called⟩,
    fun _ _ _ _ _ _ => across_iff, fun _ _ _ _ => across_iff, fun _ _ _ _ _ => across_iff⟩

/-- A successful traversal ends at a configured slot. Preserve both
client call boundaries and the subsequent write of the preference. -/
public theorem Attempts.selected {α : Type} {clients : Array Grpc.ByteRegistry} {preferred : IO.Ref Nat}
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
public theorem Attached.selected_page {route : Route} {history : History} {registry : Grpc.ByteRegistry}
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
