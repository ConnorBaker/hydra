module

public import HydraRegistryRpcLaws.JobsetRunRegistry.Latest
public import HydraRegistryRpcLaws.JobsetRunRegistry.Lookup
public import HydraRegistryRpcLaws.JobsetRunRegistry.Page
public import HydraRegistryLaws.Protocol.JobsetRegistration.Traversal
import all HydraRegistryLaws.Protocol.JobsetRegistration.Traversal
import all HydraRegistryRpc.JobsetRunRegistry.Grpc
import all HydraRegistryRpcLaws.JobsetRunRegistry.Inventory
import all HydraRegistryRpcLaws.JobsetRunRegistry.Latest
import all HydraRegistryRpcLaws.JobsetRunRegistry.Lookup
import all HydraRegistryRpcLaws.JobsetRunRegistry.Page
import HydraFoundationProof.WP

/-! One committed order per registry owner. Every registration occurrence
names the listener invocation and the corresponding caller. Each completed
read can use a different applied prefix of that same order. The deployment
must supply occurrence pairing, the actual commit order and the applied
read positions. Equal request or response bytes do not establish causality. -/

namespace Hydra.Controller.JobsetRunRegistry.GrpcObservation

open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory
open Hydra.Protocol.JobsetRegistryRead (observe invocation)
open Hydra.Controller.JobsetRunRegistry.Grpc (ByteRegistry)
open Hydra.Transport.Grpc (AddressResolver)

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem eio_pure_refl {ε α : Type} (a : α) (s : Hydra.WP.World) :
    (Pure.pure a : EIO ε α) s = .ok a s :=
  Hydra.WP.Triple.ok_of (by vcgen)

private theorem eio_throw_refl {ε α : Type} (e : ε) (s : Hydra.WP.World) :
    (throw e : EIO ε α) s = .error e s :=
  Hydra.WP.Triple.error_of (by vcgen)

private theorem eio_throw_ne_ok {ε α : Type} {e : ε} {a : α} {s t : Hydra.WP.World}
    (h : (throw e : EIO ε α) s = .ok a t) : False := by
  apply Hydra.WP.Triple.of_ok h
  vcgen

private theorem eio_toBaseIO_bind {ε α β : Type} (x : EIO ε α) (k : Except ε α → IO β) (u : Token) :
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
local notation "Input" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray
local notation "Receipt" => Registration ByteArray ByteArray
local notation "Event" => Hydra.ConcurrentGrants.Invocation Input Receipt
local notation "Entry" => ByteArray × Run ByteArray ByteArray

/-- Invocation positions distinguish overlapping retries. The client and
the handler need not run on the same process or with the same IO state. -/
public structure Site where
  /-- Handler associated to this occurrence by the transport. -/
  handler : Invocation
  /-- Client's endpoint selection action for this occurrence. -/
  endpoint : IO Grpc.Endpoint
  /-- Address resolution for the selected endpoint. -/
  resolve : AddressResolver
  /-- Start of the client call. -/
  start : Token
  /-- End of the client call if a response was observed. -/
  finish : Token

/-- The complete owner-wide order, including selected unanswered calls.
The port comparison is at the cut immediately preceding this occurrence.
It does not impose a reply on a port that failed after committing. -/
public structure History (authority : ByteArray) (a : Allocation) where
  /-- The supplied Register occurrences. -/
  calls : List Event
  /-- Committed occurrences across all jobsets of this owner. -/
  order : List Event
  /-- One order respecting observed response precedence. -/
  schedule : Hydra.ConcurrentGrants.Schedule calls order
  /-- Per-occurrence transport evidence, keyed by the unique start position. -/
  site : Nat → Site
  /-- The supplied handler input decodes to the original command. -/
  admitted : ∀ e ∈ order, Grpc.Admitted authority (site e.start).handler.bytes
    e.call.call.address.1 e.call.call.address.2 e.call.call.submission e.call.candidate
  /-- The provider compares against the preceding committed owner state. -/
  compared : ∀ prior e tail, order = prior ++ e :: tail →
    Corresponds (site e.start).handler.registry (site e.start).handler.start
      (registry a (recover a (prior.map (·.call)))) e.call
  /-- Only observed responses need a paired successful exchange. -/
  received : ∀ e ∈ calls, ∀ r ∈ e.reply,
    let p := site e.start
    RegisterExchange authority e.call p.handler p.endpoint p.resolve p.start p.finish ∧
    (Grpc.client authority p.endpoint p.resolve).ensure e.call.call.address.1 e.call.call.address.2
      e.call.call.submission e.call.candidate p.start = .ok r.2 p.finish

namespace History

variable {authority : ByteArray} {a : Allocation} (h : History authority a)

/-- All delivered receipts agree with one order at the owner, even across
scopes. Its command log counts each selected pending occurrence once. -/
public theorem explains :
    Hydra.InvocationHistory.Explains (register a) (empty a) h.calls (h.order.map (·.call)) := by
  refine ⟨h.order, h.schedule, ?_, rfl⟩
  suffices ∀ (prior rest : List Event), h.order = prior ++ rest →
      Hydra.ConcurrentGrants.Agrees (register a) (recover a (prior.map (·.call))) rest from
    this [] h.order rfl
  intro prior rest
  induction rest generalizing prior with
  | nil => intro; trivial
  | cons e tail ih =>
    intro parts
    constructor
    · intro r heard
      have member : e ∈ h.calls := h.schedule.occurrences.1 (by rw [parts]; simp)
      obtain ⟨paired, returned⟩ := h.received e member r heard
      exact (EST.Out.ok.inj ((paired.client (h.compared prior e tail parts)).symm.trans returned)).1
    · have next := ih (prior ++ [e]) (by simp [parts])
      simpa [recover, List.foldl_append] using next

/-- Each observed reply agrees with the exact position of that call
and the result of the paired backend invocation, including refusals. -/
public theorem delivered {e : Event} {n : Nat} {answer : Receipt}
    (called : e ∈ h.calls) (heard : e.reply = some (n, answer)) :
    ∃ prior tail, h.order = prior ++ e :: tail ∧
      (register a (recover a (prior.map (·.call))) e.call).1 = answer ∧
      let i := (h.site e.start).handler
      ∃ finish, i.registry.ensure e.call.call.address.1 e.call.call.address.2
        e.call.call.submission e.call.candidate i.start = .ok answer finish := by
  obtain ⟨prior, tail, place⟩ := List.append_of_mem
    (h.schedule.occurrences.2.2 e called (by simp [heard]))
  obtain ⟨paired, visible⟩ := h.received e called (n, answer) (by rw [heard]; rfl)
  have adapter := h.compared prior e tail place
  have same := (EST.Out.ok.inj ((paired.client adapter).symm.trans visible)).1
  refine ⟨prior, tail, place, same, ?_⟩
  let i := (h.site e.start).handler
  obtain ⟨body, finish, sent, _⟩ := paired.transferred
  obtain ⟨result, last, port, response⟩ := invoked (i := i) paired.admitted
  cases action : i.registry.ensure e.call.call.address.1 e.call.call.address.2
      e.call.call.submission e.call.candidate i.start with
  | error err t =>
    rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr action] at port
    cases port
    rw [response] at sent
    cases sent
  | ok r t =>
    have eq : answer = r := same.symm.trans (adapter r t action)
    exact ⟨t, eq.symm ▸ action⟩

/-- The accepting occurrence at its actual position in the chosen order,
with its decoded arguments, backend effect and installed handler output. -/
public def Origin (cut : List Event) (scope trigger : ByteArray) (run : Run ByteArray ByteArray) : Prop :=
    ∃ prior e tail, cut = prior ++ e :: tail ∧ e ∈ h.calls ∧
      e.call = ⟨⟨(scope, trigger), run.request⟩, run.binding⟩ ∧
      (register a (recover a (prior.map (·.call))) e.call).1 = .accepted run ∧
      let i := (h.site e.start).handler
      Grpc.Admitted authority i.bytes scope trigger run.request run.binding ∧
      ∃ (answer : Except IO.Error Receipt) (finish : Token),
        (i.registry.ensure scope trigger run.request run.binding).toBaseIO i.start = ⟨answer, finish⟩ ∧
        (answer = .ok (.accepted run) ∨ ∃ error, answer = .error error) ∧
        Grpc.registerHandler authority i.registry i.bytes i.start =
          .ok (Grpc.registrationResponse authority scope trigger answer) finish

/-- Each row in an applied prefix identifies a fresh occurrence in that
prefix. Its handler ran the exact backend attempt, which either accepted
the row or left the outcome uncertain. The caller can still be pending. -/
public theorem origin {cut : List Event} {scope trigger : ByteArray} {run : Run ByteArray ByteArray}
    (applied : cut <+: h.order) (member : (trigger, run) ∈ rows a (cut.map (·.call)) scope) :
    h.Origin cut scope trigger run := by
  obtain ⟨prior, e, tail, split, cmd, fresh⟩ := accepting_occurrence (fun e : Event => e.call) member
  have selected : e ∈ h.order := applied.subset (by rw [split]; simp)
  have request := h.admitted e selected
  obtain ⟨suffix, part⟩ := applied
  have place : h.order = prior ++ e :: (tail ++ suffix) := by rw [← part, split]; simp
  have compare := h.compared prior e (tail ++ suffix) place
  refine ⟨prior, e, tail, split, h.schedule.occurrences.1 selected, cmd, fresh, ?_⟩
  rw [cmd] at request compare fresh
  let i := (h.site e.start).handler
  obtain ⟨answer, finish, port, response⟩ := invoked (i := i) request
  refine ⟨request, answer, finish, port, ?_, response⟩
  cases action : i.registry.ensure scope trigger run.request run.binding i.start with
  | error cause t =>
    rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr action] at port
    cases port
    exact .inr ⟨cause, rfl⟩
  | ok reply t =>
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr action] at port
    cases port
    exact .inl (congrArg Except.ok ((compare reply _ action).symm.trans fresh))

/-- A delivered acceptance or replay identifies the retained run and its
original accepting occurrence. Only a fresh acceptance fixes this call's candidate. -/
public theorem returned {e : Event} {n : Nat} {answer : Receipt} {run : Run ByteArray ByteArray}
    (called : e ∈ h.calls) (heard : e.reply = some (n, answer))
    (ok : answer = .accepted run ∨ answer = .replayed run) :
    run.request = e.call.call.submission ∧
    (answer = .accepted run → run.binding = e.call.candidate) ∧
    h.Origin h.order e.call.call.address.1 e.call.call.address.2 run := by
  obtain ⟨stored, request, candidate⟩ := returned_run h.explains called heard ok
  exact ⟨request, candidate, h.origin List.prefix_rfl (mem_rows.mpr stored)⟩

/-- Serving positions in this history. Replicas may read at different
cuts, but none may substitute an independent explanation of the same calls. -/
public structure Cut (h : History authority a) where
  /-- The registrations applied before this read. -/
  events : List Event
  /-- This cut was applied in the owner's common order. -/
  applied : events <+: h.order

namespace Cut

variable {h : History authority a} (cut : h.Cut)
  {scope trigger : ByteArray} {port : ByteRegistry} {endpoint : IO Grpc.Endpoint}
  {resolve : AddressResolver} {s t u v : Token}

/-- The order seen through the service's scoped cursor. -/
public def view := snapshot a (cut.events.map (·.call))

private theorem source {row : Entry} (found : row ∈ cut.view.rows scope) :
    h.Origin cut.events scope row.1 row.2 :=
  h.origin cut.applied found

/-- The empty and positive cases refer to this exact trigger and cut. -/
public theorem lookup
    (exchange : Lookup.Exchange authority scope trigger port endpoint resolve u v s t)
    (applied : ∀ answer, port.lookup scope trigger u = .ok answer v →
      answer = (recover a (cut.events.map (·.call))).history (scope, trigger)) :
    let query := (Grpc.client authority endpoint resolve).lookup scope trigger s
    query = .ok (observe cut.view (.lookup scope trigger)) t ∧
      ∀ run, query = .ok (some run) t → h.Origin cut.events scope trigger run := by
  obtain ⟨result, called, visible⟩ := exchange.client
  have exactRead : result = observe cut.view (.lookup scope trigger) :=
    (applied result called).trans (point ..).symm
  refine ⟨by rw [← exactRead]; exact visible, fun run hit => ?_⟩
  exact h.origin cut.applied (mem_rows.mpr ((applied result called).symm.trans
    (EST.Out.ok.inj (visible.symm.trans hit)).1))

/-- Latest selects the last fresh registration in this scope alone. -/
public theorem latest
    (exchange : Latest.Exchange authority scope port endpoint resolve u v s t)
    (applied : ∀ answer, port.latest scope u = .ok answer v →
      answer = (cut.view.rows scope).getLast?) :
    let query := (Grpc.client authority endpoint resolve).latest scope s
    query = .ok (cut.view.rows scope).getLast? t ∧
      ∀ row, query = .ok (some row) t → h.Origin cut.events scope row.1 row.2 := by
  obtain ⟨result, called, visible⟩ := exchange.client
  have exactRead := visible.trans (congrArg (fun x => EST.Out.ok x t) (applied result called))
  exact ⟨exactRead, fun row hit => cut.source
    (List.mem_of_getLast? (EST.Out.ok.inj (exactRead.symm.trans hit)).1)⟩

/-- Every presented row identifies its accepting occurrence regardless
of inventory order. This includes the original binding of a raced replay. -/
public theorem inventory
    (exchange : Inventory.Exchange authority scope port endpoint resolve u v s t)
    (complete : Inventory.Complete port scope u v cut.view) :
    ∃ found, (Grpc.client authority endpoint resolve).inventory scope s = .ok found t ∧
      found.toList.Perm (cut.view.rows scope) ∧
      ∀ row ∈ found, h.Origin cut.events scope row.1 row.2 := by
  obtain ⟨found, _, visible, perm⟩ := exchange.client complete
  exact ⟨found, visible, perm, fun row member =>
    cut.source (perm.subset (by simpa using member))⟩

/-- A successful page has exactly the capped contents at its applied cut.
No row can be skipped, and even a lost Register response leaves a source. -/
public theorem page {after : UInt64} {limit : Nat} {found : Array Entry}
    (exchange : Page.Exchange authority scope after limit port endpoint resolve u v s)
    (visible : (Grpc.client authority endpoint resolve).page scope after limit s = .ok found t)
    (applied : ∀ result, port.page scope after (min limit Grpc.maxPageSize) u = .ok result v →
      result = observe cut.view (.page scope after (min limit Grpc.maxPageSize))) :
    found = observe cut.view (.page scope after (min limit Grpc.maxPageSize)) ∧
    (found = #[] ↔ limit = 0 ∨ ∀ row ∈ cut.view.rows scope, invocation row ≤ after.toNat) ∧
    ∀ row ∈ found, h.Origin cut.events scope row.1 row.2 := by
  have same := applied found (exchange.provider visible)
  refine ⟨same, ?_⟩
  rw [same, observe, Recovery.page]
  have width : min limit Grpc.maxPageSize = 0 ↔ limit = 0 := by
    unfold Grpc.maxPageSize
    omega
  constructor
  · simp [← Array.toList_inj, List.take_eq_nil_iff, width, Recovery.pending, List.filter_eq_nil_iff]
  · intro row member
    have selected := List.mem_of_mem_take (by simpa only [List.mem_toArray] using member)
    exact cut.source (List.mem_filter.mp selected).1

/-- Once a Latest cut is protected, a later authoritative Page restricted
to its cursor recovers the exact page at that cut despite intervening calls. -/
public theorem retained (later : h.Cut) {before after : Hydra.AuthorityPromotion.State Event}
    {epoch : Nat} (covered : cut.events <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch later.events)
    {reader : ByteRegistry} {route : IO Grpc.Endpoint} {resolver : AddressResolver}
    {w x y z : Token} {top : Entry}
    (first : Latest.Exchange authority scope reader route resolver w x y z)
    (last : ∀ answer, reader.latest scope w = .ok answer x →
      answer = (cut.view.rows scope).getLast?)
    (heard : (Grpc.client authority route resolver).latest scope y = .ok (some top) z)
    {cursor : UInt64} {limit : Nat} {found : Array Entry}
    (next : Page.Exchange authority scope cursor limit port endpoint resolve u v s)
    (visible : (Grpc.client authority endpoint resolve).page scope cursor limit s = .ok found t)
    (applied : ∀ result, port.page scope cursor (min limit Grpc.maxPageSize) u = .ok result v →
      result = observe later.view (.page scope cursor (min limit Grpc.maxPageSize))) :
    found.toList.takeWhile (fun row => decide (invocation row ≤ invocation top)) =
      (observe cut.view (.page scope cursor (min limit Grpc.maxPageSize))).toList := by
  have extension := covered.trans (Hydra.AuthorityPromotion.State.served_prefix_of_steps steps served)
  have high := (EST.Out.ok.inj ((cut.latest first last).1.symm.trans heard)).1
  rw [(later.page next visible applied).1]
  exact Hydra.Protocol.JobsetRegistryRead.page_at_cut _ _ _ _ _ top high
    (rows_prefix a (extension.map (fun e : Event => e.call)) scope)

/-- Protect one selected registration occurrence, possibly unanswered.
After promotion the paired lookup exposes its effect, including a retained
conflicting row or an exhausted address with no binding. This uses actual
selection in the protected prefix, never merely a failed call. -/
public theorem transfer {prior tail : List Event} {e : Event}
    {before after : Hydra.AuthorityPromotion.State Event} {epoch : Nat}
    (place : h.order = prior ++ e :: tail)
    (covered : prior ++ [e] <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch cut.events)
    (exchange : Lookup.Exchange authority e.call.call.address.1 e.call.call.address.2
      port endpoint resolve u v s t)
    (applied : ∀ result, port.lookup e.call.call.address.1 e.call.call.address.2 u = .ok result v →
      result = (recover a (cut.events.map (·.call))).history e.call.call.address) :
    let answer := (register a (recover a (prior.map (·.call))) e.call).1
    let i := (h.site e.start).handler
    (∀ r ∈ e.reply, answer = r.2) ∧
    (∃ (actual : Except IO.Error Receipt) (finish : Token),
      (i.registry.ensure e.call.call.address.1 e.call.call.address.2
        e.call.call.submission e.call.candidate).toBaseIO i.start = ⟨actual, finish⟩ ∧
      (actual = .ok answer ∨ ∃ err, actual = .error err) ∧
      Grpc.registerHandler authority i.registry i.bytes i.start =
        .ok (Grpc.registrationResponse authority e.call.call.address.1 e.call.call.address.2 actual) finish) ∧
    ∃ found, (Grpc.client authority endpoint resolve).lookup e.call.call.address.1 e.call.call.address.2 s =
      .ok found t ∧ AtReply e.call answer found ∧
      ∀ run, found = some run → h.Origin cut.events e.call.call.address.1 e.call.call.address.2 run := by
  intro answer i
  have selected : e ∈ h.order := by rw [place]; simp
  have compare := h.compared prior e tail place
  refine ⟨?_, ?_, ?_⟩
  · intro r heard
    obtain ⟨paired, visible⟩ := h.received e (h.schedule.occurrences.1 selected) r heard
    exact (EST.Out.ok.inj ((paired.client compare).symm.trans visible)).1
  · obtain ⟨actual, finish, backend, handler⟩ := invoked (i := i) (h.admitted e selected)
    refine ⟨actual, finish, backend, ?_, handler⟩
    cases action : i.registry.ensure e.call.call.address.1 e.call.call.address.2
        e.call.call.submission e.call.candidate i.start with
    | error err state =>
      rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr action] at backend
      cases backend
      exact .inr ⟨err, rfl⟩
    | ok result state =>
      rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr action] at backend
      cases backend
      exact .inl (congrArg Except.ok (compare _ _ action).symm)
  · obtain ⟨found, read, visible⟩ := exchange.client
    refine ⟨found, visible, ?_, fun run hit => (cut.lookup exchange applied).2 run (hit ▸ visible)⟩
    rw [applied _ read]
    have kept := covered.trans (Hydra.AuthorityPromotion.State.served_prefix_of_steps steps served)
    exact after_register (by simpa using kept.map (fun e : Event => e.call))

end Cut

/-- A selected occurrence sent with a checked policy cannot pass a
different listener pin, even if its response never arrives. -/
public theorem policy {gateway listener : ByteArray}
    (history : History (Assignment.mk a (some listener)).binding a) {e : Event}
    (selected : e ∈ history.order)
    (requested : Grpc.Admitted (Assignment.mk a (some gateway)).binding
      (history.site e.start).handler.bytes e.call.call.address.1 e.call.call.address.2
        e.call.call.submission e.call.candidate) : gateway = listener :=
  admitted_policy requested (history.admitted e selected)

end History

namespace Scoped

variable {plan : ScopeOwners} {backend : ByteRegistry} {authority scope trigger bytes body : ByteArray}
  {u v : Token}

/-- On a local scope the installed guard preserves the entire action,
including any failure after the provider was invoked. -/
public theorem delegated (allowed : plan.allows scope) (backend : ByteRegistry) :
    let port := Grpc.restrictScopes plan.allows backend
    port.ensure scope = backend.ensure scope ∧ port.lookup scope = backend.lookup scope ∧
      port.latest scope = backend.latest scope ∧ port.inventory scope = backend.inventory scope ∧
      port.page scope = backend.page scope ∧ port.pageCeiling = backend.pageCeiling := by
  simp [Grpc.restrictScopes, Grpc.guardScope, allowed]

/-- A foreign operation stops at the guard with the incoming IO state. -/
public def Refused (u : Token) (act : IO α) : Prop :=
  act u = .error (IO.userError "jobset scope belongs to another trigger registry") u

public theorem refused (denied : plan.allows scope = false) (backend : ByteRegistry)
    (key submission candidate : ByteArray) (after : UInt64) (limit : Nat) (u : Token) :
    let port := Grpc.restrictScopes plan.allows backend
    Refused u (port.ensure scope key submission candidate) ∧ Refused u (port.lookup scope key) ∧
      Refused u (port.latest scope) ∧ Refused u (port.inventory scope) ∧
      Refused u (port.page scope after limit) := by
  simp only [Grpc.restrictScopes, Grpc.guardScope, denied, Bool.false_eq_true, ite_false]
  exact ⟨eio_throw_refl _ _, eio_throw_refl _ _, eio_throw_refl _ _, eio_throw_refl _ _, eio_throw_refl _ _⟩

/-- Even a well-formed Register for this wire authority stops at a foreign
scope. The same unavailable status can also follow a backend failure. -/
public theorem register_refused {submission candidate : ByteArray}
    (valid : Grpc.Admitted authority bytes scope trigger submission candidate)
    (denied : plan.allows scope = false) (backend : ByteRegistry) (u : Token) :
    Grpc.registerHandler authority (Grpc.restrictScopes plan.allows backend) bytes u =
      .ok (ByteArray.empty, .unavailable "trigger registry operation could not be confirmed") u := by
  rw [Grpc.registerHandler_eq _ _ _ _ _ _ _ valid]
  simp only [Grpc.restrictScopes, Grpc.guardScope, denied, Bool.false_eq_true, ite_false,
    eio_toBaseIO_bind, eio_throw_refl]
  exact eio_pure_refl _ _

private theorem guarded (act : IO α) {answer : α}
    (returned : Grpc.guardScope plan.allows scope (fun _ => act) u = .ok answer v) :
    plan.allows scope ∧ act u = .ok answer v := by
  unfold Grpc.guardScope at returned
  split at returned
  · exact ⟨by assumption, returned⟩
  · exact False.elim (eio_throw_ne_ok returned)

/-- A successful native Register handler must have delegated exactly this
call. An unanswered history entry alone would not supply such evidence. -/
public theorem register {submission candidate : ByteArray}
    (valid : Grpc.Admitted authority bytes scope trigger submission candidate)
    (sent : Grpc.registerHandler authority (Grpc.restrictScopes plan.allows backend) bytes u =
      .ok (body, .ok) v) :
    plan.allows scope ∧ ∃ answer, backend.ensure scope trigger submission candidate u = .ok answer v ∧
      Grpc.encodeRegistration authority scope trigger answer = .ok body := by
  let port := Grpc.restrictScopes plan.allows backend
  obtain ⟨answer, finish, ran, reply⟩ := invoked (i := ⟨port, bytes, u⟩) valid
  change Grpc.registerHandler authority port bytes u = _ at sent
  rw [reply] at sent
  cases action : port.ensure scope trigger submission candidate u with
  | error e t =>
    rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr action] at ran
    cases ran
    cases sent
  | ok result t =>
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr action] at ran
    cases ran
    simp only [Grpc.registrationResponse] at sent
    split at sent <;> cases sent
    obtain ⟨allowed, call⟩ := guarded (plan := plan) (scope := scope)
      (backend.ensure scope trigger submission candidate) action
    exact ⟨allowed, result, call, by assumption⟩

public theorem lookup (valid : Lookup.Admitted authority scope trigger)
    (sent : Lookup.callback authority (Grpc.restrictScopes plan.allows backend)
      #[Lookup.request authority scope trigger] u = .ok (body, .ok) v) :
    plan.allows scope ∧ ∃ result, backend.lookup scope trigger u = .ok result v := by
  obtain ⟨result, returned, _⟩ := Lookup.invoked valid sent
  have step := guarded (plan := plan) (scope := scope) (backend.lookup scope trigger) returned
  exact ⟨step.1, result, step.2⟩

public theorem latest (valid : Latest.Admitted authority scope)
    (sent : Latest.callback authority (Grpc.restrictScopes plan.allows backend)
      #[Latest.request authority scope] u = .ok (body, .ok) v) :
    plan.allows scope ∧ ∃ result, backend.latest scope u = .ok result v := by
  obtain ⟨result, returned, _⟩ := Latest.invoked valid sent
  have step := guarded (plan := plan) (scope := scope) (backend.latest scope) returned
  exact ⟨step.1, result, step.2⟩

public theorem inventory (valid : Inventory.Admitted authority scope)
    (sent : Inventory.callback authority (Grpc.restrictScopes plan.allows backend)
      #[Inventory.request authority scope] u = .ok (body, .ok) v) :
    plan.allows scope ∧ ∃ result, backend.inventory scope u = .ok result v := by
  obtain ⟨result, returned, _⟩ := Inventory.invoked valid sent
  have step := guarded (plan := plan) (scope := scope) (backend.inventory scope) returned
  exact ⟨step.1, result, step.2⟩

public theorem page {after : UInt64} {limit : Nat} (valid : Page.Admitted authority scope after limit)
    (sent : Page.callback authority (Grpc.restrictScopes plan.allows backend)
      #[Page.request authority scope after limit] u = .ok (body, .ok) v) :
    plan.allows scope ∧ ∃ result, backend.page scope after (min limit Grpc.maxPageSize) u = .ok result v := by
  obtain ⟨result, returned, _⟩ := Page.invoked valid sent
  have step := guarded (plan := plan) (scope := scope)
    (backend.page scope after (min limit Grpc.maxPageSize)) returned
  exact ⟨step.1, result, step.2⟩

end Scoped

end Hydra.Controller.JobsetRunRegistry.GrpcObservation
