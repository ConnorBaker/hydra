module

public import HydraRegistryRpcLaws.JobsetRunRegistry.History
public import HydraRegistryStorageLaws.JobsetTransfer
import all HydraRegistryRpcLaws.JobsetRunRegistry.History

/-! System-level native trigger-registry refinement laws combining owner-wide
gRPC observation histories, protected transfer across promotion, and assigned
PostgreSQL SQL comparison/read/interruption proofs. -/

namespace Hydra.SystemLaws.Registry.NativeTriggerRegistry

open Hydra.Controller.JobsetRunRegistry
open Hydra.Controller.JobsetRunRegistry.Grpc (ByteRegistry)
open Hydra.Controller.JobsetRunRegistry.GrpcObservation
open Hydra.Controller.PostgresJobsetRunRegistry
open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory
open Hydra.Protocol.JobsetRegistryRead (observe invocation)
open Hydra.Transport.Grpc (AddressResolver)
open Hydra.WP

local notation "Input" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray
local notation "Receipt" => Registration ByteArray ByteArray
local notation "Event" => Hydra.ConcurrentGrants.Invocation Input Receipt
local notation "Entry" => ByteArray × Run ByteArray ByteArray

/-- Protecting one selected registration occurrence (even if its reply was
lost) ensures that every post-promotion lookup at an applied cut reflects its
exact reply and identifies an origin occurrence in the owner history. -/
public theorem protected_transfer_recovers_origin
    {authority : ByteArray} {a : Allocation} {h : History authority a}
    (cut : h.Cut) {prior tail : List Event} {e : Event}
    {before after : Hydra.AuthorityPromotion.State Event} {epoch : Nat}
    {port : ByteRegistry} {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver}
    {u v s t : World}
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
    (∃ (actual : Except IO.Error Receipt) (finish : World),
      (i.registry.ensure e.call.call.address.1 e.call.call.address.2
        e.call.call.submission e.call.candidate).toBaseIO i.start = ⟨actual, finish⟩ ∧
      (actual = .ok answer ∨ ∃ err, actual = .error err) ∧
      Grpc.registerHandler authority i.registry i.bytes i.start =
        .ok (Grpc.registrationResponse authority e.call.call.address.1 e.call.call.address.2 actual) finish) ∧
    ∃ found, (Grpc.client authority endpoint resolve).lookup e.call.call.address.1 e.call.call.address.2 s =
      .ok found t ∧ AtReply e.call answer found ∧
      ∀ run, found = some run → h.Origin cut.events e.call.call.address.1 e.call.call.address.2 run :=
  cut.transfer place covered steps served exchange applied

/-- Composing the installed PostgreSQL `ensure` transaction comparison with a
`History.Cut` lookup binds the SQL write decision and subsequent point read to
the same owner-wide applied prefix. -/
public theorem postgres_write_and_lookup_refine
    {execute : Hydra.Sql.Postgres.Transaction} {port : ByteRegistry} {pin : Assignment}
    {s t u v x y : World} {cmd : Input} {prior : List Input}
    {authority : ByteArray} {h : History authority pin.allocation} (cut : h.Cut)
    {scope trigger : ByteArray} {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver}
    (opened : recoverAssigned execute pin s = .ok port t)
    (writer : ∀ answer w, execute (Transfer.write pin cmd) false u = .ok answer w →
      Transfer.Decision pin prior cmd answer)
    (reader : ∀ answer w, execute (Transfer.read pin scope trigger) true u = .ok answer w →
      Transfer.Point pin (cut.events.map (·.call)) scope trigger answer)
    (exchange : Lookup.Exchange authority scope trigger port endpoint resolve u v x y) :
    (∀ reply finish,
      port.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate u =
        .ok reply finish →
      (register pin.allocation (recover pin.allocation prior) cmd).1 = reply) ∧
    ((Grpc.client authority endpoint resolve).lookup scope trigger x =
        .ok (observe cut.view (.lookup scope trigger)) y ∧
      ∀ run, (Grpc.client authority endpoint resolve).lookup scope trigger x = .ok (some run) y →
        h.Origin cut.events scope trigger run) :=
  ⟨Transfer.compared opened writer,
   cut.lookup exchange (Transfer.applied opened reader)⟩

/-- Composing the installed PostgreSQL `page` transaction with a `History.Cut`
page exchange yields exact capped pagination at the applied prefix, with every
returned entry linked to its accepting origin occurrence. -/
public theorem postgres_page_refines_cut
    {execute : Hydra.Sql.Postgres.Transaction} {port : ByteRegistry} {pin : Assignment}
    {s t u v x y : World} {authority : ByteArray}
    {h : History authority pin.allocation} (cut : h.Cut)
    {scope : ByteArray} {after : UInt64} {limit : Nat} {found : Array Entry}
    {endpoint : IO Grpc.Endpoint} {resolve : AddressResolver}
    (opened : recoverAssigned execute pin s = .ok port t)
    (provider : 0 < min limit Grpc.maxPageSize → after < 9223372036854775807 →
      ∀ answer w, execute (Transfer.pageQuery pin scope after (min limit Grpc.maxPageSize)) true u = .ok answer w →
      Transfer.PageFields pin (cut.events.map (·.call)) scope after (min limit Grpc.maxPageSize) answer)
    (exchange : Page.Exchange authority scope after limit port endpoint resolve u v x)
    (visible : (Grpc.client authority endpoint resolve).page scope after limit x = .ok found y) :
    found = observe cut.view (.page scope after (min limit Grpc.maxPageSize)) ∧
      (found = #[] ↔ limit = 0 ∨ ∀ row ∈ cut.view.rows scope, invocation row ≤ after.toNat) ∧
      ∀ row ∈ found, h.Origin cut.events scope row.1 row.2 :=
  cut.page exchange visible (by
    intro result got
    have hpage := Transfer.page_applied opened provider result got
    rw [show min (min limit Grpc.maxPageSize) Hydra.Controller.JobsetRunRegistrySql.maxPageSize =
          min limit Grpc.maxPageSize by
      unfold Grpc.maxPageSize Hydra.Controller.JobsetRunRegistrySql.maxPageSize; omega] at hpage
    exact hpage.trans (by unfold History.Cut.view; rfl))

/-- A failing PostgreSQL point read propagates its error instead of producing
an empty answer that could be mistaken for trigger absence. -/
public theorem postgres_interrupted_read_propagates_error
    {execute : Hydra.Sql.Postgres.Transaction} {port : ByteRegistry} {pin : Assignment}
    {s t u v : World} {scope trigger : ByteArray} {err : IO.Error}
    (opened : recoverAssigned execute pin s = .ok port t)
    (failed : execute (Transfer.read pin scope trigger) true u = .error err v) :
    port.lookup scope trigger u = .error err v :=
  Transfer.interrupted opened failed

end Hydra.SystemLaws.Registry.NativeTriggerRegistry
