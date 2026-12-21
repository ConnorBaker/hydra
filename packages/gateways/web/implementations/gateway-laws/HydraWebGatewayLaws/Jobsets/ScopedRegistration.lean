module

public import HydraWeb.Jobsets.IndependentRegistry
public import HydraWebGatewayLaws.Jobsets.InvocationAllocation
public import HydraWebGatewayLaws.Jobsets.SQLiteLoopback
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraRegistryRpcLaws.JobsetRunRegistry.History
public import HydraRegistryStorageLaws.JobsetTransfer
public import HydraAuthorityLaws.Execution.ExecutionSettlement
import all HydraRegistryRpcLaws.JobsetRunRegistry.Observation
import all HydraWeb.Jobsets.EvaluationAdmission

/-! Native loopback gateway registration and replay across independently opened,
scoped registration and admission authorities. -/

namespace Hydra.Controller.JobsetRunRegistry.ColocatedSQLite

open Hydra.Web.Jobsets Hydra.Web.Jobsets.DurableService Hydra.WP

/-- A registered trigger traces back to the configured native listeners.
After a miss, each Ensure submits the same final candidate bytes, including
any registration metadata added by the gateway. Fresh acceptance returns
those bytes exactly. A raced replay can return a different binding. -/
public theorem gateway_registration {route : Route} {history : History} {registry : Grpc.ByteRegistry}
    {s₀ t₀ s t : World} {service : DurableService}
    {wake : DurableReceipt → BaseIO Bool} {project name token : String} {force replayed : Bool} {id : Nat}
    (opened : route.open history s₀ = .ok registry t₀) (uses : service.Uses registry)
    (valid : ¬token.trimAscii.isEmpty = true)
    (registered : service.trigger wake project name force (some token) s = .ok (.registered id replayed) t) :
    ∃ endpoints pref, Attached route history registry s₀ t₀ endpoints pref ∧
      ∃ (r : Matched (project, name) token force) (run : Run ByteArray ByteArray) (u : World),
        Decodes (project, name) token run r.val ∧ run.attempt.invocation.toNat = id ∧
        (wake r.val u).state = t ∧ run.request.data = (forceBytes force).data ∧
        let clients := native history endpoints; let scope := scopeBytes (project, name)
        let lookup := fun (client : Grpc.ByteRegistry) => client.lookup scope token.toUTF8
        (Routed clients pref lookup s (.ok (some run) u) ∧ replayed = true) ∨
        (∃ v w candidate, Routed clients pref lookup s (.ok none v) ∧
          service.Candidate (project, name) candidate v w ∧
          Routed clients pref (fun client => client.ensure scope token.toUTF8 (forceBytes force) candidate)
            w (.ok (if replayed then .replayed run else .accepted run) u) ∧
          (replayed = false → run.binding = candidate)) := by
  obtain ⟨endpoints, pref, attached⟩ := Route.opened opened
  obtain ⟨r, u, call, same, woke⟩ := (registered_iff valid).mp registered
  obtain ⟨run, ⟨exactRequest, recorded⟩, decoded⟩ := register_recorded uses call
  rw [decoded.attempt] at same
  refine ⟨endpoints, pref, attached, r, run, u, decoded, same, woke, exactRequest, ?_⟩
  rcases recorded with ⟨lookup, replay⟩ | ⟨v, w, candidate, miss, chosen, ensured, fresh⟩
  · exact .inl ⟨(attached.lookup _ _ _ _).mp lookup, replay⟩
  · exact .inr ⟨v, w, candidate, (attached.lookup _ _ _ _).mp miss, chosen,
      (attached.ensure _ _ _ _ _ _).mp ensured, fun h => congrArg ByteArray.mk (fresh h)⟩

end Hydra.Controller.JobsetRunRegistry.ColocatedSQLite

namespace Hydra.Web.Jobsets.EvaluationAdmission.Scoped

open Hydra.Controller.JobsetRunRegistry Hydra.Controller.PostgresJobsetRunRegistry
open Hydra.Controller.JobsetRunRegistry.GrpcObservation
open Hydra.Protocol.JobsetRegistration Hydra.Protocol.JobsetRegistration.AllocationHistory
open Hydra.Completion Hydra.ExecutionAuthority DurableService Hydra.WP

local notation "Command" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray
local notation "Raw" => Run ByteArray ByteArray
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Port" => Registry ByteArray ByteArray ByteArray ByteArray

/-- The binding compared by SQLite and used to scope the reservation store. -/
public def poolBinding (ranges : Array InvocationRange) (policy : Lean.Json) : String :=
  (Lean.Json.mkObj [("quota", policy),
    ("invocationRanges", Lean.toJson (ranges.qsort (fun a b => a.first < b.first)))]).compress

/-- The checked admission settings, both uses of the binding, and the
identity exported by the store that was actually opened. -/
public def PoolTrace (sqlite database : System.FilePath) (ranges : Array InvocationRange)
    (config : Config) (authorities : Array String) (managed : Bool) (owners : Option ScopeOwners)
    (pool : Pool) (policy : AdmissionPolicy) (s t : World) : Prop :=
  ∃ configured path ledger i j k encoded,
    quota config authorities managed = .ok configured ∧
    policy = ⟨ledger.identity, ScopeOwners.bind owners (Quota.policy configured)⟩ ∧
    Hydra.Sql.SQLite.absoluteDatabasePath database s = .ok path i ∧
    Sql.encodeDispatchDescriptor (poolBinding ranges policy.quota) i = .ok encoded j ∧
    bind sqlite path (poolBinding ranges policy.quota) j = .ok () k ∧
    ReservedSQLite.openScopedStore sqlite path (poolBinding ranges policy.quota)
      (Quota.slots configured) "evaluation" k = .ok (Pool.store pool) t ∧
    Pool.authorities pool = Quota.authorities configured ∧ (Pool.store pool).lineage = some ledger

/-- Both SQLite operations receive the same checked scope, and the admitted
identity comes from the returned store. No decoding of the JSON is needed. -/
public theorem pool_trace {sqlite database ranges config authorities managed owners pool policy} {s t : World}
    (opened : openIndependent sqlite database ranges config authorities managed owners s = .ok (pool, policy) t) :
    PoolTrace sqlite database ranges config authorities managed owners pool policy s t := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok opened; unfold openIndependent PoolTrace
  set_option experimental.vcgen true in vcgen; subst_vars
  cases ‹({ store := _, authorities := _ }, _) = (pool, _)›
  exact ⟨_, _, _, _, _, _, _, ‹_›, rfl, ‹_›,
    by simpa [poolBinding] using ‹Sql.encodeDispatchDescriptor _ _ = _›,
    by simpa [poolBinding] using ‹bind _ _ _ _ = _›,
    by simpa [poolBinding] using ‹ReservedSQLite.openScopedStore _ _ _ _ _ _ = _›, rfl, ‹_›⟩

private theorem checked_jobs {jobs : Array Scope} {owners : ScopeOwners} {s t : World} {result}
    (ran : (forIn jobs PUnit.unit fun job _ =>
      if owners.allows (Lean.toJson job).compress.toUTF8 = true then pure (.yield PUnit.unit)
      else do
        throw (IO.userError "jobset is outside the configured registry scope ownership")
        pure (.yield PUnit.unit) : IO PUnit) s = .ok result t) :
    s = t ∧ ∀ job ∈ jobs, owners.allows (Lean.toJson job).compress.toUTF8 = true := by
  rw [← Array.forIn_toList] at ran; simp only [← Array.mem_toList_iff]; generalize jobs.toList = xs at *
  induction xs generalizing s with
  | nil => rw [List.forIn_nil] at ran; exact ⟨((EIO.pure_ok_iff ..).mp ran).2, by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at ran; obtain ⟨_, _, first, rest⟩ := EIO.bind_ok ran
    split at first
    · rename_i accepted; obtain ⟨rfl, rfl⟩ := (EIO.pure_ok_iff ..).mp first
      obtain ⟨same, tail⟩ := ih rest; exact ⟨same, List.forall_mem_cons.mpr ⟨accepted, tail⟩⟩
    · obtain ⟨_, _, bad, _⟩ := EIO.bind_ok first; exact (EIO.throw_ok_absurd bad).elim

private theorem qualified_bytes {a : Allocation} {policy : AdmissionPolicy} {assigned : Assignment}
    (selected : Assignment.qualified a policy = .ok assigned) :
    ∃ bytes, policy.encode = .ok bytes ∧ assigned = ⟨a, some bytes⟩ := by
  unfold Assignment.qualified at selected
  cases h : policy.encode <;> simp only [h, Bind.bind, Except.bind] at selected
  · cases selected
  · split at selected <;> [exact ⟨_, rfl, (Except.ok.inj selected).symm⟩; cases selected]

/-- A mapped startup checks every configured jobset, binds one concrete quota
to the live pool and probes the returned client with this exact assignment. -/
public theorem startup {route : RegistryRoute} {json sqlite database config authorities managed jobs client pool}
    {s t : World} (mapped : route.scopeOwners = some json)
    (opened : route.open sqlite database config authorities managed jobs s = .ok (client, pool) t) :
    ∃ a owners policy bytes probe response j,
      Allocation.reserve route.authority route.invocationRanges = .ok a ∧
      ScopeOwners.check route.authority route.invocationRanges json = .ok owners ∧
      owners.authority = route.authority ∧
      (∀ job ∈ jobs, owners.allows (Lean.toJson job).compress.toUTF8 = true) ∧
      PoolTrace sqlite database route.invocationRanges config authorities managed (some owners) pool policy s j ∧
      policy.encode = .ok bytes ∧ Assignment.qualified a policy = .ok ⟨a, some bytes⟩ ∧
      client = Grpc.client (Assignment.mk a (some bytes)).binding
        (pure ⟨route.host, route.port.toUInt16, route.timeoutMs.getD 2000⟩) ∧
      owners.scopes[0]? = some probe ∧ client.lookup probe ByteArray.empty j = .ok response t := by
  unfold RegistryRoute.open at opened; rw [mapped] at opened
  split at opened
  · obtain ⟨a, _, valid, rest⟩ := EIO.bind_ok opened
    obtain ⟨opt, _, checked, rest⟩ := EIO.bind_ok rest
    obtain ⟨reserved, rfl⟩ := IO.ofExcept_ok valid; obtain ⟨present, rfl⟩ := IO.ofExcept_ok checked
    cases h : ScopeOwners.check route.authority route.invocationRanges json <;> simp [Option.mapM, h] at present
    subst opt; obtain ⟨_, _, ran, rest⟩ := EIO.bind_ok rest; obtain ⟨rfl, allowed⟩ := checked_jobs ran
    open Hydra.WP Std.WP in
    apply Triple.of_ok rest; set_option experimental.vcgen true in (vcgen; subst_vars)
    obtain ⟨hclient, hpool⟩ := Prod.mk.inj ‹(_, pool) = (_, _)›; cases hpool
    obtain ⟨bytes, encoding, h_ab⟩ := qualified_bytes ‹Assignment.qualified _ _ = .ok _›; cases h_ab
    exact ⟨a, _, _, bytes, _, _, _, reserved, by simp, ScopeOwners.selected h, allowed,
      pool_trace ‹openIndependent _ _ _ _ _ _ _ _ = _›, encoding, ‹_›, hclient.symm, ‹_›,
      by rw [← hclient]; exact ‹client.lookup _ _ _ = _›⟩
  · obtain ⟨_, _, bad, _⟩ := EIO.bind_ok opened; exact (EIO.throw_ok_absurd bad).elim

/-- Validation with the gateway's quota rules. -/
public def ValidatedQuota (config : Config) (authorities : Array String) (managed : Bool) (configured : Quota) : Prop :=
  quota config authorities managed = .ok configured

/-- One configured scoped listener and the client using its checked assignment.
The independently opened ledger contributes the identity to that assignment. -/
public structure Site (a : Allocation) where
  /-- Checked scope map for this owner. -/
  owners : ScopeOwners
  /-- Complete allocation plan. -/
  ranges : Array InvocationRange
  /-- Configured scope map before checking. -/
  manifest : Lean.Json
  /-- The listener accepts this map and owner for the plan. -/
  checked : ScopeOwners.check owners.authority ranges manifest = .ok owners
  /-- The same owner reserves the specified allocation. -/
  selected : Allocation.reserve owners.authority ranges = .ok a
  /-- The independent admission ledger. -/
  lineage : LedgerLineage
  /-- Configured quota for direct evaluation. -/
  config : Config
  /-- Permitted evaluator authorities. -/
  authorities : Array String
  /-- Whether admission requires a managed producer. -/
  managed : Bool
  /-- Normalized pool policy. -/
  configured : Quota
  /-- Validation with the gateway's quota rules. -/
  validated : ValidatedQuota config authorities managed configured
  /-- Admission bytes pinned by the registry. -/
  policy : ByteArray
  /-- The assignment binds the ledger identity and scoped quota. -/
  qualified : Assignment.qualified a ⟨lineage.identity, ScopeOwners.bind (some owners) (Quota.policy configured)⟩ =
    .ok ⟨a, some policy⟩
  /-- Transactions at the selected writer. -/
  execute : Hydra.Sql.Postgres.Transaction
  /-- Registry returned by the writer adapter. -/
  backend : Port
  /-- Start of the reopen call. -/
  beginOpen : World
  /-- Return of the reopen call. -/
  endOpen : World
  /-- The existing assignment was recovered without provisioning. -/
  opened : recoverAssigned execute ⟨a, some policy⟩ beginOpen = .ok backend endOpen
  /-- The listener route used by the gateway. -/
  endpoint : IO Grpc.Endpoint
  /-- Client address resolution. -/
  resolve : Hydra.Transport.Grpc.AddressResolver

variable {a : Allocation}

public def Site.pin (site : Site a) : Assignment := ⟨a, some site.policy⟩
public def Site.client (site : Site a) : Port := Grpc.client site.pin.binding site.endpoint site.resolve
public def Site.handler (site : Site a) : Port := Grpc.restrictScopes site.owners.allows site.backend

/-- Pair a particular client Ensure with its handler and the protected writer
position. Physical call pairing and SQL result fidelity are external evidence. -/
public def Site.Write (site : Site a) (prior : List Command) (cmd : Command) (s t : World) : Prop :=
  ∃ bytes server, RegisterExchange site.pin.binding cmd ⟨site.handler, bytes, server⟩
    site.endpoint site.resolve s t ∧
    ∀ answer w, site.execute (Transfer.write site.pin cmd) false server = .ok answer w →
      Transfer.Decision site.pin prior cmd answer

/-- A fresh reply puts the accepted run at this exact position under the selected owner. -/
public theorem Site.Write.accepted {site : Site a} {prior : List Command} {cmd : Command}
    {s t : World} {run : Raw} (paired : site.Write prior cmd s t)
    (observed : site.client.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission
      cmd.candidate s = .ok (.accepted run) t) :
    site.owners.allows cmd.call.address.1 = true ∧
    (recover a (prior ++ [cmd])).history cmd.call.address = some run := by
  obtain ⟨_, server, exchange, provider⟩ := paired; obtain ⟨_, _, sent, _⟩ := exchange.transferred
  have allowed := (GrpcObservation.Scoped.register (plan := site.owners) (backend := site.backend) exchange.admitted sent).1
  refine ⟨allowed, (exchange.accepted (fun reply finish act => by
    unfold handler at act; rw [(GrpcObservation.Scoped.delegated allowed site.backend).1] at act
    exact Transfer.compared site.opened provider _ _ act) observed).1⟩

/-- The replacement's lookup is paired with the actual applied read prefix. -/
public def Site.Read (site : Site a) (view : List Command) (scope trigger : ByteArray) (s t : World) : Prop :=
  ∃ u v, Lookup.Exchange site.pin.binding scope trigger site.handler site.endpoint site.resolve u v s t ∧
    ∀ answer w, site.execute (Transfer.read site.pin scope trigger) true u = .ok answer w →
      Transfer.Point site.pin view scope trigger answer

/-- The guarded lookup returns the run at the applied prefix under the selected owner. -/
public theorem Site.Read.applied {site : Site a} {view : List Command} {scope trigger : ByteArray}
    {s t : World} (paired : site.Read view scope trigger s t) :
    site.owners.allows scope = true ∧
    site.client.lookup scope trigger s = .ok ((recover a view).history (scope, trigger)) t := by
  obtain ⟨u, v, exchange, provider⟩ := paired; obtain ⟨_, sent, _⟩ := exchange.transferred
  have allowed := (GrpcObservation.Scoped.lookup (plan := site.owners) (backend := site.backend) exchange.admitted sent).1
  obtain ⟨answer, act, observed⟩ := exchange.client; unfold handler at act
  rw [(GrpcObservation.Scoped.delegated allowed site.backend).2.1] at act
  rw [Transfer.applied site.opened provider _ act] at observed; exact ⟨allowed, observed⟩

/-- The registration writer protects the accepted position before exposure.
The read uses a serving cut of the very same provisioned history. -/
public structure RegistrationHistory (old next : Site a) (prior : List Command) (cmd : Command) (view : List Command) where
  /-- Both endpoints use the same scope map. -/
  common : old.owners.plan = next.owners.plan
  /-- Owner state protecting the initial call. -/
  before : Hydra.AuthorityPromotion.State Command
  /-- Owner state serving the replacement. -/
  after : Hydra.AuthorityPromotion.State Command
  /-- Serving epoch of the replacement. -/
  epoch : Nat
  /-- The original position lies in the protected prefix. -/
  protectedCalls : prior ++ [cmd] <+: before.protectedLog
  /-- Owner transitions preserve the provisioned assignment. -/
  steps : Relation.ReflTransGen (Provision a) (some (old.pin.binding, before)) (some (next.pin.binding, after))
  /-- The lookup reads a prefix served by this epoch. -/
  served : after.CanServe epoch view

variable {Context Principal Worker Work Resource : Type} {policy : Policy Context Principal Worker Work Resource}

/-- The independent pool history has two projections. The actual first grant
is represented in both. The replacement reads at a common later cut, with the
same operation still current. The observed dispatch and charge must come from
this cut. Transaction and projection fidelity are provider premises. -/
public structure ChargeHistory (policy : Policy Context Principal Worker Work Resource)
    (p q : Producer) (x z w : World) where
  /-- Receipt ledger at successful grant. -/
  first : Ledger
  /-- Receipt ledger at the replacement read. -/
  later : Ledger
  /-- Execution projection at grant. -/
  issued : State Context
  /-- Execution projection at replacement. -/
  current : State Context
  /-- The actual successful call records its request, assignment and pending authority. -/
  recorded : ∀ assignment m n,
    (Producer.store p).reserve p.grant.key x = .ok () m →
    (Producer.store p).grant p.grant.key p.grant.operation p.grant.request m =
      .ok (.grant (.recorded (.granted assignment))) n →
    first.records (p.grant.key, p.grant.operation) = some ⟨p.grant.request, .granted assignment⟩ ∧
      first.authority p.grant.key = .pending (some assignment)
  /-- The two projections agree at grant. -/
  initial : issued.authority = first.authority
  /-- Legal evolution of the receipt ledger. -/
  advanced : Relation.ReflTransGen GrantRecovery.State.Step first later
  /-- Legal execution steps over the same interval. -/
  executed : Relation.ReflTransGen (Step policy) issued current
  /-- Both projections expose the same current authority. -/
  finalAuthority : current.authority = later.authority
  /-- The producer reads the corresponding receipt at the later cut. -/
  read : (Producer.store q).lookupGrantReceipt q.grant.key q.grant.operation q.grant.request z =
    .ok (later.lookupGrantReceipt q.grant.key q.grant.operation q.grant.request) w
  /-- The original operation remains current at replacement. -/
  latest : later.latest q.grant.key = some q.grant.operation
  /-- Dispatch observed by the replacement. -/
  dispatch : GrantRecovery.Dispatch UInt64 UInt64 String
  /-- The dispatch projects the later ledger. -/
  pending : later.pendingDispatch q.grant.key = some dispatch
  /-- Held assignments reported by the pool. -/
  rows : Array (Key × Authorized.Assignment)
  /-- The active dispatch is charged. -/
  charged : (q.grant.key, dispatch.assignment) ∈ rows
  /-- The report represents exactly the current reservation set. -/
  faithful : ∀ pair, pair ∈ rows ↔ pair ∈ current.reservation.held
  /-- The replacement observes both results through its store. -/
  observed : ∃ r s t, (Producer.store q).dispatch q.grant.key r = .ok (some dispatch) s ∧
    (Producer.store q).held s = .ok rows t

/-- Link the active assignment to the original operation, worker and descriptor.
No intermediate release can have been hidden by recharging that assignment. -/
public theorem ChargeHistory.continuous {p q : Producer} {x z w : World}
    (h : ChargeHistory policy p q x z w) (same : p.grant = q.grant)
    {assignment m n} (reserved : (Producer.store p).reserve p.grant.key x = .ok () m)
    (granted : (Producer.store p).grant p.grant.key p.grant.operation p.grant.request m =
      .ok (.grant (.recorded (.granted assignment))) n) :
    h.dispatch = ⟨p.grant.operation, p.grant.request.claimant, assignment, p.grant.request.descriptor⟩ ∧
    (p.grant.key, assignment) ∈ h.rows ∧
    ∀ cut, Relation.ReflTransGen (Step policy) h.issued cut →
      Relation.ReflTransGen (Step policy) cut h.current → (p.grant.key, assignment) ∈ cut.reservation.held := by
  obtain ⟨entry, first⟩ := h.recorded assignment m n reserved granted
  have retained := GrantRecovery.State.records_survive_steps h.advanced entry
  have pending := h.pending; have latest := h.latest; have charged := h.charged
  rw [← same] at pending latest charged
  have active := h.later.pending_dispatch_authority _ pending
  simp [GrantRecovery.State.pendingDispatch, GrantRecovery.State.currentRecord, active, latest, retained] at pending
  obtain ⟨eq, dispatch⟩ := pending; rw [← eq] at charged
  refine ⟨eq ▸ dispatch.symm, charged, fun cut before after => by
    by_contra gone
    apply no_regrant policy (p.grant.key, assignment) _ before gone after ((h.faithful _).mp charged)
    simp [h.initial, first, Authorized.Entry.assignment]⟩

public def command (scope : Scope) (token : String) (force : Bool) (candidate : ByteArray) : Command :=
  ⟨⟨(scopeBytes scope, token.toUTF8), forceBytes force⟩, candidate⟩

/-- Pair the Ensure reached by the gateway after its actual miss and resolution
with the protected command. Physical pairing is an assumption of this trace. -/
public def Site.Origin (old : Site a) (service : DurableService) (scope : Scope) (token : String)
    (force : Bool) (s t : World) (prior : List Command) (candidate : ByteArray) : Prop :=
  ∀ m n offered run,
    old.client.lookup (scopeBytes scope) token.toUTF8 s = .ok none m →
    service.Candidate scope offered m n →
    old.client.ensure (scopeBytes scope) token.toUTF8 (forceBytes force) offered n = .ok (.accepted run) t →
    offered = candidate ∧ old.Write prior (command scope token force candidate) n t

/-- Fresh gateway success implies an accepted command after the empty lookup. -/
public theorem Site.Origin.stored {old : Site a} {service : DurableService} {scope : Scope}
    {token : String} {force : Bool} {s t : World} {prior : List Command} {candidate : ByteArray}
    {run : Raw} (paired : old.Origin service scope token force s t prior candidate)
    (seen : Recorded service old.client scope token force false run s t) :
    old.owners.allows (scopeBytes scope) = true ∧
    (recover a (prior ++ [command scope token force candidate])).history (scopeBytes scope, token.toUTF8) = some run := by
  rcases seen.2 with ⟨_, contradiction⟩ | ⟨m, n, offered, miss, found, sent, _⟩
  · cases contradiction
  obtain ⟨rfl, exchange⟩ := paired m n offered run miss found sent; exact exchange.accepted sent

/-- Reconstruct the registry assignment with the actual producer store. -/
public def Site.Pinned (site : Site a) (p : Producer) (pin : Assignment) : Prop :=
  ∃ ledger, (Producer.store p).lineage = some ledger ∧
    Assignment.qualified a ⟨ledger.identity, ScopeOwners.bind (some site.owners) (Quota.policy site.configured)⟩ = .ok pin

/-- A replacement gateway serving one protected scoped registration through
a reopened listener recovers its direct producer grant. The independent pool
observations must belong to a single protected charged history. -/
public theorem replay {old next : Site a} {service replacement : DurableService}
    {scope : Scope} {token : String} {force : Bool} {s t u v : World} {receipt : DurableReceipt}
    {prior view : List Command} {candidate : ByteArray} {pool other : Pool}
    {authority endpoint budget authority' endpoint' budget' result} {p q : Producer} {i j k l x y z w : World}
    (valid : ¬ token.trimAscii.isEmpty = true) (uses : service.Uses old.client)
    (accepted : service.register scope token force s = .ok (.accepted receipt false) t)
    (origin : old.Origin service scope token force s t prior candidate)
    (history : RegistrationHistory old next prior (command scope token force candidate) view)
    (attached : replacement.Uses next.client) (lookup : next.Read view (scopeBytes scope) token.toUTF8 u v)
    (prepared : pool.forRun authority endpoint receipt budget i = .ok p j)
    (initialPin : (Producer.store p).lineage = some old.lineage) (started : p.start x = .ok result y)
    (resumed : other.forRun authority' endpoint' receipt budget' k = .ok q l)
    (resumedPin : (Producer.store q).lineage = some next.lineage) (charge : ChargeHistory policy p q x z w) :
    old.owners.authority = next.owners.authority ∧ old.policy = next.policy ∧
    old.Pinned p old.pin ∧ next.Pinned q old.pin ∧
    replacement.register scope token force u = .ok (.accepted receipt true) v ∧
    authority = authority' ∧ p.grant = q.grant ∧ q.checkOpen z = .ok () w ∧
    ∃ assignment m n, (Producer.store p).reserve p.grant.key x = .ok () m ∧
      (Producer.store p).grant p.grant.key p.grant.operation p.grant.request m =
        .ok (.grant (.recorded (.granted assignment))) n ∧
      (Producer.store q).lookupGrantReceipt p.grant.key p.grant.operation p.grant.request z =
        .ok (some (.recorded (.granted assignment))) w ∧
      charge.dispatch = ⟨p.grant.operation, p.grant.request.claimant, assignment, p.grant.request.descriptor⟩ ∧
      (p.grant.key, assignment) ∈ charge.rows ∧
      ∀ cut, Relation.ReflTransGen (Step policy) charge.issued cut →
        Relation.ReflTransGen (Step policy) cut charge.current → (p.grant.key, assignment) ∈ cut.reservation.held := by
  obtain ⟨_, seen, _⟩ := register_recorded uses accepted
  obtain ⟨allowed, observed⟩ := lookup.applied
  have owner := ScopeOwners.unique history.common (origin.stored seen).1 allowed
  have authorized : Authorized a next.policy next.policy next.pin.binding := ⟨rfl, rfl⟩
  obtain ⟨pin, _, retried, evaluator, grant, opened, assignment, m, n, reserved, issued, read⟩ :=
    independent_reopen (original := old.policy) valid uses accepted (fun _ call => (origin.stored call).2)
      history.protectedCalls history.steps authorized history.served attached observed prepared started
      (fun d m n r g => charge.first.lookupGrantReceipt_recorded _ _ _ _ (charge.recorded d m n r g).1)
      charge.advanced resumed charge.read
  have samePin : next.pin = old.pin := by simp [Site.pin, pin]
  exact ⟨owner, pin.symm, ⟨_, initialPin, old.qualified⟩, ⟨_, resumedPin, by rw [← samePin]; exact next.qualified⟩,
    retried, evaluator, grant, opened, assignment, m, n, reserved, issued, read, charge.continuous grant reserved issued⟩

end Hydra.Web.Jobsets.EvaluationAdmission.Scoped
