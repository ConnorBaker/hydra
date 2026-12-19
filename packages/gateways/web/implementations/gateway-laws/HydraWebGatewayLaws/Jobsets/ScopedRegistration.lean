module

public import HydraWeb.Jobsets.IndependentRegistry
public import HydraWebGatewayLaws.Jobsets.InvocationAllocation
public import HydraRegistryRpcLaws.JobsetRunRegistry.History
public import HydraRegistryStorageLaws.JobsetTransfer
public import HydraAuthorityLaws.Execution.ExecutionSettlement
import HydraFoundationProof.WP
import all HydraRegistry.JobsetRunRegistry.Allocation
import all HydraRegistryRpcLaws.JobsetRunRegistry.Observation
import all HydraWeb.Jobsets.EvaluationAdmission
import all HydraWeb.Jobsets.IndependentRegistry
import all HydraWeb.Jobsets.Gateway

/-! Replay across independently opened, scoped registration and admission
authorities. The PostgreSQL registration port and the reserved store are
observed separately. No distributed transaction is presumed. -/

namespace Hydra.Web.Jobsets.EvaluationAdmission.Scoped

open Hydra.Controller.JobsetRunRegistry
open Hydra.Controller.PostgresJobsetRunRegistry
open Hydra.Controller.JobsetRunRegistry.GrpcObservation
open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory
open Hydra.Completion
open Hydra.ExecutionAuthority
open DurableService

local notation "Command" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray
local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Raw" => Run ByteArray ByteArray
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Port" => Registry ByteArray ByteArray ByteArray ByteArray

private theorem step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
    (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
  open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩

private theorem pure_ok_iff {α : Type} (a b : α) (u v : Token) :
    (pure a : IO α) u = .ok b v ↔ a = b ∧ u = v := by
  constructor
  · intro h
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok h; vcgen <;> (subst_vars; rfl)
  · rintro ⟨rfl, rfl⟩
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    exact Triple.ok_of (by vcgen)

private theorem throw_ok_false {α : Type} (e : IO.Error) (b : α) (u v : Token) :
    (throw e : IO α) u = .ok b v → False := by
  intro h
  open Hydra.WP Std.WP in set_option experimental.vcgen true in
  apply Triple.of_ok h; vcgen

private theorem ofExcept_ok {α : Type} {x : Except String α} {a : α} {s t : Token}
    (ok : IO.ofExcept x s = .ok a t) : x = .ok a ∧ s = t := by
  cases x with
  | error e =>
    exfalso
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok ok; vcgen; contradiction
  | ok y =>
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok ok; vcgen
    · subst_vars; assumption
    · subst_vars; rfl

/-- The binding compared by SQLite and used to scope the reservation store. -/
public def poolBinding (ranges : Array InvocationRange) (policy : Lean.Json) : String :=
  (Lean.Json.mkObj [("quota", policy),
    ("invocationRanges", Lean.toJson (ranges.qsort (fun a b => a.first < b.first)))]).compress

/-- The checked admission settings, both uses of the binding, and the
identity exported by the store that was actually opened. -/
public def PoolTrace (sqlite database : System.FilePath) (ranges : Array InvocationRange)
    (config : Config) (authorities : Array String) (managed : Bool) (owners : Option ScopeOwners)
    (pool : Pool) (policy : AdmissionPolicy) (s t : Token) : Prop :=
  ∃ configured path ledger i j k encoded,
    quota config authorities managed = .ok configured ∧
    policy = ⟨ledger.identity, ScopeOwners.bind owners (Quota.policy configured)⟩ ∧
    Hydra.Sql.SQLite.absoluteDatabasePath database s = .ok path i ∧
    Sql.encodeDispatchDescriptor (poolBinding ranges policy.quota) i = .ok encoded j ∧
    bind sqlite path (poolBinding ranges policy.quota) j = .ok () k ∧
    ReservedSQLite.openScopedStore sqlite path (poolBinding ranges policy.quota)
      (Quota.slots configured) "evaluation" k = .ok (Pool.store pool) t ∧
    Pool.authorities pool = Quota.authorities configured ∧
    (Pool.store pool).lineage = some ledger

/-- Both SQLite operations receive the same checked scope, and the admitted
identity comes from the returned store. No decoding of the JSON is needed. -/
public theorem pool_trace {sqlite database ranges config authorities managed owners pool policy} {s t : Token}
    (opened : openIndependent sqlite database ranges config authorities managed owners s =
      .ok (pool, policy) t) :
    PoolTrace sqlite database ranges config authorities managed owners pool policy s t := by
  unfold openIndependent at opened
  obtain ⟨path, i, located, rest⟩ := step opened
  obtain ⟨configured, _, checked, rest⟩ := step rest
  obtain ⟨verified, rfl⟩ := ofExcept_ok checked
  obtain ⟨_, _, discarded, rest⟩ := step rest
  unfold discard at discarded
  obtain ⟨bytes, _, encoded, done⟩ := step discarded
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp done
  obtain ⟨⟨⟩, k, bound, rest⟩ := step rest
  obtain ⟨store, _, actual, rest⟩ := step rest
  cases lineage : store.lineage with
  | some ledger =>
    rw [lineage] at rest
    obtain ⟨h, rfl⟩ := (pure_ok_iff ..).mp rest
    cases h
    exact ⟨configured, path, ledger, _, _, k, bytes, verified, rfl, located, encoded,
      bound, actual, rfl, lineage⟩
  | none => rw [lineage] at rest; exact (throw_ok_false _ _ _ _ rest).elim

private theorem checked_jobs {jobs : Array Scope} {owners : ScopeOwners} {s t : Token} {result}
    (ran : (forIn jobs PUnit.unit fun job _ =>
      if owners.allows (Lean.toJson job).compress.toUTF8 = true then pure (.yield PUnit.unit)
      else do
        throw (IO.userError "jobset is outside the configured registry scope ownership")
        pure (.yield PUnit.unit) : IO PUnit) s = .ok result t) :
    s = t ∧ ∀ job ∈ jobs, owners.allows (Lean.toJson job).compress.toUTF8 = true := by
  rw [← Array.forIn_toList] at ran
  simp only [← Array.mem_toList_iff]
  generalize jobs.toList = xs at *
  induction xs generalizing s with
  | nil => rw [List.forIn_nil] at ran; exact ⟨((pure_ok_iff ..).mp ran).2, by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨step', _, first, rest⟩ := step ran
    split at first
    · rename_i accepted
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp first
      obtain ⟨same, tail⟩ := ih rest
      exact ⟨same, List.forall_mem_cons.mpr ⟨accepted, tail⟩⟩
    · obtain ⟨_, _, bad, _⟩ := step first
      exact (throw_ok_false _ _ _ _ bad).elim

private theorem qualified_bytes {a : Allocation} {policy : AdmissionPolicy} {assigned : Assignment}
    (selected : Assignment.qualified a policy = .ok assigned) :
    ∃ bytes, policy.encode = .ok bytes ∧ assigned = ⟨a, some bytes⟩ := by
  unfold Assignment.qualified at selected
  cases h : policy.encode with
  | error _ => rw [h] at selected; cases selected
  | ok bytes =>
    simp only [h, Bind.bind, Except.bind] at selected
    split at selected
    · exact ⟨bytes, rfl, (Except.ok.inj selected).symm⟩
    · cases selected

/-- A mapped startup checks every configured jobset, binds one concrete quota
to the live pool and probes the returned client with this exact assignment. -/
public theorem startup {route : RegistryRoute} {json sqlite database config authorities managed jobs client pool}
    {s t : Token} (mapped : route.scopeOwners = some json)
    (opened : route.open sqlite database config authorities managed jobs s = .ok (client, pool) t) :
    ∃ a owners policy bytes probe response j,
      Allocation.reserve route.authority route.invocationRanges = .ok a ∧
      ScopeOwners.check route.authority route.invocationRanges json = .ok owners ∧
      owners.authority = route.authority ∧
      (∀ job ∈ jobs, owners.allows (Lean.toJson job).compress.toUTF8 = true) ∧
      PoolTrace sqlite database route.invocationRanges config authorities managed (some owners)
        pool policy s j ∧
      policy.encode = .ok bytes ∧
      Assignment.qualified a policy = .ok ⟨a, some bytes⟩ ∧
      client = Grpc.client (Assignment.mk a (some bytes)).binding
        (pure ⟨route.host, route.port.toUInt16, route.timeoutMs.getD 2000⟩) ∧
      owners.scopes[0]? = some probe ∧
      client.lookup probe ByteArray.empty j = .ok response t := by
  unfold RegistryRoute.open at opened
  rw [mapped] at opened
  split at opened
  · obtain ⟨a, _, valid, rest⟩ := step opened
    obtain ⟨opt, _, checked, rest⟩ := step rest
    obtain ⟨reserved, rfl⟩ := ofExcept_ok valid
    obtain ⟨present, rfl⟩ := ofExcept_ok checked
    cases h : ScopeOwners.check route.authority route.invocationRanges json with
    | error _ => simp [Option.mapM, h] at present
    | ok owners =>
      simp [Option.mapM, h] at present
      subst opt
      obtain ⟨_, _, ran, rest⟩ := step rest
      obtain ⟨rfl, allowed⟩ := checked_jobs ran
      cases probe : owners.scopes[0]? with
      | none =>
        rw [probe] at rest
        dsimp only at rest
        obtain ⟨_, _, bad, _⟩ := step rest
        exact (throw_ok_false _ _ _ _ bad).elim
      | some scope =>
        rw [probe] at rest
        dsimp only at rest
        obtain ⟨_, _, point, rest⟩ := step rest
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp point
        obtain ⟨⟨_, policy⟩, j, initial, rest⟩ := step rest
        obtain ⟨assigned, k, assignedOK, rest⟩ := step rest
        obtain ⟨qualified, rfl⟩ := ofExcept_ok assignedOK
        obtain ⟨bytes, encoding, rfl⟩ := qualified_bytes qualified
        obtain ⟨_, _, lookup, finish⟩ := step rest
        obtain ⟨hpair, rfl⟩ := (pure_ok_iff ..).mp finish
        cases hpair
        obtain ⟨response, _, seen, done⟩ := step lookup
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp done
        exact ⟨a, owners, policy, bytes, scope, response, _, reserved, rfl,
          ScopeOwners.selected h, allowed, pool_trace initial, encoding,
          qualified, rfl, probe, seen⟩
  · obtain ⟨_, _, bad, _⟩ := step opened
    exact (throw_ok_false _ _ _ _ bad).elim

/-- Validation with the gateway's quota rules. -/
public def ValidatedQuota (config : Config) (authorities : Array String) (managed : Bool)
    (configured : Quota) : Prop :=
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
  beginOpen : Token
  /-- Return of the reopen call. -/
  endOpen : Token
  /-- The existing assignment was recovered without provisioning. -/
  opened : recoverAssigned execute ⟨a, some policy⟩ beginOpen = .ok backend endOpen
  /-- The listener route used by the gateway. -/
  endpoint : IO Grpc.Endpoint
  /-- Client address resolution. -/
  resolve : Hydra.Transport.Grpc.AddressResolver

variable {a : Allocation}

public def Site.pin (site : Site a) : Assignment := ⟨a, some site.policy⟩

public def Site.client (site : Site a) : Port :=
  Grpc.client site.pin.binding site.endpoint site.resolve

public def Site.handler (site : Site a) : Port :=
  Grpc.restrictScopes site.owners.allows site.backend

/-- Pair a particular client Ensure with its handler and the protected writer
position. Physical call pairing and SQL result fidelity are external evidence. -/
public def Site.Write (site : Site a) (prior : List Command) (cmd : Command) (s t : Token) : Prop :=
  ∃ bytes server, RegisterExchange site.pin.binding cmd ⟨site.handler, bytes, server⟩
    site.endpoint site.resolve s t ∧
    ∀ answer w, site.execute (Transfer.write site.pin cmd) false server = .ok answer w →
      Transfer.Decision site.pin prior cmd answer

/-- A fresh reply puts the accepted run at this exact position under the selected owner. -/
public theorem Site.Write.accepted {site : Site a} {prior : List Command} {cmd : Command}
    {s t : Token} {run : Raw} (paired : site.Write prior cmd s t)
    (observed : site.client.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission
      cmd.candidate s = .ok (.accepted run) t) :
    site.owners.allows cmd.call.address.1 = true ∧
    (recover a (prior ++ [cmd])).history cmd.call.address = some run := by
  obtain ⟨bytes, server, exchange, provider⟩ := paired
  obtain ⟨_, _, sent, _⟩ := exchange.transferred
  have allowed := (GrpcObservation.Scoped.register (plan := site.owners)
    (backend := site.backend) exchange.admitted sent).1
  have matchesPort : Corresponds site.handler server (registry a (recover a prior)) cmd := by
    intro reply finish act
    unfold handler at act
    rw [(GrpcObservation.Scoped.delegated allowed site.backend).1] at act
    exact Transfer.compared site.opened provider _ _ act
  exact ⟨allowed, (exchange.accepted matchesPort observed).1⟩

/-- The replacement's lookup is paired with the actual applied read prefix. -/
public def Site.Read (site : Site a) (view : List Command) (scope trigger : ByteArray) (s t : Token) : Prop :=
  ∃ u v, Lookup.Exchange site.pin.binding scope trigger site.handler site.endpoint site.resolve u v s t ∧
    ∀ answer w, site.execute (Transfer.read site.pin scope trigger) true u = .ok answer w →
      Transfer.Point site.pin view scope trigger answer

/-- The guarded lookup returns the run at the applied prefix under the selected owner. -/
public theorem Site.Read.applied {site : Site a} {view : List Command} {scope trigger : ByteArray}
    {s t : Token} (paired : site.Read view scope trigger s t) :
    site.owners.allows scope = true ∧
    site.client.lookup scope trigger s =
      .ok ((recover a view).history (scope, trigger)) t := by
  obtain ⟨u, v, exchange, provider⟩ := paired
  obtain ⟨_, sent, _⟩ := exchange.transferred
  have allowed := (GrpcObservation.Scoped.lookup (plan := site.owners)
    (backend := site.backend) exchange.valid sent).1
  obtain ⟨answer, act, observed⟩ := exchange.client
  unfold handler at act
  rw [(GrpcObservation.Scoped.delegated allowed site.backend).2.1] at act
  rw [Transfer.applied site.opened provider _ act] at observed
  exact ⟨allowed, observed⟩

/-- The registration writer protects the accepted position before exposure.
The read uses a serving cut of the very same provisioned history. -/
public structure RegistrationHistory (old next : Site a) (prior : List Command) (cmd : Command)
    (view : List Command) where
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
  steps : Relation.ReflTransGen (Provision a)
    (some (old.pin.binding, before)) (some (next.pin.binding, after))
  /-- The lookup reads a prefix served by this epoch. -/
  served : after.CanServe epoch view

variable {Context Principal Worker Work Resource : Type}
  {policy : Policy Context Principal Worker Work Resource}

/-- The independent pool history has two projections. The actual first grant
is represented in both. The replacement reads at a common later cut, with the
same operation still current. The observed dispatch and charge must come from
this cut. Transaction and projection fidelity are provider premises. -/
public structure ChargeHistory (policy : Policy Context Principal Worker Work Resource)
    (p q : Producer) (x z w : Token) where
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
public theorem ChargeHistory.continuous {p q : Producer} {x z w : Token}
    (h : ChargeHistory policy p q x z w) (same : p.grant = q.grant)
    {assignment m n} (reserved : (Producer.store p).reserve p.grant.key x = .ok () m)
    (granted : (Producer.store p).grant p.grant.key p.grant.operation p.grant.request m =
      .ok (.grant (.recorded (.granted assignment))) n) :
    h.dispatch = ⟨p.grant.operation, p.grant.request.claimant, assignment, p.grant.request.descriptor⟩ ∧
    (p.grant.key, assignment) ∈ h.rows ∧
    ∀ cut, Relation.ReflTransGen (Step policy) h.issued cut →
      Relation.ReflTransGen (Step policy) cut h.current →
      (p.grant.key, assignment) ∈ cut.reservation.held := by
  obtain ⟨entry, first⟩ := h.recorded assignment m n reserved granted
  have retained := GrantRecovery.State.records_survive_steps h.advanced entry
  have pending := h.pending
  have latest := h.latest
  have charged := h.charged
  rw [← same] at pending latest charged
  have active := h.later.pending_dispatch_authority _ pending
  simp [GrantRecovery.State.pendingDispatch, GrantRecovery.State.currentRecord, active, latest, retained] at pending
  obtain ⟨eq, dispatch⟩ := pending
  rw [← eq] at charged
  refine ⟨by rw [eq]; exact dispatch.symm, charged, ?_⟩
  intro cut before after
  by_contra gone
  apply no_regrant policy (p.grant.key, assignment) _ before gone after ((h.faithful _).mp charged)
  simp [h.initial, first, Authorized.Entry.assignment]

public def command (scope : Scope) (token : String) (force : Bool) (candidate : ByteArray) : Command :=
  ⟨⟨(scopeBytes scope, token.toUTF8), forceBytes force⟩, candidate⟩

/-- Pair the Ensure reached by the gateway after its actual miss and resolution
with the protected command. Physical pairing is an assumption of this trace. -/
public def Site.Origin (old : Site a) (service : DurableService) (scope : Scope) (token : String)
    (force : Bool) (s t : Token) (prior : List Command) (candidate : ByteArray) : Prop :=
  ∀ m n offered run,
    old.client.lookup (scopeBytes scope) token.toUTF8 s = .ok none m →
    service.Candidate scope offered m n →
    old.client.ensure (scopeBytes scope) token.toUTF8 (forceBytes force) offered n =
      .ok (.accepted run) t →
    offered = candidate ∧ old.Write prior (command scope token force candidate) n t

/-- Fresh gateway success implies an accepted command after the empty lookup. -/
public theorem Site.Origin.stored {old : Site a} {service : DurableService} {scope : Scope}
    {token : String} {force : Bool} {s t : Token} {prior : List Command} {candidate : ByteArray}
    {run : Raw} (paired : old.Origin service scope token force s t prior candidate)
    (seen : Recorded service old.client scope token force false run s t) :
    old.owners.allows (scopeBytes scope) = true ∧
    (recover a (prior ++ [command scope token force candidate])).history
      (scopeBytes scope, token.toUTF8) = some run := by
  rcases seen.2 with ⟨_, contradiction⟩ | ⟨m, n, offered, miss, found, sent, _⟩
  · cases contradiction
  obtain ⟨rfl, exchange⟩ := paired m n offered run miss found sent
  exact exchange.accepted sent

/-- Reconstruct the registry assignment with the actual producer store. -/
public def Site.Pinned (site : Site a) (p : Producer) (pin : Assignment) : Prop :=
  ∃ ledger, (Producer.store p).lineage = some ledger ∧
    Assignment.qualified a ⟨ledger.identity, ScopeOwners.bind (some site.owners)
      (Quota.policy site.configured)⟩ = .ok pin

/-- A replacement gateway serving one protected scoped registration through
a reopened listener recovers its direct producer grant. The independent pool
observations must belong to a single protected charged history. -/
public theorem replay {old next : Site a} {service replacement : DurableService}
    {scope : Scope} {token : String} {force : Bool} {s t u v : Token} {receipt : DurableReceipt}
    {prior view : List Command} {candidate : ByteArray} {pool other : Pool}
    {authority endpoint budget authority' endpoint' budget' result} {p q : Producer}
    {i j k l x y z w : Token}
    (valid : ¬ token.trimAscii.isEmpty = true)
    (uses : service.Uses old.client)
    (accepted : service.register scope token force s = .ok (.accepted receipt false) t)
    (origin : old.Origin service scope token force s t prior candidate)
    (history : RegistrationHistory old next prior (command scope token force candidate) view)
    (attached : replacement.Uses next.client)
    (lookup : next.Read view (scopeBytes scope) token.toUTF8 u v)
    (prepared : pool.forRun authority endpoint receipt budget i = .ok p j)
    (initialPin : (Producer.store p).lineage = some old.lineage)
    (started : p.start x = .ok result y)
    (resumed : other.forRun authority' endpoint' receipt budget' k = .ok q l)
    (resumedPin : (Producer.store q).lineage = some next.lineage)
    (charge : ChargeHistory policy p q x z w) :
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
        Relation.ReflTransGen (Step policy) cut charge.current →
        (p.grant.key, assignment) ∈ cut.reservation.held := by
  obtain ⟨_, seen, _⟩ := register_recorded uses accepted
  obtain ⟨allowed, observed⟩ := lookup.applied
  have owner := ScopeOwners.unique history.common (origin.stored seen).1 allowed
  have authorized : Authorized a next.policy next.policy next.pin.binding := ⟨rfl, rfl⟩
  obtain ⟨pin, _, retried, evaluator, grant, opened, assignment, m, n, reserved, issued, read⟩ :=
    independent_reopen (original := old.policy) valid uses accepted
      (fun _ call => (origin.stored call).2) history.protectedCalls history.steps
      authorized history.served attached observed prepared started
      (fun d m n r g => charge.first.lookupGrantReceipt_recorded _ _ _ _
        (charge.recorded d m n r g).1) charge.advanced resumed charge.read
  have samePin : next.pin = old.pin := by simp [Site.pin, pin]
  exact ⟨owner, pin.symm, ⟨_, initialPin, old.qualified⟩,
    ⟨_, resumedPin, by rw [← samePin]; exact next.qualified⟩, retried, evaluator, grant, opened,
    assignment, m, n, reserved, issued, read, charge.continuous grant reserved issued⟩

end Hydra.Web.Jobsets.EvaluationAdmission.Scoped
