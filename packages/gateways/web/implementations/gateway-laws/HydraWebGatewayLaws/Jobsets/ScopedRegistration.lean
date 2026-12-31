module

public import HydraQueue.NamedEvaluationMaterialization.Checkpoint
public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.InvocationAllocation
public import HydraWebGatewayLaws.Jobsets.SQLiteLoopback
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraRegistryRpcLaws.JobsetRunRegistry.History
public import HydraRegistryStorageLaws.JobsetTransfer
public import HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraRegistryRpcLaws.JobsetRunRegistry.Observation
import all HydraWeb.Jobsets.EvaluationAdmission
import all HydraWeb.Bootstrap
meta import HydraWeb.Bootstrap
import all HydraWeb.Runtime.NamedPublication

/-! Native loopback gateway registration and replay across independently opened,
scoped registration and admission authorities. -/

namespace Hydra.Web.Jobsets.EvaluationAdmission.Scoped

open Hydra.Controller.JobsetRunRegistry Hydra.Controller.PostgresJobsetRunRegistry
open Hydra.Controller.JobsetRunRegistry.GrpcObservation
open Hydra.Protocol.JobsetRegistration Hydra.Protocol.JobsetRegistration.AllocationHistory
open Hydra.Completion Hydra.ExecutionAuthority DurableService Hydra.WP

local notation "Command" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray
local notation "Raw" => Run ByteArray ByteArray
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Port" => Registry ByteArray ByteArray ByteArray ByteArray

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
private def Site.Write (site : Site a) (prior : List Command) (cmd : Command) (s t : World) : Prop :=
  ∃ bytes server, RegisterExchange site.pin.binding cmd ⟨site.handler, bytes, server⟩
    site.endpoint site.resolve s t ∧
    ∀ answer w, site.execute (Transfer.write site.pin cmd) false server = .ok answer w →
      Transfer.Decision site.pin prior cmd answer

/-- A fresh reply puts the accepted run at this exact position under the selected owner. -/
private theorem Site.Write.accepted {site : Site a} {prior : List Command} {cmd : Command}
    {s t : World} {run : Raw} (paired : site.Write prior cmd s t)
    (observed : site.client.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission
      cmd.candidate s = .ok (.accepted run) t) :
    site.owners.allows cmd.call.address.1 = true ∧
    (recover a (prior ++ [cmd])).history cmd.call.address = some run := by
  obtain ⟨_, server, exchange, provider⟩ := paired
  have allowed : site.owners.allows cmd.call.address.1 := by
    obtain ⟨_, invocation⟩ := exchange
    obtain ⟨_, sent, _⟩ := invocation.transferred
    exact (GrpcObservation.Scoped.invoked (plan := site.owners) (backend := site.backend) invocation.admitted sent).1
  have delegated := GrpcObservation.Scoped.delegated allowed site.backend
    (.register cmd.call.address.2 cmd.call.submission cmd.candidate)
  exact ⟨allowed, (exchange.accepted (fun _ _ act =>
    Transfer.compared site.opened provider _ _ ((congrFun delegated server).symm.trans act)) observed).1⟩

/-- The replacement's lookup is paired with the actual applied read prefix. -/
public def Site.Read (site : Site a) (view : List Command) (scope trigger : ByteArray) (s t : World) : Prop :=
  ∃ u v, Grpc.Exchange site.pin.binding scope (.lookup trigger) site.handler site.endpoint site.resolve u v s t ∧
    ∀ answer w, site.execute (Transfer.read site.pin scope trigger) true u = .ok answer w →
      Transfer.Point site.pin view scope trigger answer

/-- The guarded lookup returns the run at the applied prefix under the selected owner. -/
private theorem Site.Read.applied {site : Site a} {view : List Command} {scope trigger : ByteArray}
    {s t : World} (paired : site.Read view scope trigger s t) :
    site.owners.allows scope = true ∧
    site.client.lookup scope trigger s = .ok ((recover a view).history (scope, trigger)) t := by
  obtain ⟨u, v, exchange, provider⟩ := paired; obtain ⟨_, sent, _⟩ := exchange.transferred
  have allowed := (GrpcObservation.Scoped.invoked (plan := site.owners) (backend := site.backend) exchange.admitted sent).1
  obtain ⟨answer, act, observed⟩ := exchange.client fun _ _ => trivial
  rw [handler, GrpcObservation.Scoped.delegated allowed site.backend] at act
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
private theorem ChargeHistory.continuous {p q : Producer} {x z w : World}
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
private theorem Site.Origin.stored {old : Site a} {service : DurableService} {scope : Scope}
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

namespace HydraWebGateway.ManagedWarm

open Hydra.Controller.JobsetRunRegistry Hydra.Controller.NamedEvaluationMaterialization.Postgres
open ScheduledConfig (RangePin)

/-- Every two distinct occurrences in an accepted portfolio sharing an original
or successor journal, or a realization ledger, have disjoint allocations. -/
public def PortfolioSeparated : Prop :=
  ∀ (members : Array Member), validPortfolioMembers members →
  members.toList.Pairwise fun a b => ∀ (pa pb : RangePin) (x y : Assignment),
    ((∃ id ∈ a.journals, id ∈ b.journals) ∨
      a.config.destination.ledgerHistory = b.config.destination.ledgerHistory) →
    a.config.evaluator.invocationRange = some pa → b.config.evaluator.invocationRange = some pb →
    pa.assignment = .ok x → pb.assignment = .ok y →
    Disjoint (Set.Icc x.allocation.first x.allocation.last) (Set.Icc y.allocation.first y.allocation.last)

public theorem portfolio_separated : PortfolioSeparated := by
  intro ms valid
  have all := (Bool.and_eq_true_iff.mp valid).2
  rw [List.all_groupByKey_iff (fun _ => rfl)] at all
  let bucket (k : Domain × String) (hk : k.1 = .journal ∨ k.1 = .ledger) := by
    have ok := all k
    let group := ((ms.toList.flatMap Member.domains).filter (fun e => e.1 == k)).map Prod.snd
    have checked : RangePin.shared (group.map (·.config.evaluator.invocationRange)) := by
      change compatible k.1 group at ok
      match group with
      | [] | [_] => rfl
      | _ :: _ :: _ =>
        rcases hk with hk | hk <;> rw [hk] at ok
        · exact ok
        · exact (Bool.and_eq_true_iff.mp ok).2
    have pairs := (List.pairwise_and_iff.mp ((RangePin.shared_iff _).mp checked)).1
    unfold group at pairs
    rw [List.pairwise_map, List.pairwise_map, List.pairwise_filter, List.pairwise_flatMap] at pairs
    exact pairs.2
  rw [List.pairwise_iff_forall_sublist]
  intro a b earlier p q x y shared ha hb hx hy
  obtain ⟨k, kind, one, two⟩ : ∃ k : Domain × String, (k.1 = .journal ∨ k.1 = .ledger) ∧
      (k, a) ∈ a.domains ∧ (k, b) ∈ b.domains := by
    rcases shared with ⟨id, one, two⟩ | same
    · exact ⟨(.journal, id), Or.inl rfl, by simp [Member.domains, one], by simp [Member.domains, two]⟩
    · exact ⟨(.ledger, b.config.destination.ledgerHistory), Or.inr rfl,
        by simp [Member.domains, same], by simp [Member.domains]⟩
  have pair := (bucket k kind).forall_sublist earlier _ one _ two (by simp) (by simp)
  apply (RangePin.apart_disjoint hx hy _).2.2
  simpa only [ha, hb, Option.map_some, Option.some.injEq, ne_eq] using pair

-- Isolate the actual preflight, not subsequent service opening or provisioning.
#guard Id.run do
  let plan (first second : String) : Array InvocationRange := #[⟨first, 1, 10⟩, ⟨second, 11, 20⟩]
  let a : RangePin := ⟨"A", plan "A" "B"⟩
  let b : RangePin := ⟨"B", a.ranges⟩
  let swapped : RangePin := ⟨"B", plan "B" "A"⟩
  let interval (p : RangePin) := p.assignment.toOption.map fun x => (x.allocation.first, x.allocation.last)
  let history (label : String) (pin : Option RangePin) : ScheduledConfig.History :=
    let target := Hydra.Sql.Postgres.ServiceTarget.mk label "services"
    ⟨target, target, label ++ "-eval", label ++ "-build", label, "pool", #[], none, pin⟩
  let member (label : String) (p : RangePin) : Option Member := do
    let c : Config := ⟨history label (some p), history "shared" none, "wire", "scope",
      ⟨"worker", 0, 1, #[]⟩, ⟨"shared", "profile", ["ci"], "out", "store", "store", #[]⟩, none⟩
    let remote ← (Hydra.Web.Jobsets.RemoteConfig.check {
      registry := .postgres none (.target c.evaluator.registry) }).toOption
    return ⟨"p", label, remote, c, false, none, true, none⟩
  let some firstA := member "a" a | return false
  let some duplicate := member "b" a | return false
  let some next := member "b" b | return false
  let some crossed := member "b" swapped | return false
  let pair (m : Member) := validPortfolioMembers #[firstA, m]
  let journalOnly := {crossed with config.destination := history "other" none, config.wireHistory := "other"}
  let authority (ch : Char) := "hydra-journal-v1:" ++ String.ofList (List.replicate 64 ch)
  let .ok peer := Hydra.Evaluator.JournalAuthority.parse (authority 'a') | return false
  let .ok extra := Hydra.Evaluator.JournalAuthority.parse (authority 'b') | return false
  let left := {firstA with successor := some ⟨peer, none⟩}
  let right := {journalOnly with config.rule.authority := authority 'c', successor := some ⟨peer, none⟩}
  let separated := {right with successor := some ⟨extra, none⟩}
  let accepts (x y : Member) := validPortfolioMembers #[x, y]
  -- A/B/A across X, X+Y, Y is legal. Sharing is not transitive. Adding X
  -- to the last lane must nevertheless detect the nonadjacent collision.
  let lane (label : String) (pin : RangePin) (id : String) : Option Member := do
    let m ← member label pin
    return { m with
      config.destination := history ("dest-" ++ label) none
      config.wireHistory := label, config.rule.authority := id }
  let some first := lane "d1" a peer.val | return false
  let some both := lane "d2" b peer.val | return false
  let middle := {both with successor := some ⟨extra, none⟩}
  let some last := lane "d3" a extra.val | return false
  let conflict := #[first, middle, {last with successor := some ⟨peer, none⟩}]
  unless validPortfolioMembers #[first, middle, last] && !validPortfolioMembers conflict &&
      !validPortfolioMembers #[{ first with config.destination := history "d1" none }] &&
      !validPortfolioMembers conflict.reverse && RangePin.shared [none] &&
      !RangePin.shared [some a, some { b with ranges := a.ranges.reverse }] &&
      !RangePin.shared [some a, some { b with owner := "missing" }] do return false
  return !accepts left right && !accepts right left && accepts left separated &&
    accepts left {right with config.evaluator.invocationRange := some b} &&
    !accepts left {separated with config.rule.authority := peer.val} &&
    !accepts {left with config.rule.authority := extra.val} separated &&
    !pair duplicate && pair next && !pair crossed && !pair journalOnly &&
    !pair {crossed with config.rule.authority := "other"} && pair {journalOnly with config.rule.authority := "other"} &&
    interval a == some (1, 10) && interval b == some (11, 20) && interval swapped == interval a

/-- Misplaced mode flags are configuration errors, before any history opens. -/
public def NestedModeRefusal : Prop := ∀ {raw : Lean.Json} {fields}, raw.getObj? = .ok fields →
    (fields.contains "managedSuccessor" || fields.contains "groupedManaged") → ∀ s : Hydra.WP.World,
    readQueue raw s = .error (IO.userError (if fields.contains "managedSuccessor" then
      "set managedSuccessor at the top level" else "set groupedManaged at the top level")) s

public theorem readQueue_nested : NestedModeRefusal := by
  intro raw fields object nested s
  open Hydra.WP in
  unfold readQueue; rw [EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨object, rfl⟩)]
  unfold Hydra.Web.Runtime.NamedPublication.rejectNestedManagedKeys
  cases hm : fields.contains "managedSuccessor" <;> simp_all [EIO.bind_throw_eq]

open Hydra.Controller Hydra.Completion Hydra.Evaluator Hydra.WP Hydra.Web.Jobsets

/-- The original winner with a delivered child: a terminal success gives
positive fallback even without a live journal, but the same child with a
pending parent and no disposition cannot. -/
public def OriginalSettlement : Prop :=
  ∀ (link : ManagedWarm.GroupLink) render trigger id call (view : ResourceReservedPostgres.Decision.View) winner,
    view.winner = some winner → winner.row.assignment = 0 → ∀ s : World,
    let read := ledgerSettledEvaluationOf link render trigger id true call view
    (view.entry = .terminal 0 .succeeded → read s = .ok (some ⟨.succeeded, none⟩) s) ∧
    (view.entry = .pending (some 0) → ∀ t,
      ledgerAbandonedEvaluationOf link.evaluator call view s = .ok none t → read s = .ok none t)

public theorem original_settlement : OriginalSettlement := by
  intro link render trigger id call view winner saved original s
  simp only [ledgerSettledEvaluationOf, saved, original, beq_self_eq_true, ↓reduceIte]
  constructor <;> intro state <;> simp [state, EIO.pure_eq]

/-- **Open adapter refinement.** For the named protected histories at each
IO cut, including interleavings during publication or takeover, associate a
grouped observation with the exact trigger, winner, delivery and status.
`cursor`, `delivery`, `retainedPolicy` and `migration` come from independent
committed rows, not SQL success flags. Only a terminal parent may rely on a
historical ticket. The chain check witnesses its provenance; the terminal
fallback itself does not re-read or re-decode the ticket. -/
public def GroupedReadRefinement (run : DurableReceipt)
    (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (raw : JobsetRunRegistry.Run ByteArray ByteArray) (parentHistory childHistory : String)
    (ledger : World → GrantRecovery.State UInt64 UInt64 String)
    (children : World → Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray)
    (cursor : World → Key → UInt64 → Option NamedEvaluationMaterialization.Checkpoint.Position)
    (delivery : World → Key → Option (ByteArray × Key))
    (retainedPolicy : World → String → Prop) (migration : World → Lean.Json → Prop) : Prop :=
  ∀ (link : ManagedWarm.GroupLink), link.evaluator.config.pin.identity = parentHistory →
    link.destination.config.pin.identity = childHistory →
    ∀ placement id target receiver gateway observer s t,
    groupedQueue link registry.lookup placement id target receiver run s = .ok (gateway, observer) t →
    ∀ grant rows a b attempt c source d,
    gateway.evaluation run a = .ok (some (grant, rows)) b →
    gateway.evaluationAttempt run b = .ok attempt c → gateway.evaluationSource run c = .ok source d →
    let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
    let actual := attempt.getD run.attempt
    let binding := source.getD run.binding.producer.reportSource
    let trigger : Scheduled.Trigger := ⟨(Lean.toJson run.scope).compress, run.triggerId.toUTF8, raw⟩
    (∃ w, registry.lookup trigger.scope.toUTF8 trigger.token s = .ok (some raw) w) ∧
    raw.attempt = run.attempt ∧ raw.request = run.request ∧
    (∃ request work, (ledger t).records (key, grant.operation) = some ⟨request, .granted grant.assignment⟩ ∧
      RemoteEvaluationWork.NamedCapacity.interpret request.descriptor = .ok work ∧
      work.attempt = actual ∧ work.authority = grant.authority ∧ work.source = binding ∧
      work.profile = run.binding.producer.profile ∧ work.requiresAuthority ∧
      ((grant.assignment = 0 ∧ attempt = none ∧ source = none ∧ work.authority = id.val) ∨
       (grant.assignment = 1 ∧ work.attempt.invocation = key.request ∧ run.attempt.number < work.attempt.number ∧
        ∃ peer, target = some peer ∧ peer.val = work.authority ∧ peer.val ≠ id.val))) ∧
    rows.size ≤ 1 ∧ (∀ row ∈ rows, ∃ item drv outputs,
      (children t).bindings item.origin = some ⟨item.ordinal, item.evidence, row.2⟩ ∧
      NamedQueue.citedReportAt run grant.authority grant.operation grant.assignment actual binding item =
        .ok (drv, outputs) ∧ row.1 = {item with evidence := WorkEvidence.encode drv outputs}) ∧
    (∀ u v status, gateway.abandonedEvaluation run u = .ok (some status) v →
      status.status = .failed ∧ grant.assignment = 0 ∧ (ledger v).latest key = some grant.operation ∧
      (ledger v).authority key = .terminal 0 .cancelled) ∧
    (∀ u v status, gateway.settledEvaluation run u = .ok (some status) v →
      (ledger v).latest key = some grant.operation ∧
      match status.status with
      | .failed => (ledger v).authority key = .terminal grant.assignment .failed ∨
          (ledger v).authority key = .terminal grant.assignment .cancelled
      | .succeeded =>
        let terminal := (ledger v).authority key = .terminal grant.assignment .succeeded
        if grant.assignment = 0 then terminal ∧ (rows.size = 1 ∨
          ∃ n, cursor v key grant.operation = some ⟨n, some ⟨n, .completed⟩⟩)
        else ∃ bytes child original decoded applicable view winner x y expected z q,
          delivery v key = some (bytes, child) ∧ original.call.key = key ∧ original.authority = id.val ∧
          original.assignment = 0 ∧ (ledger v).records (key, original.call.operation) =
            some ⟨original.call.request, .granted 0⟩ ∧
          Scheduled.proposalAt link trigger id placement.claimant x = .ok (original.call, expected) y ∧
          (let e := link.evaluator
           ∃ w, ResourceReservedPostgres.Decision.read e.readTx e.config.pin e.config.pool e.config.limits
             original.call .ordinary z = .ok view w) ∧
          ledgerSettledEvaluationOf link (NamedPlacement.encodeOffer link.destination.config.limits)
            trigger id rows.isEmpty.not original.call view q = .ok (some status) v ∧
          view.receipt = some (.recorded (.granted 0)) ∧ view.winner = some winner ∧ winner.row.assignment = 1 ∧
          winner.row.call = decoded.receipt.successor ∧ decoded.receipt.original = original ∧
          Successor.Selection.decode applicable (NamedPlacement.encodeOffer applicable.destination.config.limits)
            trigger original bytes = .ok decoded ∧
          decoded.receipt.successor.key = key ∧ decoded.receipt.successor.operation = grant.operation ∧
          (ledger v).records (key, grant.operation) = some ⟨decoded.receipt.successor.request, .granted 1⟩ ∧
          decoded.suffix.attempt = actual ∧ decoded.suffix.source = binding ∧
          (children v).bindings decoded.selection.registered.origin = some
            ⟨decoded.selection.registered.ordinal, decoded.selection.registered.evidence, child⟩ ∧
          ((view.entry = .terminal 1 .succeeded ∧ terminal ∧
            (applicable = link ∨ ∃ chain hist prior w,
              GroupExpansion.historicalChain (link.evaluator.readTx · true) (link.destination.writer · true)
                (Hydra.Sql.encodeBlob link.policyBytes) prior = .ok chain w ∧ hist ∈ chain ∧
              applicable = { link with rule := hist.oldRule, destination := { link.destination with
                config := { link.destination.config with limits := hist.oldLimits } } } ∧
              hist.oldPolicy = Hydra.Sql.encodeBlob applicable.policyBytes ∧ retainedPolicy v hist.oldPolicy ∧
              migration v (Lean.toJson hist) ∧
              Relation.ReflTransGen (fun older newer => ∃ edge ∈ chain,
                migration v (Lean.toJson edge) ∧ retainedPolicy v edge.oldPolicy ∧
                edge.oldPolicy = older ∧ edge.newPolicy = newer)
                hist.newPolicy (Hydra.Sql.encodeBlob link.policyBytes))) ∨
           (view.entry = .pending (some 1) ∧ applicable = link ∧
             ∃ n, decoded.suffix.terminal = some ⟨n, .completed⟩))
      | _ => False)

/-- A terminal decision needs the delivery join, not a current-policy
re-decode. The pending path really must decode and find a completed seal
under the current policy, even if an old policy would accept the ticket. -/
public def SuccessorFallback : Prop :=
  ∀ (link : ManagedWarm.GroupLink) render trigger id child call (view : ResourceReservedPostgres.Decision.View) winner,
    view.winner = some winner → winner.row.assignment = 1 →
    let read := ledgerSettledEvaluationOf link render trigger id child call view
    (view.entry = .terminal 1 .succeeded → ∀ render' trigger' id',
      read = ledgerSettledEvaluationOf link render' trigger' id' child call view) ∧
    (view.entry = .pending (some 1) → ∀ s t, read s = .ok (some ⟨.succeeded, none⟩) t →
      ∃ bytes decoded n,
        Successor.Selection.decode link render trigger ⟨call, 0, id.val⟩ bytes = .ok decoded ∧
        decoded.suffix.terminal = some ⟨n, .completed⟩)

public theorem successor_fallback : SuccessorFallback := by
  intro link render trigger id child call view winner saved assignment
  simp only [ledgerSettledEvaluationOf, saved, assignment, beq_self_eq_true, ↓reduceIte]
  constructor
  · intro state; simp [state]
  · intro state s t read
    simp [state] at read
    obtain ⟨raw, _, _, rest⟩ := EIO.bind_ok read
    split at rest; · cases (EIO.pure_ok rest).1
    cases h : Hydra.Sql.decodeBlob raw with
    | none => rw [h] at rest; cases (EIO.pure_ok rest).1
    | some bytes =>
      rw [h] at rest; dsimp only at rest
      cases decode : Successor.Selection.decode link render trigger ⟨call, 0, id.val⟩ bytes with
      | error => rw [decode] at rest; cases (EIO.pure_ok rest).1
      | ok result =>
        rw [decode] at rest; dsimp only at rest
        cases terminal : result.suffix.terminal with
        | none => rw [terminal] at rest; cases (EIO.pure_ok rest).1
        | some marker =>
          rw [terminal] at rest; dsimp only at rest
          split at rest; swap; · cases (EIO.pure_ok rest).1
          rename_i completed
          exact ⟨_, _, marker.reportCount, decode, by rw [terminal, ← completed]⟩

end HydraWebGateway.ManagedWarm
