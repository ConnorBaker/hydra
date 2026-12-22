module

public import HydraElasticityLaws.WarmPool.Contraction
public import HydraElasticityLaws.HostCapacity
public import HydraElasticityKubernetesLaws.WarmPool.Readiness
public import HydraElasticitySystemdLaws.WarmPool
public import HydraElasticityFilesLaws.Elasticity.Planning.Baseline.Relay.Publication
public import HydraElasticityPostgresLaws.Elasticity.WarmPool.Postgres.Supervisor
public import HydraElasticitySchedulerPostgresLaws.WarmPool.PostgresHostGroup

/-!
# Warm-pool correspondence

Compose warm-pool contraction fences, Kubernetes rebind/readmission checks,
fixed-host systemd comparisons, elastic host-capacity intent superseding,
multi-host PostgreSQL group safety, managed supervisor settlement/proposal
effects, and baseline relay publication proofs.
-/

namespace Hydra.Controller.WarmPool.Correspondence

open Hydra.Agent (WorkerInstance)
open Hydra.Controller.HostCapacity (State)
open Hydra.Controller.SchedulerPostgresHost.Group
  (decideMemberAction)
open Hydra.Controller.WarmPool.Contraction
  (Closing GateMove Separated SlotMove quiet separated_iff)
open Hydra.Controller.WarmPool.History (Gate NoABA)
open Hydra.WorkerExecution (Phase)
open Hydra.WP (World)

/-- Under a non-reusing version history and guarded gate moves, a closed idle
gate remains closed with no outstanding phase until the conditional zero
commit, and any closing turn observed before a version change is fenced
against every later comparison. -/
public theorem contraction_fences_delayed_zero
    {I : Type} {gate : Gate} {version : Nat → String}
    {read close commit first later : Nat}
    {phase : I → Nat → Option Phase} {held : I → Nat → Bool}
    (ordered : read ≤ close) (last : close ≤ commit)
    (closed : (gate close).observation = false)
    (idle : ∀ a, held a close = false)
    (matched : version read = version commit)
    (unique : NoABA version)
    (writers : ∀ i < commit, GateMove gate version close i)
    (empty : ∀ a, phase a 0 = none ∧ held a 0 = false)
    (moves : ∀ a i, i < commit →
      SlotMove (gate i).observation (phase a i) (held a i) (phase a (i + 1)) (held a (i + 1)))
    {ledger : Ledger} {provider : Provider} {worker : Worker} {grace : Nat}
    {clock : IO Nat} {since : Option Idle} {s w : World} {d : Demand} {view : View}
    (turn : Closing ledger provider grace clock worker since s w d view)
    (inspected : version read = view.version)
    (leFirst : read ≤ first) (leLater : first ≤ later)
    (changed : version first ≠ version later) :
    (∀ i, close ≤ i → i ≤ commit → (gate i).observation = false ∧
      ∀ a p, phase a i = some p → ¬ p.outstanding) ∧
    (reconcile ledger provider grace clock worker since s =
      (provider.set worker.claimant view.version false >>= fun _ =>
        pure (none, Action.scaledDown) : IO _) w ∧
     ∀ c ≥ later, view.version ≠ version c) :=
  ⟨quiet ordered last closed idle matched unique writers empty moves,
   turn.fenced inspected leFirst ((separated_iff version).mpr unique first later leLater changed)⟩

/-- A charged Kubernetes activation after a Pod change reads distinct
Deployment/inventory snapshots, issues a version-advancing refresh patch that
fences older conditional writes under `NoABA`, and reopens only the newly
verified `Running`/`Ready=True` Pod; on fixed-host systemd, a protected
`Comparison` pins the encoded version, installation identity, and claimant. -/
public theorem kubernetes_rebind_and_systemd_stop
    {config : Kubernetes.Config} {target : Kubernetes.Target}
    {history scope : String} {p : Provider} {a b s t : World}
    {ledger : Ledger} {worker : Worker} {clock : IO Nat} {since : Option Idle}
    {grace now : Nat} {d : Demand} {first : View} {i : WorkerInstance}
    {u v w : World}
    (created : Kubernetes.provider config history scope target a = .ok p b)
    (demand : ledger.observe worker.claimant s = .ok d u)
    (tick : clock u = .ok now v)
    (read : p.observe worker.claimant v = .ok first w)
    (charged : d.charged = true)
    (serving : first.serving = some i)
    (different : d.admitted ≠ some i)
    (hot : Kubernetes.HotCache a w first.version)
    (reconciled : reconcile ledger p grace clock worker since s = .ok (none, .activated) t)
    {fromVersion toVersion : String} {sa sb ss st : World}
    {version : Nat → String} {cutFirst cutLater : Nat}
    (issued : Kubernetes.ReissuedAt config history scope target fromVersion sa sb ss st toVersion)
    (vBefore : version cutFirst = fromVersion)
    (vAck : version cutLater = toVersion)
    (vOrdered : cutFirst ≤ cutLater)
    (unique : NoABA version)
    {sc : Systemd.Config} {expected : String} {sv : Lifecycle.Version} {ys yt : World}
    (cmp : Systemd.Comparison sc expected sv ys yt) :
    (target.claimant = worker.claimant ∧
      ∃ doc rev list x fresh y next revision pods j,
        Kubernetes.Reads config target doc list rev v w ∧
        Kubernetes.decode config history scope target doc rev (some list) = .ok first ∧
        Kubernetes.Eligible config target list i ∧
        p.set worker.claimant first.version true w = .ok () x ∧
        Kubernetes.Reissued config history scope target first.version a b w x ∧
        p.observe worker.claimant x = .ok fresh y ∧
        Kubernetes.Reads config target next pods revision x y ∧
        Kubernetes.decode config history scope target next revision (some pods) = .ok fresh ∧
        fresh.desired = true ∧ fresh.version ≠ first.version ∧
        Kubernetes.Eligible config target pods j ∧ fresh.serving = some j ∧
        ledger.reopen worker.claimant j y = .ok () t) ∧
    Separated version cutFirst cutLater ∧
    (Systemd.encode sv = expected ∧
      sv.value.installation = (Lean.toJson (sc.installation, sc.unit)).compress ∧
      sv.value.claimant = sc.claimant) :=
  ⟨Kubernetes.charged_rebind created demand tick read charged serving different hot reconciled,
   issued.separated vBefore vAck vOrdered unique,
   cmp.version⟩

/-- Superseding an elastic host-capacity intent rejects late receipts and
membership proofs tagged with the prior intent across all later transitions,
while the multi-host group controller never closes a held slot, never reopens
without a confirmed live instance, and reopens an unheld non-draining slot
only for a verified live worker. -/
public theorem host_capacity_and_group_safety
    {Pool Host : Type*} [DecidableEq Pool]
    {before next after : State Pool} {ticket : HostCapacity.Intent Pool} {desired : Nat}
    (changed : before.replace ticket desired = some next)
    (steps : Relation.ReflTransGen State.Step next after)
    (host : Host)
    (allowReopen allowDrain drainRequested : Bool)
    (admitted live : Option WorkerInstance)
    (directoryMatches : Bool)
    (actor : WorkerInstance) (hne : admitted ≠ some actor) :
    (after.acknowledge before.intent = none ∧
      after.verify (⟨before.intent, host⟩ : HostCapacity.Member Pool Host) = none) ∧
    decideMemberAction allowReopen allowDrain drainRequested admitted true live directoryMatches ≠
      .closeIdle ∧
    decideMemberAction allowReopen allowDrain drainRequested admitted false none directoryMatches ≠
      .reopen ∧
    decideMemberAction true allowDrain false admitted false (some actor) directoryMatches =
      .reopen :=
  ⟨State.superseded changed steps host,
   SchedulerPostgresHost.Group.held_never_closed
     allowReopen allowDrain drainRequested admitted live directoryMatches,
   SchedulerPostgresHost.Group.unconfirmed_live_never_reopens
     allowReopen allowDrain drainRequested admitted false directoryMatches,
   SchedulerPostgresHost.Group.reopen_admits_verified_worker
     allowDrain admitted actor directoryMatches hne⟩

/-- A positive managed warm-pool supervisor settlement requires the exact
claimant match and a retirement reread, a proposed completion receipt binds
to the exact permission read and store call, and every relay-published
baseline pair passed both replay/age checks within the 65,536-byte limit
before an atomic file rename. -/
public theorem supervisor_settlement_and_baseline_publication
    {Output : Type} {route : Hydra.Agent.NamedAuthority.Route}
    {actor : WorkerInstance} {opened : Postgres.Managed.ScopedPool route}
    {boundary : Hydra.Agent.ExecutionAuthority.ManagedExecution UInt64 UInt64 String Output}
    {supervisor : Postgres.Managed.Supervisor route Output}
    {pool : Postgres.Managed.Pool}
    {release check : Hydra.Agent.Control.DispatchHandle → IO Bool}
    {h : Hydra.Agent.Control.DispatchHandle}
    {s0 t0 s1 t1 : World}
    (effects : Postgres.Managed.Effects opened actor boundary supervisor pool release)
    (settled : (supervisor.worker.withLaunchCheck check).settle h s0 = .ok (.settled true) t0)
    {classify : Except IO.Error Output → IO (Option (Hydra.Completion.Evidenced.Decision ByteArray))}
    {decision receipt}
    (proposed : (supervisor.worker.withLaunchCheck check).complete h classify s1 =
      .ok (.proposed decision (.ok receipt)) t1)
    {cfg : Planning.Baseline.Relay.Config}
    {read : IO (Option Planning.Baseline.Pair)}
    {pair : Planning.Baseline.Pair} {rs rt : World}
    (pubOk : Planning.Baseline.Relay.relayOnce cfg read rs = .ok (some pair) rt) :
    (h.dispatch.claimant = route.claimant ∧ ∃ u v, Postgres.Managed.RetiredRelease pool h u v) ∧
    (h.dispatch.claimant = route.claimant ∧ ∃ reply u v p,
      classify reply u = .ok (some decision) v ∧
      Postgres.Managed.Resolved pool h decision receipt p v t1) ∧
    (pair.encode.compress.toUTF8.size ≤ 65536 ∧
      ∃ previous receiptCut finalCut path u v,
        Planning.Baseline.Relay.accepts cfg.meter.toPolicy previous pair receiptCut ∧
        Planning.Baseline.Relay.accepts cfg.meter.toPolicy previous pair finalCut ∧
        IO.FS.rename path cfg.meter.sample u = .ok () v) := by
  obtain ⟨_, _, _, published⟩ := Planning.Baseline.Relay.publication pubOk
  exact ⟨effects.settled settled, effects.proposed proposed, published.checks⟩

end Hydra.Controller.WarmPool.Correspondence
