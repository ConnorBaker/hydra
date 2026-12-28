module

public import HydraElasticitySchedulerPostgresLaws.WarmPool.PostgresHostGroup
import all HydraElasticitySchedulerPostgresLaws.WarmPool.PostgresHostGroup

/-! A caller of group expansion needs more than a longer roster. Can a
new member actually take work, with the earlier fleet still accounted for? -/

namespace Hydra.Controller.SchedulerPostgresHost.Group

open Hydra.WP Hydra.Completion ResourceReservedPostgres
open Hydra.Agent (WorkerInstance)
open Hydra.Agent.Recovery
open Hydra.Agent.Control (DispatchHandle)
open NamedEvaluationMaterialization.Postgres
open Lean (Json toJson)

/-- A positive grant delta with an empty independent observation cannot
satisfy the standby contract. In fact a correct winner on *another*
claimant does not suffice either. -/
public theorem StandbyReadback.advanced {cut gate grants held launch directory generation saved
    submitted later charges psql cfg loss resume available expected}
    (readback : StandbyReadback cut gate grants held launch directory generation saved submitted
      later charges psql cfg loss resume available expected)
    {crash binding archived activated}
    (exit : loss crash binding archived activated) (online : available (resume crash))
    (advanced : binding.generation < generation crash binding.claimant) :
    ∃ s reply t d, submitted s binding ∧ activateGroupMember psql cfg binding s = .ok reply t ∧
      let (u, v) := cut s t
      d ∈ expected crash u ∧ d.claimant = binding.claimant ∧
      (grants v).pendingDispatch d.key = some d.dispatch ∧ (grants v).latest d.key = some d.operation ∧
      ∃ row ∈ held v, row.call.handle row.assignment = d := by
  obtain ⟨_, _, _, _, _, _, recover⟩ := readback _ _ _ _ exit
  obtain ⟨s, reply, t, _, _, sent, _, _, ok, evidence⟩ := recover online
  cases h : cut s t with
  | mk u v =>
    rw [h] at evidence
    obtain ⟨_, _, _, _, _, _, le, le', _, _, _, _, _, _, _, _, inventory, exact, _⟩ := evidence
    obtain ⟨d, listed, who⟩ := (inventory.resolve_left (fun same =>
      (Nat.ne_of_lt (advanced.trans_le (le.trans le'))) same.1.symm)).2
    obtain ⟨pending, charged⟩ := exact d listed
    refine ⟨s, reply, t, d, sent, ok, ?_⟩
    rw [h]
    exact ⟨listed, who, pending, (GrantRecovery.State.pending_iff_record.mp pending).2.1, charged⟩

/-- OPEN, positive acceptance on one supplied run. Start with an elected
barrier fleet, a charged neighbour, a valid fresh child for the expanded
lane and enough residual capacity. No competing mutations or faults;
the listener serves the opened worker and its configured instance, the
preflight passes and the new action is paused before completion. `intent`
is the supervisor's closed-slot witness; `archive` is its durable write
of the checked binding and charge inventory; `saved` is independent
readback. `between a b z` ranges over **all** protected cuts from a through
b, endpoints included. `migration` selects the before/after images of the
managed commit inside this `expandGroup` call. GroupExpansion.MigrationCut
must use these same writer images and receipt, not a second run. `claimCut`
is the actual admission invocation inside the preflight-wrapped Start.

The early grant must be refused, the later grant and Start must succeed.
Absent activation metadata cannot establish acceptance. Old grants may be superseded or terminal.
Their holds migrate by resource name, not by column number. -/
public def ExpandedAdmission {Output : Type}
    (psql : System.FilePath) (expansion : GroupExpansion.Config) (lane : Fin expansion.lanes.size)
    (cfg : GroupHostConfig) (member : HostMember) (actor : WorkerInstance)
    (item : RealizationHandoff.SelectedIntent) (call : Decision.Call)
    (boundary : Hydra.Agent.ExecutionAuthority.ManagedExecution UInt64 UInt64 String Output)
    (preflight : DispatchHandle → IO Bool)
    (intent : World → UInt64 → Option (WorkerInstance × Nat))
    (archive : ActivationBinding → Finset HeldPage.Row → IO Unit)
    (saved : World → UInt64 → String → Option (ActivationBinding × Finset HeldPage.Row))
    (migration claimCut : World → World → World × World) (between : World → World → World → Prop)
    (gate : World → UInt64 → ActivationState) (generation : World → UInt64 → Nat)
    (directory : World → ExecutorDirectory.Snapshot ExecutorDirectory.Address)
    (grants : World → GrantRecovery.State UInt64 UInt64 String)
    (held charges : World → Finset HeldPage.Row)
    (launch : World → DispatchHandle → Permission × Option RetainedManagedClaim)
    (s : World) : Prop :=
  let throughout := fun a b (P : World → Prop) => P a ∧ P b ∧ ∀ z, between a b z → P z
  let who := member.claimant
  let fleet := cfg.toWarmFleet
  let route := fleet.route who
  let endpoint : NamedRealizationConsumer.Route := ⟨who, member.host, member.port, member.timeoutMs⟩
  let tx := (cfg.postgres.connection psql).transaction
  let input := expansion.lanes[lane]
  let limits := GroupExpansion.sortLimits expansion.realizationResourceLimits
  let d := call.handle 0
  let id := boundary.identity d
  let token := mintActivationToken who 1 actor
  cfg.validate = .ok () ∧ cfg.workerActivationBarrier = some true ∧ cfg.allowReopen = true ∧
  cfg.members.find? (·.claimant == who) = some member ∧ member.drainRequested = false ∧
  member.expectedWorker = some actor ∧ cfg.resourceLimits = limits ∧
  cfg.claimants = input.rule.placements.map (·.claimant) ∧ who ∈ cfg.claimants ∧
  call.request.claimant = who ∧ call.request.expected = none ∧
  (grants s).authority call.key = .unknown ∧ (∀ op, (grants s).records (call.key, op) = none) ∧
  ∃ old, input.receipt.getObjValAs? ScheduledConfig.Config "managedWarmQueue" = .ok old ∧
    old.destination.ledger = cfg.postgres ∧ old.destination.registry = cfg.postgres ∧
    old.destination.ledgerHistory = cfg.history ∧ old.destination.pool = cfg.pool ∧
    old.wireHistory = cfg.wireHistory ∧ old.scope = cfg.scope ∧
    let prior := old.rule.placements.map (·.claimant)
    let oldLimits := GroupExpansion.sortLimits old.destination.resourceLimits
    let dest := { old.destination with resourceLimits := limits }
    let queue := { old with destination := dest, rule := input.rule }
    let reindex := GroupExpansion.reindexChargeVector (oldLimits.map (·.name)) (limits.map (·.name))
    let carry := (held s).image fun r => { r with charges := reindex r.charges }
    GroupExpansion.validateLimitsExpansionWith old.destination.resourceLimits
      expansion.realizationResourceLimits expansion.allowNewResourceNames = .ok (oldLimits, limits) ∧
    who ∉ prior ∧ charges s = held s ∧
    (∃ r ∈ held s, ∃ n, some n ∈ r.charges ∧ 0 < n) ∧
    (∀ r ∈ held s, r.call.request.claimant ∈ prior ∧
      chargeVector oldLimits r.call.request.descriptor = .ok r.charges) ∧
    ∃ demand, chargeVector limits call.request.descriptor = .ok demand ∧
      let row : HeldPage.Row := ⟨call, 0, demand⟩
      Fits limits (insert row carry) ∧ (∃ n, some n ∈ demand ∧ 0 < n) ∧
      ∃ result expanded receipts updated seeded seeds checked,
        GroupExpansion.expandGroup psql expansion (fun lim => (NamedPlacement.encodeOffer lim).validateRule)
          s = .ok result expanded ∧
        result.getObjValAs? (Array Json) "lanes" = .ok receipts ∧ receipts[lane.val]? = some updated ∧
        updated.getObjValAs? ScheduledConfig.Config "managedWarmQueue" = .ok queue ∧
        let (u, v) := migration s expanded
        between s expanded u ∧ between u expanded v ∧ held u = held s ∧ held v = carry ∧
        grants u = grants s ∧ grants v = grants s ∧ gate v who = {} ∧ generation v who = 0 ∧
        (∀ r ∈ carry, chargeVector limits r.call.request.descriptor = .ok r.charges) ∧
        WarmPool.Postgres.Managed.hasActivationBarrier tx expanded = .ok true seeded ∧
        readActivationRows tx #[who] seeded = .ok seeds checked ∧
        seeds[who]? = some ⟨0, none, false, none, none, none, none, none⟩ ∧
        ∃ history a registry b c inputs i enrolled pool o reserved opened w supervisor ready,
          dest.open psql #[] .managedWarm false checked = .ok history a ∧
          history.config.pin.identity = cfg.history ∧ history.config.limits = limits ∧
          PostgresRealizationRegistration.openWith tx DurableQueue.firstRealization
            DurableQueue.lastRealization a = .ok registry b ∧ registry.ensure item b = .ok (.registered call.key) c ∧
          DurableQueue.PostgresAdmission.Enrollment.retainRegistered tx history.config queue.rule item call.key c =
            .ok inputs enrolled ∧ (inputs i).call = call ∧ (inputs i).intent = item ∧
          WarmPool.Postgres.Managed.reopen tx fleet who enrolled = .ok pool o ∧
          pool.store.reserve call.key o = .ok () reserved ∧
          WarmPool.Postgres.Managed.reopenScoped tx fleet who reserved = .ok opened w ∧
          opened.openWorker actor boundary w = .ok supervisor ready ∧
          throughout v ready (fun z => gate z who = {} ∧ generation z who = 0) ∧
          intent ready who = some (actor, 0) ∧
          let worker := supervisor.worker.withLaunchCheck preflight
          ∃ registered r report x members observed binding y blocked seen refused,
            registerGroupMember psql cfg who actor true ready = .ok registered r ∧
            gate r who = (gate v who).reopen who actor ∧
            inspectGroup psql cfg r = .ok report x ∧
            report.getObjValAs? (Array Json) "members" = .ok members ∧
            members.find? (fun j => (j.getObjValAs? UInt64 "claimant").toOption == some who) = some observed ∧
            observed.getObjVal? "readyForLaunch" = .ok (.bool false) ∧
            observed.getObjValAs? ActivationBinding "activationBinding" = .ok binding ∧
            binding = ⟨cfg.pool, cfg.history, cfg.wireHistory, cfg.scope, who, actor, member.host, member.port,
              0, (directory x).revision (.realization who), token⟩ ∧
            (directory x).lookup (.realization who) = some ⟨actor, ⟨member.host, member.port⟩, false⟩ ∧
            archive binding carry x = .ok () y ∧ saved y who token = some (binding, carry) ∧
            GroupFleet.queryGroupRouteStatuses tx fleet #[endpoint] y = .ok blocked seen ∧
            blocked[who]? = some (.disabled, some actor) ∧
            pool.store.grant call.key call.operation call.request seen = .ok .reservationRefused refused ∧
            ∃ activated active serving eligible granted dispatched bound started journal claimed t,
              activateGroupMember psql cfg binding refused = .ok activated active ∧
              activated = toJson (⟨false, cfg.pool, cfg.history, cfg.wireHistory, cfg.scope, who, actor,
                member.host, member.port, 0, 0, binding.directoryRevision, token⟩ : ActivationOutcome) ∧
              (gate r who).activateFresh actor member.host member.port 0 binding.directoryRevision token
                0 binding.directoryRevision = some (gate active who) ∧
              GroupFleet.queryGroupRouteStatuses tx fleet #[endpoint] active = .ok serving eligible ∧
              serving[who]? = some (.serving, some actor) ∧
              pool.store.grant call.key call.operation call.request eligible =
                .ok (.grant (.recorded (.granted 0))) granted ∧
              pool.store.dispatch call.key granted = .ok (some d.dispatch) dispatched ∧
              worker.bind d dispatched = .ok .bound bound ∧ worker.start d bound = .ok .started started ∧
              (∃ p q, between bound started p ∧ preflight d p = .ok true q ∧ between p started q) ∧
              between bound started (claimCut bound started).1 ∧ between bound started (claimCut bound started).2 ∧
              (∃ h, opened.admission.claim actor ⟨d, h⟩ id (claimCut bound started).1 =
                .ok .acquired (claimCut bound started).2) ∧
              pool.journal.read d started = .ok .claimed journal ∧
              pool.readInstance d id journal = .ok (some actor) claimed ∧
              pool.claimAt route actor d id claimed = .ok .alreadyClaimed t ∧
              launch bound d = (.unrecorded, none) ∧ launch t d = (.claimed, some ⟨actor, .claimed, id, none⟩) ∧
              throughout s u (fun z => held z = held s) ∧
              throughout v active (fun z => held z = carry ∧ generation z who = 0) ∧
              throughout v t (fun z => carry ⊆ held z) ∧
              throughout r refused (fun z => gate z who = gate r who) ∧
              throughout x t (fun z => directory z = directory x) ∧
              throughout y t (fun z => saved z who token = some (binding, carry)) ∧
              throughout active t (fun z => Active (gate z who) actor ∧ gate z who = gate active who ∧
                (gate z who).activationToken = some token) ∧
              throughout reserved active (fun z => grants z = (grants s).reserve call.key) ∧
              throughout granted t (fun z => held z = insert row carry ∧ generation z who = 1 ∧
                (grants z).pendingDispatch call.key = some d.dispatch ∧
                (grants z) = ((grants active).grant call.key call.operation call.request).2) ∧
              throughout s t (fun z => charges z = held z ∧
                Hydra.Semantics.WithReceipts.Preserves (grants s).records (grants z).records ∧
                (∀ key, key ≠ call.key → (grants z).authority key = (grants s).authority key ∧
                  (grants z).latest key = (grants s).latest key) ∧
                (∀ peer ∈ prior, gate z peer = gate s peer ∧ generation z peer = generation s peer) ∧
                ∀ h, h ≠ d → launch z h = launch s h)

end Hydra.Controller.SchedulerPostgresHost.Group
