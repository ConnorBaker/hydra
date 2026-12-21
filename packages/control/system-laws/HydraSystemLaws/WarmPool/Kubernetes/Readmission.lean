module

public import HydraElasticityKubernetesLaws.WarmPool.Readiness
public import HydraElasticitySQLite.WarmPool
public import HydraElasticitySession.Protocol.WarmPool
import all HydraElasticitySQLite.WarmPool
import all HydraWorkerRecoverySQLite.Recovery.WarmSQLite
import HydraCompletionSQLite.History
import HydraSemantics.FencedCell
public import HydraFoundationProof.WP
public import HydraElasticityLaws.Protocol.WarmPool

/-! A delayed scale-to-zero command and a charged activation can come from
different clients. Relate their observations on one Deployment to the named
gate's enrollment and publication, before any physical deletion. -/

namespace Hydra.Controller.WarmPool.Kubernetes

open Hydra.Agent Hydra.Agent.Recovery.WarmSQLite Hydra.Completion Hydra.Completion.SQLiteHistory
open Hydra.WP Std.WP
open Hydra.Semantics.FencedCell (Cell)

/-- The two SQLite commands share a pinned ledger and absolute database.
The worker update uses the epoch requested by this enrollment and the
exact instance passed to the reopening call. -/
public def GuardedReopen (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (scope : String) (roster : Array UInt64) (who : UInt64) (uid : WorkerInstance)
    (start opened call done : World) (prior : Nat) : Prop :=
  roster.contains who = true ∧
  ∃ path a b raw c,
    absoluteDatabasePath database start = .ok path a ∧
    let query := queryPinned lineage sqlite path
    checkGates query scope roster a = .ok () b ∧
    query previous b = .ok raw c ∧ raw.toNat? = some prior ∧
    query (enroll scope roster prior) c = .ok "1" opened ∧
    query (reopen scope who (prior + 1) uid) call = .ok "1" done

variable {sqlite database : System.FilePath} {lineage : LedgerLineage} {scope : String}
  {roster : Array UInt64} {ledger : Ledger} {start opened call done : World}

/-- Read back the issuing epoch from the installed adapter, without
assuming that an arbitrary successful ledger callback checked ownership. -/
public theorem guarded_reopen {who : UInt64} {uid : WorkerInstance}
    (installed : SQLite.openLedger sqlite database lineage scope roster start = .ok ledger opened)
    (openedGate : ledger.reopen who uid call = .ok () done) :
    ∃ prior, GuardedReopen sqlite database lineage scope roster who uid start opened call done prior := by
  unfold SQLite.openLedger at installed
  change (SQLite.openScaler sqlite database lineage scope roster >>= fun scaler => pure scaler.ledger : IO Ledger) start = .ok ledger opened at installed
  obtain ⟨scaler, _, inst, projected⟩ := EIO.bind_ok installed
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok projected
  unfold SQLite.openScaler at inst; dsimp +zetaHave only at inst
  split at inst
  · obtain ⟨path, a, absolute, h1⟩ := EIO.bind_ok inst
    obtain ⟨⟨⟩, b, gates, h2⟩ := EIO.bind_ok h1
    obtain ⟨raw, c, prev, h3⟩ := EIO.bind_ok h2
    cases parsed : raw.toNat? with
    | none => rw [parsed] at h3; exact (EIO.throw_ok_absurd h3).elim
    | some prior =>
      rw [parsed] at h3; obtain ⟨ok, _, enrolled, h4⟩ := EIO.bind_ok h3
      split at h4
      · cases beq_iff_eq.mp ‹_›; obtain ⟨rfl, rfl⟩ := EIO.pure_ok h4
        obtain ⟨reply, _, query, h5⟩ := EIO.bind_ok openedGate
        split at h5
        · cases beq_iff_eq.mp ‹_›; obtain ⟨_, rfl⟩ := EIO.pure_ok h5
          split at query
          · exact ⟨prior, ‹_›, path, a, b, raw, c, absolute, gates, prev, parsed, enrolled, query⟩
          · obtain ⟨_, _, bad, _⟩ := EIO.bind_ok query; exact (EIO.throw_ok_absurd bad).elim
        · exact (EIO.throw_ok_absurd h5).elim
      · obtain ⟨_, _, bad, _⟩ := EIO.bind_ok h4; exact (EIO.throw_ok_absurd bad).elim
  · obtain ⟨_, _, thrown, _⟩ := EIO.bind_ok inst; exact (EIO.throw_ok_absurd thrown).elim

open Hydra.Protocol.WarmPool (endpoint Message network)
open Contraction (GateMove)

variable {config : Config} {target : Target} {history : String} {worker : Worker}
    {p : Provider} {a b s t u v w : World} {d : Demand} {first fresh : View}
    {clock : IO Nat} {grace now : Nat} {since idle : Option Idle}

/-- Process and database evidence for one charged activation. The serving
UID is the one from the second inventory. The first may differ. -/
@[expose] public def Readmission (config : Config) (history scope : String) (target : Target)
    (sqlite database : System.FilePath) (lineage : LedgerLineage) (roster : Array UInt64)
    (worker : Worker) (d : Demand) (first fresh : View) (uid : WorkerInstance)
    (start opened a b v w call done : World) (prior : Nat) : Prop :=
  target.claimant = worker.claimant ∧
  d.charged = true ∧
  (∃ doc pods revision i, Reads config target doc pods revision v w ∧
    decode config history scope target doc revision (some pods) = .ok first ∧
    Eligible config target pods i ∧ first.serving = some i ∧ d.admitted ≠ some i) ∧
  (∃ x, Reissued config history scope target first.version a b w x ∧
    ∃ doc pods revision, Reads config target doc pods revision x call ∧
      decode config history scope target doc revision (some pods) = .ok fresh ∧
      Eligible config target pods uid) ∧
  fresh.desired = true ∧ fresh.version ≠ first.version ∧ fresh.serving = some uid ∧
  GuardedReopen sqlite database lineage scope roster worker.claimant uid start opened call done prior ∧
  ∀ store : Protocol.WarmPool.Store, ∃ final,
    let messages := Protocol.WarmPool.activation worker d first fresh uid
    network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
      ∀ role, final.net role = .nil

/-- Extract the conditional hot reissue, fresh eligible Pod and the
epoch-guarded update of that very Pod from a successful installed turn. -/
public theorem readmission {i : WorkerInstance} (installed : SQLite.openLedger sqlite database lineage scope roster start = .ok ledger opened)
    (created : provider config history scope target a = .ok p b) (demand : ledger.observe worker.claimant s = .ok d u)
    (tick : clock u = .ok now v) (read : p.observe worker.claimant v = .ok first w) (charged : d.charged = true)
    (serving : first.serving = some i) (different : d.admitted ≠ some i) (hot : HotCache a w first.version)
    (ok : reconcile ledger p grace clock worker since s = .ok (idle, .activated) t) :
    ∃ fresh uid call prior, Readmission config history scope target sqlite database lineage roster worker d first fresh uid
      start opened a b v w call t prior := by
  obtain ⟨key, initial, revision, list, x, fresh, y, doc, rev, pods, uid, reads, firstDoc, eligible, _, issued, _,
      docs, parsed, desired, changed, ready, active, reopened⟩ := charged_rebind created demand tick read charged serving different hot ok
  obtain ⟨prior, applied⟩ := guarded_reopen installed reopened
  exact ⟨fresh, uid, y, prior, key, charged, ⟨initial, list, revision, i, reads, firstDoc, eligible, serving, different⟩,
    ⟨x, issued, doc, pods, rev, docs, parsed, ready⟩, desired, changed, active, applied, Protocol.WarmPool.trace _⟩

/-- Project the named SQLite binding to the open bit used by the
contraction history. Retain epochs even while the gate is closed. -/
@[expose] public def gates (rows : Nat → Cell (Option WorkerInstance)) :
    History.Gate := fun n => ⟨(rows n).epoch, (rows n).observation.isSome⟩

/-- On a valid active row, a stale command changes zero rows even if its
requested Pod already matches. The reply distinguishes this case. -/
@[expose] public def guardedUpdate (row : Cell (Option WorkerInstance)) (owner : Nat)
    (uid : WorkerInstance) : Cell (Option WorkerInstance) × String :=
  if owner = row.epoch then (⟨row.epoch, some uid⟩, "1") else (row, "0")

variable {uid : WorkerInstance} {prior : Nat}
    {rows : Nat → Cell (Option WorkerInstance)} {versions : Nat → String}
    {read close install before ready commit : Nat}

end Hydra.Controller.WarmPool.Kubernetes
