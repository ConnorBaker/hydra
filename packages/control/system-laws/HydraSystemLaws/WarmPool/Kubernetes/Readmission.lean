module

public import HydraElasticityKubernetesLaws.Directory.WarmPool.Kubernetes.Rebind
public import HydraElasticitySQLite.WarmPool
public import HydraElasticitySession.Protocol.WarmPool
import all HydraElasticitySQLite.WarmPool
import all HydraWorkerRecoverySQLite.Recovery.WarmSQLite
import HydraCompletionSQLite.History
import all HydraAuthority.Fencing
import HydraFoundationProof.WP
public import HydraElasticityLaws.Protocol.WarmPool

/-! A delayed scale-to-zero command and a charged activation can come from
different clients. Relate their observations on one Deployment to the named
gate's enrollment and publication, before any physical deletion. -/

namespace Hydra.Controller.WarmPool.Kubernetes

open Hydra.Agent Hydra.Agent.Recovery.WarmSQLite Hydra.Completion Hydra.Completion.SQLiteHistory
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : Token}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

/-- The two SQLite commands share a pinned ledger and absolute database.
The worker update uses the epoch requested by this enrollment and the
exact instance passed to the reopening call. -/
public def GuardedReopen (sqlite database : System.FilePath) (lineage : LedgerLineage)
    (scope : String) (roster : Array UInt64) (who : UInt64) (uid : WorkerInstance)
    (start opened call done : Token) (prior : Nat) : Prop :=
  roster.contains who = true ∧
  ∃ path a b raw c,
    absoluteDatabasePath database start = .ok path a ∧
    let query := queryPinned lineage sqlite path
    checkGates query scope roster a = .ok () b ∧
    query previous b = .ok raw c ∧ raw.toNat? = some prior ∧
    query (enroll scope roster prior) c = .ok "1" opened ∧
    query (reopen scope who (prior + 1) uid) call = .ok "1" done

variable {sqlite database : System.FilePath} {lineage : LedgerLineage} {scope : String}
  {roster : Array UInt64} {ledger : Ledger} {start opened call done : Token}

/-- Read back the issuing epoch from the installed adapter, without
assuming that an arbitrary successful ledger callback checked ownership. -/
public theorem guarded_reopen {who : UInt64} {uid : WorkerInstance}
    (installed : SQLite.openLedger sqlite database lineage scope roster start = .ok ledger opened)
    (openedGate : ledger.reopen who uid call = .ok () done) :
    ∃ prior, GuardedReopen sqlite database lineage scope roster who uid start opened call done prior := by
  unfold SQLite.openLedger at installed
  change (SQLite.openScaler sqlite database lineage scope roster >>= fun scaler =>
    pure scaler.ledger : IO Ledger) start = .ok ledger opened at installed
  obtain ⟨scaler, _, inst, projected⟩ := eio_bind_ok installed
  obtain ⟨rfl, rfl⟩ := eio_pure_ok projected
  unfold SQLite.openScaler at inst
  dsimp +zetaHave only at inst
  split at inst
  · obtain ⟨path, a, absolute, h1⟩ := eio_bind_ok inst
    obtain ⟨⟨⟩, b, gates, h2⟩ := eio_bind_ok h1
    obtain ⟨raw, c, prev, h3⟩ := eio_bind_ok h2
    cases parsed : raw.toNat? with
    | none => rw [parsed] at h3; exact (eio_throw_ok h3).elim
    | some prior =>
      rw [parsed] at h3
      obtain ⟨ok, t, enrolled, h4⟩ := eio_bind_ok h3
      split at h4
      · rename_i success
        have := beq_iff_eq.mp success
        subst ok
        obtain ⟨rfl, rfl⟩ := eio_pure_ok h4
        obtain ⟨reply, u, query, h5⟩ := eio_bind_ok openedGate
        split at h5
        · rename_i updated
          have := beq_iff_eq.mp updated
          subst reply
          obtain ⟨_, rfl⟩ := eio_pure_ok h5
          split at query
          · exact ⟨prior, by assumption, path, a, b, raw, c, absolute, gates, prev, parsed, enrolled, query⟩
          · obtain ⟨_, _, bad, _⟩ := eio_bind_ok query
            exact (eio_throw_ok bad).elim
        · exact (eio_throw_ok h5).elim
      · obtain ⟨_, _, bad, _⟩ := eio_bind_ok h4
        exact (eio_throw_ok bad).elim
  · obtain ⟨_, _, thrown, _⟩ := eio_bind_ok inst
    exact (eio_throw_ok thrown).elim

open Hydra.Protocol.WarmPool (endpoint Message network)
open Contraction (GateMove)

variable {config : Config} {target : Target} {history : String} {worker : Worker}
    {p : Provider} {a b s t u v w : Token} {d : Demand} {first fresh : View}
    {clock : IO Nat} {grace now : Nat} {since idle : Option Idle}

/-- Process and database evidence for one charged activation. The serving
UID is the one from the second inventory. The first may differ. -/
@[expose] public def Readmission (config : Config) (history scope : String) (target : Target)
    (sqlite database : System.FilePath) (lineage : LedgerLineage) (roster : Array UInt64)
    (worker : Worker) (d : Demand) (first fresh : View) (uid : WorkerInstance)
    (start opened a b v w call done : Token) (prior : Nat) : Prop :=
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
public theorem readmission {i : WorkerInstance}
    (installed : SQLite.openLedger sqlite database lineage scope roster start = .ok ledger opened)
    (created : provider config history scope target a = .ok p b)
    (demand : ledger.observe worker.claimant s = .ok d u)
    (tick : clock u = .ok now v) (read : p.observe worker.claimant v = .ok first w)
    (charged : d.charged = true) (serving : first.serving = some i)
    (different : d.admitted ≠ some i)
    (hot : HotCache a w first.version)
    (ok : reconcile ledger p grace clock worker since s = .ok (idle, .activated) t) :
    ∃ fresh uid call prior,
      Readmission config history scope target sqlite database lineage roster worker d first fresh uid
        start opened a b v w call t prior := by
  obtain ⟨key, initial, revision, list, x, fresh, y, doc, rev, pods, uid, reads, firstDoc, eligible, _, issued, _,
      docs, parsed, desired, changed, ready, active, reopened⟩ :=
    charged_rebind created demand tick read charged serving different hot ok
  obtain ⟨prior, applied⟩ := guarded_reopen installed reopened
  exact ⟨fresh, uid, y, prior, key, charged,
    ⟨initial, list, revision, i, reads, firstDoc, eligible, serving, different⟩,
    ⟨x, issued, doc, pods, rev, docs, parsed, ready⟩,
    desired, changed, active, applied, Protocol.WarmPool.trace _⟩

/-- Project the named SQLite binding to the open bit used by the
contraction history. Retain epochs even while the gate is closed. -/
@[expose] public def gates (rows : Nat → Fencing.State (Option WorkerInstance)) :
    History.Gate := fun n => ⟨(rows n).epoch, (rows n).observation.isSome⟩

/-- On a valid active row, a stale command changes zero rows even if its
requested Pod already matches. The reply distinguishes this case. -/
@[expose] public def guardedUpdate (row : Fencing.State (Option WorkerInstance)) (owner : Nat)
    (uid : WorkerInstance) : Fencing.State (Option WorkerInstance) × String :=
  if owner = row.epoch then (⟨row.epoch, some uid⟩, "1") else (row, "0")

variable {uid : WorkerInstance} {prior : Nat}
    {rows : Nat → Fencing.State (Option WorkerInstance)} {versions : Nat → String}
    {read close install before ready commit : Nat}

/-- Pair the successful commands with their atomic effects in one valid
row history. The grant can precede the reissue. The provider history must
describe the same Deployment UID for both clients. A comparison after the
second read cannot accept the old zero, even before the new gate commits. -/
public theorem Readmission.refines
    {other : Config} {old : Provider} {oldLedger : Ledger} {oldDemand : Demand} {oldView : View}
    {oldClock : IO Nat} {oldSince : Option Idle} {oldGrace : Nat}
    {a₀ b₀ s₀ w₀ x₀ : Token} {revision : String} {activation : Option String} {generation : Nat}
    (new : Readmission config history scope target sqlite database lineage roster worker d first fresh
      uid start opened a b v w call t prior)
    (created : provider other history scope target a₀ = .ok old b₀)
    (turn : Contraction.Closing oldLedger old oldGrace oldClock worker oldSince s₀ w₀ oldDemand oldView)
    (cached : ZeroCache a₀ w₀ x₀ oldView.version revision activation generation)
    (ordered : read ≤ close ∧ close ≤ install ∧ install < before ∧ before ≤ ready ∧ ready ≤ commit)
    (seen : versions read = oldView.version) (initial : versions before = first.version)
    (last : versions ready = fresh.version) (unique : History.NoABA versions)
    (epochs : Monotone fun n => (rows n).epoch)
    (counter : (rows install).epoch ≤ prior)
    (enrolled : rows (install + 1) = ⟨prior + 1, (rows install).observation⟩)
    (published : guardedUpdate (rows commit) (prior + 1) uid = (rows (commit + 1), "1")) :
    GateMove (gates rows) versions close install ∧
    GateMove (gates rows) versions close commit ∧
    (rows (commit + 1)).observation = some uid ∧
    (rows (commit + 1)).epoch = prior + 1 ∧
    ∃ exe args, ConfiguredClient other exe args ∧
      reconcile oldLedger old oldGrace oldClock worker oldSince s₀ =
        (sendZero exe args other history scope target oldView.version revision activation generation
          >>= fun _ => pure (none, Action.scaledDown) : IO _) x₀ ∧
      ∀ delivery ≥ ready, oldView.version ≠ versions delivery := by
  obtain ⟨key, _, _, _, desired, changed, serving, _, _⟩ := new
  obtain ⟨rc, ci, ib, br, rp⟩ := ordered
  have owner : prior + 1 ≤ (gates rows before).epoch := by
    have step := epochs (show install + 1 ≤ before from ib)
    simp only [enrolled] at step
    exact step
  have current : prior + 1 = (rows commit).epoch := by
    unfold guardedUpdate at published
    split at published
    · assumption
    · exact absurd (congrArg Prod.snd published) (show ("0" : String) ≠ "1" by decide)
  have result : rows (commit + 1) = ⟨prior + 1, some uid⟩ := by
    simpa [guardedUpdate, current] using (congrArg Prod.fst published.symm)
  refine ⟨.enroll (prior + 1) ?_, .reopen (prior + 1) before ready first fresh uid br rp owner
    (fun _ _ => ci.trans ib.le) initial.symm last.symm ?_ ?_, by rw [result], by rw [result], ?_⟩
  · simp [gates, enrolled, Fencing.State.install, Nat.max_eq_right (Nat.le_succ_of_le counter)]
  · simp [Contraction.request, desired, changed, serving]
  · simp [gates, result, Fencing.State.publish, current]
  obtain ⟨exe, args, configured, exactCall⟩ := closing_zero created key turn cached
  have apart := (Contraction.separated_iff versions).mpr unique before ready br
    (by rw [initial, last]; exact Ne.symm changed)
  exact ⟨exe, args, configured, exactCall, (turn.fenced seen (by omega) apart).2⟩

/-- A fresh grant behind a closed gate need not invalidate the old zero.
The matched comparison can precede a later authorized opening. -/
public theorem grant_before_fence :
    ∃ version, History.NoABA version ∧ History.Openings History.exampleGate version 1 7 ∧
      version 0 = version 2 ∧
      History.Step (History.exampleGate 1).observation none (some .held) ∧
      (History.exampleGate 2).observation = false ∧ (History.exampleGate 7).observation = true := by
  obtain ⟨version, unique, opens, same, _, closed, later⟩ := History.late_deletion
  exact ⟨version, unique, opens, same, History.later_launch.1, closed, later⟩

end Hydra.Controller.WarmPool.Kubernetes
