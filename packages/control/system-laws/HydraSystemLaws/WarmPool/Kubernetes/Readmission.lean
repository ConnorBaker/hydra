module

public import HydraElasticityKubernetesLaws.WarmPool.Readiness
public import HydraElasticityLaws.Protocol.WarmPool
public import HydraElasticitySession.Protocol.WarmPool
public import HydraFoundationProof.WP
import HydraSemantics.FencedCell

/-! A delayed scale-to-zero command and a charged activation can come from
different clients. Relate their observations on one Deployment to a
backend-neutral guarded gate ledger enrollment and publication, before any
physical deletion. -/

namespace Hydra.Controller.WarmPool.Kubernetes

open Hydra.Agent
open Hydra.WP Std.WP
open Hydra.Semantics.FencedCell (Cell)

/-- Backend-neutral contract for a guarded gate ledger (SQLite, PostgreSQL, etc.)
that pins an enrollment epoch and checks claimant membership on `reopen`. -/
public structure ReopenLedger where
  /-- Backend configuration / locator type. -/
  Config : Type
  /-- Open a pinned ledger handle for a scope and claimant roster. -/
  openLedger : Config → String → Array UInt64 → IO Ledger
  /-- Proof witness that `reopen` executed an epoch-guarded update at `prior + 1`
  for an enrolled claimant in `roster`. -/
  GuardedReopen : Config → String → Array UInt64 → UInt64 → WorkerInstance →
    World → World → World → World → Nat → Prop
  /-- Every successful `openLedger` + `ledger.reopen` satisfies `GuardedReopen`. -/
  guarded_reopen : ∀ {cfg scope roster ledger who uid start opened call done},
    openLedger cfg scope roster start = .ok ledger opened →
    ledger.reopen who uid call = .ok () done →
    ∃ prior, GuardedReopen cfg scope roster who uid start opened call done prior

open Hydra.Protocol.WarmPool (endpoint Message network)

variable {R : ReopenLedger} {cfg : R.Config} {scope : String}
  {roster : Array UInt64} {ledger : Ledger} {start opened call done : World}
  {config : Config} {target : Target} {history : String} {worker : Worker}
  {p : Provider} {a b s t u v w : World} {d : Demand} {first fresh : View}
  {clock : IO Nat} {grace now : Nat} {since idle : Option Idle}

/-- Process and database evidence for one charged activation. The serving
UID is the one from the second inventory. The first may differ. -/
@[expose] public def Readmission (R : ReopenLedger) (cfg : R.Config)
    (config : Config) (history scope : String) (target : Target)
    (roster : Array UInt64)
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
  R.GuardedReopen cfg scope roster worker.claimant uid start opened call done prior ∧
  ∀ store : Protocol.WarmPool.Store, ∃ final,
    let messages := Protocol.WarmPool.activation worker d first fresh uid
    network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
      ∀ role, final.net role = .nil

/-- Extract the conditional hot reissue, fresh eligible Pod and the
epoch-guarded update of that very Pod from a successful installed turn. -/
public theorem readmission {i : WorkerInstance}
    (installed : R.openLedger cfg scope roster start = .ok ledger opened)
    (created : provider config history scope target a = .ok p b)
    (demand : ledger.observe worker.claimant s = .ok d u)
    (tick : clock u = .ok now v) (read : p.observe worker.claimant v = .ok first w)
    (charged : d.charged = true) (serving : first.serving = some i)
    (different : d.admitted ≠ some i) (hot : HotCache a w first.version)
    (ok : reconcile ledger p grace clock worker since s = .ok (idle, .activated) t) :
    ∃ fresh uid call prior, Readmission R cfg config history scope target roster worker
      d first fresh uid start opened a b v w call t prior := by
  obtain ⟨key, initial, revision, list, x, fresh, y, doc, rev, pods, uid, reads, firstDoc, eligible, _, issued, _,
      docs, parsed, desired, changed, ready, active, reopened⟩ :=
    charged_rebind created demand tick read charged serving different hot ok
  obtain ⟨prior, applied⟩ := R.guarded_reopen installed reopened
  exact ⟨fresh, uid, y, prior, key, charged,
    ⟨initial, list, revision, i, reads, firstDoc, eligible, serving, different⟩,
    ⟨x, issued, doc, pods, rev, docs, parsed, ready⟩, desired, changed, active, applied,
    Protocol.WarmPool.trace _⟩

/-- Project a fenced gate cell to the open bit used by the contraction history.
Retain epochs even while the gate is closed. -/
@[expose] public def gates (rows : Nat → Cell (Option WorkerInstance)) :
    History.Gate := fun n => ⟨(rows n).epoch, (rows n).observation.isSome⟩

end Hydra.Controller.WarmPool.Kubernetes
