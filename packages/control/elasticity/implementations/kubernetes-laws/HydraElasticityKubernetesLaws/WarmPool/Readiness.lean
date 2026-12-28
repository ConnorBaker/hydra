module

public import HydraElasticityKubernetes.WarmPool
public import HydraFoundationProof.Config
public import HydraFoundationProof.WP
public import HydraElasticitySession.Protocol.WarmPool
public import HydraElasticityLaws.Protocol.WarmPool
public import HydraElasticityLaws.WarmPool.History
public import HydraElasticityLaws.WarmPool.Contraction
public import HydraWorkerLaws.Protocol.NamedAuthority
import all HydraElasticityKubernetes.WarmPool
import all HydraFoundationIo.Process
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import Std.Data.String.ToNat

/-! Readiness, incarnation turnover, launch pairing, and rebind laws for
Kubernetes warm-pool providers. -/

namespace Hydra.Controller.WarmPool.Kubernetes

open Lean
open Hydra.Agent (WorkerInstance)
open Hydra.Protocol.WarmPool
open Hydra.WP Std.WP

set_option experimental.vcgen true

section Readiness

/-- The selected Pod supplies the UID and both status checks. -/
public def Eligible (config : Config) (target : Target) (list : Json) (i : WorkerInstance) : Prop :=
  ∃ activation pod metadata status,
    selectedPod config target activation list = .ok pod ∧
    pod.getObjVal? "metadata" = .ok metadata ∧
    metadata.getObjValAs? String "uid" = .ok i.text ∧
    pod.getObjVal? "status" = .ok status ∧
    status.getObjValAs? String "phase" = .ok "Running" ∧ readyCondition status = .ok "True"

variable {config : Config} {target : Target} {i : WorkerInstance}

private theorem checked {activation : Option String} {list : Json}
    (ok : serving config target activation list = .ok i) : Eligible config target list i := by
  unfold serving at ok
  obtain ⟨pod, selected, a⟩ := Except.bind_ok ok
  obtain ⟨⟨status, metadata⟩, smEq, b⟩ := Except.bind_ok a
  obtain ⟨phase, phaseEq, c⟩ := Except.bind_ok b
  obtain ⟨ready, readyEq, d⟩ := Except.bind_ok c
  dsimp only at d
  split at d
  swap; · contradiction
  next tests =>
    simp only [Bool.and_eq_true, beq_iff_eq] at tests
    obtain ⟨rfl, rfl⟩ := tests
    obtain ⟨⟨name, uid⟩, idEq, parsed⟩ := Except.bind_ok d
    obtain ⟨podObj, rfl, fs, fm⟩ := Hydra.Config.decodeObj_pair_ok smEq
    unfold identity at idEq
    obtain ⟨⟨n0, u0⟩, pairEq, idEq⟩ := Except.bind_ok idEq
    dsimp only at idEq
    split at idEq; swap; · cases idEq
    cases idEq
    obtain ⟨metaObj, rfl, _, fu⟩ := Hydra.Config.decodeObj_pair_ok pairEq
    simp only [WorkerInstance.parse] at parsed
    split at parsed; swap; · contradiction
    cases parsed
    exact ⟨_, _, _, _, selected, Hydra.Config.field_getObjVal fm, Hydra.Config.field_getObjValAs fu,
      Hydra.Config.field_getObjVal fs, Hydra.Config.decodeObj_field_ok phaseEq, readyEq⟩

/-- Serving requires a selected Pod in the supplied inventory. -/
private theorem decode_serving {history scope : String} {deployment : Json} {revision : Option String}
    {resources : Option Json} {view : View}
    (ok : decode config history scope target deployment revision resources = .ok view)
    (live : view.serving = some i) :
    ∃ list, resources = some list ∧ Eligible config target list i := by
  unfold decode at ok
  obtain ⟨now, _, ok⟩ := Except.bind_ok ok
  unfold Observation.resolve at ok
  cases resources with
  | none => cases ok; contradiction
  | some list =>
    dsimp only at ok; split at ok
    · obtain ⟨j, found, ok⟩ := Except.bind_ok ok; cases ok; cases live; exact ⟨list, rfl, checked found⟩
    · contradiction

variable {history scope : String} {p : Provider} {a b s t : World}

/-- Adjacent successful Deployment and inventory calls through the configured client. -/
public def Reads (config : Config) (target : Target) (deployment list : Json)
    (revision : Option String) (s t : World) : Prop :=
  ∃ exe args, ∃ (last : IO.Ref (Option Observation))
      (pending : IO.Ref (Option (String × Observation))), ∃ previous now r u v w,
    config.client = .ok (exe, args) ∧
    (do last.set none : IO Unit) s = .ok () r ∧
    (do pending.swap none : IO (Option (String × Observation))) r = .ok previous u ∧
    revision = previous.map Prod.fst ∧
    invoke exe args #["get", "deployment/" ++ target.name] u = .ok deployment v ∧
    selected exe args target "pods,replicasets" v = .ok list w ∧
    (do last.set (some now) : IO Unit) w = .ok () t

private theorem provider_ok {config : Config} {history scope : String} {target : Target} {a b : World}
    {p : Provider} (created : provider config history scope target a = .ok p b) :
    ∃ exe args, ∃ (last : IO.Ref (Option Observation)),
      ∃ (pending : IO.Ref (Option (String × Observation))), ∃ r,
      config.client = .ok (exe, args) ∧
      (do IO.mkRef none : IO (IO.Ref (Option Observation))) a = .ok last r ∧
      (do IO.mkRef none : IO (IO.Ref (Option (String × Observation)))) r = .ok pending b ∧
      p.observe = (fun claimant => observe config history scope target exe args last pending claimant none) ∧
      p.set = setWorker config history scope target exe args last pending none := by
  apply Triple.of_ok created; unfold provider providerFor; vcgen; subst_vars
  exact ⟨exe, args, last, pending, _, ‹_›,
    BaseIO.toEIO_eq_ok.mpr ‹IO.mkRef none a = _›,
    BaseIO.toEIO_eq_ok.mpr ‹IO.mkRef none _ = _›, rfl, rfl⟩

/-- A serving observation uses the pinned claimant and obtains both
documents before returning the instance checked against them. -/
private theorem observed {claimant : UInt64} {view : View}
    (created : provider config history scope target a = .ok p b)
    (read : p.observe claimant s = .ok view t)
    (live : view.serving = some i) :
    target.claimant = claimant ∧ ∃ deployment revision list,
      Reads config target deployment list revision s t ∧
      decode config history scope target deployment revision (some list) = .ok view ∧
      Eligible config target list i := by
  obtain ⟨exe, args, last, pending, _, client, _, _, observer, _⟩ := provider_ok created
  rw [observer] at read
  unfold observe at read; dsimp only at read
  by_cases key : (target.claimant == claimant) = true
  swap; · rw [ite_eq_right key] at read; apply Triple.of_ok read; vcgen
  rw [ite_eq_left key] at read
  refine ⟨beq_iff_eq.mp key, ?_⟩
  peel_eio at read
  obtain ⟨⟨⟩, _, reset, previous, _, pop, json, _, got, now, x, r6⟩ := read
  generalize revEq : previous.map Prod.fst = revision at x
  split at r6
  focus
    split at r6
    rotate_left; apply Triple.of_ok r6; vcgen
  all_goals
    split at r6
    · peel_eio at r6
      obtain ⟨resources, _, ⟨list, selectedList, rfl⟩, observed, resolution, ⟨⟩, save, eqView⟩ := r6
      have decoded : decode config history scope target json revision (some list) = .ok view := by
        unfold decode; rw [x]; dsimp only [bind, Except.bind]; rw [← eqView]; exact resolution
      obtain ⟨_, ⟨⟩, eligible⟩ := decode_serving decoded live
      exact ⟨_, _, _, ⟨_, _, last, pending, _, _, _, _, _, _, client,
        reset, pop, revEq.symm, got, selectedList, save⟩, decoded, eligible⟩
    · peel_eio at r6
      obtain ⟨observed, empty, ⟨⟩, _, rfl⟩ := r6
      cases empty; cases live

end Readiness

section Rebind

/-- In a serialized hot turn the Deployment observation consumed by the
write still denotes the desired replica. The caller supplies the reference
history from provider creation through this particular swap. -/
public def HotCache (allocated consumed : World) (version : String) : Prop :=
  ∀ (last : IO.Ref (Option Observation)) (before : Observation) u v,
    (do IO.mkRef none : IO (IO.Ref (Option Observation))) allocated = .ok last u →
    (do last.swap none : IO (Option Observation)) consumed = .ok (some before) v →
    before.view.version = version → before.view.desired = true

/-- The merge patch requests exactly one replica and carries the Deployment
UID and read version. No template is supplied. -/
private def Refresh (config : Config) (target : Target) (version revision : String)
    (reply : Json) (s t : World) : Prop :=
  ∃ exe args, config.client = .ok (exe, args) ∧
    let body := patchBody target version revision true false
    ∃ output, IO.Process.output { cmd := exe.toString, args := args ++ #["patch", "deployment/" ++ target.name, "--type=merge", "-p",
      body.compress] ++ #["-o", "json"] } none s = .ok output t ∧
      output.exitCode = 0 ∧ Json.parse output.stdout = .ok reply

/-- From the cached read to the saved acknowledgment for this turn.
The activation marker stays fixed and the Deployment version changes. -/
public def ReissuedAt (config : Config) (history scope : String) (target : Target)
    (version : String) (a b s t : World) (toVersion : String) : Prop :=
  toVersion ≠ version ∧
  ∃ (last : IO.Ref (Option Observation)) (pending : IO.Ref (Option (String × Observation)))
      (before ack : Observation), ∃ bytes revision reply r u x y,
    (do IO.mkRef none : IO (IO.Ref (Option Observation))) a = .ok last r ∧
    (do IO.mkRef none : IO (IO.Ref (Option (String × Observation)))) r = .ok pending b ∧
    (do last.swap none : IO (Option Observation)) s = .ok (some before) u ∧
    before.view.version = version ∧ before.view.desired = true ∧
    IO.getRandomBytes 16 u = .ok bytes x ∧
    revision = (if before.activation.isSome then "active-" ++ Hydra.Hex.encode bytes
                else Hydra.Hex.encode bytes) ∧
    Refresh config target version revision reply x y ∧
    inspect config history scope target reply (some revision) = .ok ack ∧
    ack.view.version = toVersion ∧ ack.view.desired = true ∧
    ack.activation = before.activation ∧ ack.generation ≥ before.generation ∧
    (do pending.set (some (revision, ack)) : IO Unit) y = .ok () t

/-- A hot reissue together with its returned Deployment version. -/
public def Reissued (config : Config) (history scope : String) (target : Target)
    (version : String) (a b s t : World) : Prop :=
  ∃ next, ReissuedAt config history scope target version a b s t next

variable {config : Config} {target : Target} {history scope : String}
  {p : Provider} {a b s t : World}

/-- The acknowledgment itself suffices to exclude older conditional
writes on this same Deployment. Pair both observed versions with their
cuts in one non-reusing history, before any subsequent readiness check. -/
public theorem ReissuedAt.separated {fromVersion toVersion : String} {version : Nat → String}
    {first later : Nat}
    (issued : ReissuedAt config history scope target fromVersion a b s t toVersion)
    (before : version first = fromVersion) (ack : version later = toVersion)
    (ordered : first ≤ later) (unique : History.NoABA version) :
    Contraction.Separated version first later :=
  (Contraction.separated_iff version).mpr unique first later ordered
    fun same => issued.1 (ack.symm.trans (same.symm.trans before))

/-- A hot write must consume the cached version. -/
private theorem refresh {claimant : UInt64} {version : String}
    (created : provider config history scope target a = .ok p b)
    (hot : HotCache a s version)
    (write : p.set claimant version true s = .ok () t) :
    target.claimant = claimant ∧ Reissued config history scope target version a b s t := by
  obtain ⟨exe, args, last, pending, r, configured, allocated, saved, _, hset⟩ := provider_ok created
  rw [hset] at write; unfold setWorker at write; clear hset
  obtain ⟨_ | before, _, pop, rest⟩ := EIO.bind_ok write
  · apply Triple.of_ok rest; vcgen
  dsimp only at rest; split at rest
  case isFalse => apply Triple.of_ok rest; vcgen
  rename_i hsame
  simp only [Bool.and_eq_true, beq_iff_eq] at hsame
  have desired := hot last before _ _ allocated pop hsame.2
  simp only [desired, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at rest
  apply Triple.of_ok rest; unfold invoke Hydra.Process.runChecked; vcgen
  all_goals try grind
  subst_vars
  have valid := ‹(_ && _) = true›
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at valid
  rename_i bytes _ hnonce _ hran hzero hparsed hchecked _ _ hsetP
  exact ⟨_, valid.1.1.1, last, pending, before, ack, bytes, _, json, r, _, _, _,
    allocated, saved, pop, hsame.2, desired, hnonce, rfl,
    ⟨exe, args, configured, result, hran, by simpa using hzero, hparsed⟩,
    hchecked, rfl, valid.1.1.2, valid.1.2, valid.2,
    by rw [ST.Ref.set_IO_eq]; exact BaseIO.toIO_eq_ok.mpr hsetP⟩

variable {ledger : Ledger} {worker : Worker} {clock : IO Nat} {since : Option Idle}
  {grace now : Nat} {d : Demand} {first : View} {i : WorkerInstance} {u v w : World}

/-- A charged activation after a change of Pod. Read the first and last
inventories separately, with the versioned reissue in between. Only the
second serving Pod is passed to the launch gate. -/
public theorem charged_rebind {idle : Option Idle}
    (created : provider config history scope target a = .ok p b)
    (demand : ledger.observe worker.claimant s = .ok d u)
    (tick : clock u = .ok now v) (read : p.observe worker.claimant v = .ok first w)
    (charged : d.charged = true) (serving : first.serving = some i)
    (different : d.admitted ≠ some i)
    (hot : HotCache a w first.version)
    (ok : reconcile ledger p grace clock worker since s = .ok (idle, .activated) t) :
    target.claimant = worker.claimant ∧
    ∃ doc rev list x fresh y next revision pods j,
      Reads config target doc list rev v w ∧
      decode config history scope target doc rev (some list) = .ok first ∧
      Eligible config target list i ∧
      p.set worker.claimant first.version true w = .ok () x ∧
      Reissued config history scope target first.version a b w x ∧
      p.observe worker.claimant x = .ok fresh y ∧
      Reads config target next pods revision x y ∧
      decode config history scope target next revision (some pods) = .ok fresh ∧
      fresh.desired = true ∧ fresh.version ≠ first.version ∧
      Eligible config target pods j ∧ fresh.serving = some j ∧
      ledger.reopen worker.claimant j y = .ok () t := by
  obtain ⟨_, doc, rev, list, previous, decoded, eligible⟩ := observed created read serving
  rw [Contraction.charged_retry demand tick read charged serving different] at ok
  apply Triple.of_ok ok; vcgen; all_goals try grind
  subst_vars
  rename_i hwrite _ got _ active changed _ _ hreopen _
  obtain ⟨_, next, revision, pods, docs, parsed, ready⟩ := observed created got active
  simp only [Bool.and_eq_true, bne_iff_ne] at changed
  exact ⟨doc, rev, list, _, _, _, next, revision, pods, _,
    previous, decoded, eligible, hwrite, (refresh created hot hwrite).2,
    got, docs, parsed, changed.1, changed.2, ready, active, hreopen⟩

end Rebind

end Hydra.Controller.WarmPool.Kubernetes
