module

public import HydraElasticityKubernetes.WarmPool
public import HydraFoundationProof.WP
public import HydraElasticitySession.Protocol.WarmPool
public import HydraElasticityLaws.Protocol.WarmPool
public import HydraElasticityLaws.WarmPool.History
public import HydraElasticityLaws.WarmPool.Contraction
public import HydraWorkerLaws.Protocol.NamedAuthority
import all HydraElasticityKubernetes.WarmPool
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

private theorem bound {α β : Type} {action : Except String α} {next : α → Except String β} {b : β}
    (ok : (action >>= next) = .ok b) : ∃ a, action = .ok a ∧ next a = .ok b := by
  cases action with | error => contradiction | ok a => exact ⟨a, rfl, ok⟩

private theorem field_getObjValAs {α : Type} [FromJson α]
    {obj : Std.TreeMap.Raw String Json compare} {key : String} {v : α}
    (hv : Hydra.Config.field obj key = .ok v) :
    (Json.obj obj).getObjValAs? α key = .ok v := by
  unfold Hydra.Config.field Hydra.Config.fieldWith at hv
  cases hit : obj.get? key with
  | none => simp [hit, Hydra.Config.Validate.fail] at hv
  | some raw =>
    simp only [hit, Hydra.Config.Validate.ofExcept, Hydra.Config.Validate.mapErrors] at hv
    cases p : fromJson? (α := α) raw <;> simp [p] at hv
    subst hv; simp [Json.getObjValAs?, Json.getObjValD, Json.getObjVal?, hit]; exact p

private theorem field_getObjVal {obj : Std.TreeMap.Raw String Json compare} {key : String} {v : Json}
    (hv : Hydra.Config.field obj key = .ok v) :
    (Json.obj obj).getObjVal? key = .ok v := by
  unfold Hydra.Config.field Hydra.Config.fieldWith at hv
  cases hit : obj.get? key with
  | none => simp [hit, Hydra.Config.Validate.fail] at hv
  | some raw =>
    simp only [hit, fromJson?, FromJson.fromJson?, Hydra.Config.Validate.ofExcept,
      Hydra.Config.Validate.mapErrors] at hv
    cases hv; simp [Json.getObjVal?, hit]; rfl

private theorem decodeObj_field_ok {α : Type} [FromJson α] {json : Json} {key : String} {v : α}
    (ok : Hydra.Config.decodeObj json (Hydra.Config.field · key) = .ok v) :
    json.getObjValAs? α key = .ok v := by
  unfold Hydra.Config.decodeObj at ok; obtain ⟨obj, isObj, ok'⟩ := bound ok
  cases json <;> simp [Json.getObj?] at isObj; cases isObj
  cases fv : Hydra.Config.field (α := α) obj key <;>
    simp [Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept, fv] at ok'
  subst ok'; exact field_getObjValAs fv

private theorem decodeObj_pair_ok {α β : Type} [FromJson α] [FromJson β]
    {json : Json} {k1 k2 : String} {v1 : α} {v2 : β}
    (ok : (Hydra.Config.decodeObj json fun obj =>
      Prod.mk <$> Hydra.Config.field obj k1 <*> Hydra.Config.field obj k2) = .ok (v1, v2)) :
    ∃ obj, json = .obj obj ∧ Hydra.Config.field obj k1 = .ok v1 ∧ Hydra.Config.field obj k2 = .ok v2 := by
  unfold Hydra.Config.decodeObj at ok; obtain ⟨obj, isObj, ok'⟩ := bound ok
  cases json <;> simp [Json.getObj?] at isObj; cases isObj
  dsimp only [Functor.map, Hydra.Config.Validate.map, Seq.seq, Hydra.Config.Validate.seq,
    Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept] at ok'
  cases f1 : Hydra.Config.field (α := α) obj k1 <;>
    cases f2 : Hydra.Config.field (α := β) obj k2 <;> simp only [f1, f2] at ok' <;> cases ok'
  exact ⟨obj, rfl, f1, f2⟩

private theorem checked {activation : Option String} {list : Json}
    (ok : serving config target activation list = .ok i) : Eligible config target list i := by
  unfold serving at ok
  obtain ⟨pod, selected, a⟩ := bound ok
  obtain ⟨⟨status, metadata⟩, smEq, b⟩ := bound a
  obtain ⟨phase, phaseEq, c⟩ := bound b
  obtain ⟨ready, readyEq, d⟩ := bound c
  dsimp only at d
  split at d
  swap; · contradiction
  next tests =>
    simp only [Bool.and_eq_true, beq_iff_eq] at tests
    obtain ⟨rfl, rfl⟩ := tests
    obtain ⟨⟨name, uid⟩, idEq, parsed⟩ := bound d
    obtain ⟨podObj, rfl, fs, fm⟩ := decodeObj_pair_ok smEq
    unfold identity at idEq
    obtain ⟨⟨n0, u0⟩, pairEq, idEq⟩ := bound idEq
    dsimp only at idEq
    split at idEq; swap; · cases idEq
    cases idEq
    obtain ⟨metaObj, rfl, _, fu⟩ := decodeObj_pair_ok pairEq
    simp only [WorkerInstance.parse] at parsed
    split at parsed; swap; · contradiction
    cases parsed
    exact ⟨_, _, _, _, selected, field_getObjVal fm, field_getObjValAs fu,
      field_getObjVal fs, decodeObj_field_ok phaseEq, readyEq⟩

/-- Serving requires a selected Pod in the supplied inventory. -/
public theorem decode_serving {history scope : String} {deployment : Json} {revision : Option String}
    {resources : Option Json} {view : View}
    (ok : decode config history scope target deployment revision resources = .ok view)
    (live : view.serving = some i) :
    ∃ list, resources = some list ∧ Eligible config target list i := by
  unfold decode at ok
  obtain ⟨now, _, ok⟩ := bound ok
  unfold Observation.resolve at ok
  cases resources with
  | none => cases ok; contradiction
  | some list =>
    dsimp only at ok; split at ok
    · obtain ⟨j, found, ok⟩ := bound ok; cases ok; cases live; exact ⟨list, rfl, checked found⟩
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

private theorem mapped {x : IO Json} {result : Option Json}
    (ok : (some <$> x : IO (Option Json)) s = .ok result t) :
    ∃ list, result = some list ∧ x s = .ok list t := by
  change (x >>= fun j => pure (some j)) s = .ok result t at ok
  obtain ⟨list, _, got, rest⟩ := EIO.bind_ok ok
  obtain ⟨eqOpt, rfl⟩ := EIO.pure_ok rest; cases eqOpt
  exact ⟨list, rfl, got⟩

/-- A serving observation uses the pinned claimant and obtains both
documents before returning the instance checked against them. -/
public theorem observed {claimant : UInt64} {view : View}
    (created : provider config history scope target a = .ok p b)
    (read : p.observe claimant s = .ok view t)
    (live : view.serving = some i) :
    target.claimant = claimant ∧ ∃ deployment revision list,
      Reads config target deployment list revision s t ∧
      decode config history scope target deployment revision (some list) = .ok view ∧
      Eligible config target list i := by
  unfold provider providerFor at created
  obtain ⟨⟨exe, args⟩, _, client, rest⟩ := EIO.bind_ok created; dsimp only at rest
  by_cases valid : (validName target.name && !target.uid.trimAscii.isEmpty) = true
  swap; · rw [ite_eq_right valid] at rest; apply Triple.of_ok rest; vcgen
  rw [ite_eq_left valid] at rest
  obtain ⟨last, _, _, r1⟩ := EIO.bind_ok rest
  obtain ⟨pending, _, _, r2⟩ := EIO.bind_ok r1
  obtain ⟨⟨⟩, rfl⟩ := EIO.pure_ok r2
  change observe _ _ _ _ _ _ _ _ claimant none s = .ok view t at read
  unfold observe at read; dsimp only at read
  by_cases key : (target.claimant == claimant) = true
  swap; · rw [ite_eq_right key] at read; apply Triple.of_ok read; vcgen
  rw [ite_eq_left key] at read
  refine ⟨beq_iff_eq.mp key, ?_⟩
  obtain ⟨⟨⟩, _, reset, r3⟩ := EIO.bind_ok read
  obtain ⟨previous, _, pop, r4⟩ := EIO.bind_ok r3
  obtain ⟨json, _, got, r5⟩ := EIO.bind_ok r4
  obtain ⟨now, _, inspected, r6⟩ := EIO.bind_ok r5
  obtain ⟨x, ⟨⟩⟩ := IO.ofExcept_ok inspected
  generalize revEq : previous.map Prod.fst = revision at x
  split at r6
  focus
    split at r6
    rotate_left; apply Triple.of_ok r6; vcgen
  all_goals
    split at r6
    · obtain ⟨resources, _, fetched, r7⟩ := EIO.bind_ok r6
      obtain ⟨list, rfl, selectedList⟩ := mapped fetched
      obtain ⟨observed, _, resolved, r8⟩ := EIO.bind_ok r7
      obtain ⟨⟨⟩, _, save, r9⟩ := EIO.bind_ok r8
      obtain ⟨eqView, rfl⟩ := EIO.pure_ok r9
      obtain ⟨resolution, ⟨⟩⟩ := IO.ofExcept_ok resolved
      have decoded : decode config history scope target json revision (some list) = .ok view := by
        unfold decode; rw [x]; dsimp only [bind, Except.bind]; rw [← eqView]; exact resolution
      obtain ⟨_, ⟨⟩, eligible⟩ := decode_serving decoded live
      exact ⟨_, _, _, ⟨_, _, last, pending, _, _, _, _, _, _, (IO.ofExcept_ok client).1,
        reset, pop, revEq.symm, got, selectedList, save⟩, decoded, eligible⟩
    · obtain ⟨_, _, absent, r7⟩ := EIO.bind_ok r6
      obtain ⟨⟨⟩, rfl⟩ := EIO.pure_ok absent
      obtain ⟨observed, _, resolved, r8⟩ := EIO.bind_ok r7
      obtain ⟨⟨⟩, _, save, r9⟩ := EIO.bind_ok r8
      obtain ⟨eqView, rfl⟩ := EIO.pure_ok r9; subst eqView
      have empty := (IO.ofExcept_ok resolved).1; cases empty; cases live

end Readiness

section Incarnation

end Incarnation

section Launch

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority Hydra.Protocol.NamedAuthority

/-- At this claim invocation, plain acquisition is ruled out and
any fresh acquisition requires the retained worker instance. -/
public def Enforces (direct : Agent.Recovery.DirectJournal) (h : DispatchHandle)
    (retained : WorkerInstance) (s t : World) : Prop :=
  direct.journal.claim h.key h.dispatch s ≠ .ok .acquired t ∧
  ∀ presented, direct.claimAt presented h.key h.dispatch s = .ok .acquired t →
    presented = retained

end Launch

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
public def Refresh (config : Config) (target : Target) (version revision : String)
    (reply : Json) (s t : World) : Prop :=
  ∃ exe args, config.client = .ok (exe, args) ∧
    let body := Json.mkObj [
      ("metadata", Json.mkObj [("uid", toJson target.uid), ("resourceVersion", toJson version),
        ("labels", Json.mkObj [("hydra.io/scale-revision", toJson revision)])]),
      ("spec", Json.mkObj [("replicas", toJson (1 : Nat))])]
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

private theorem provider_ok {config : Config} {history scope : String} {target : Target} {a b : World}
    {p : Provider} (created : provider config history scope target a = .ok p b) :
    ∃ exe args, ∃ (last : IO.Ref (Option Observation)),
      ∃ (pending : IO.Ref (Option (String × Observation))), ∃ r,
      config.client = .ok (exe, args) ∧
      (do IO.mkRef none : IO (IO.Ref (Option Observation))) a = .ok last r ∧
      (do IO.mkRef none : IO (IO.Ref (Option (String × Observation)))) r = .ok pending b ∧
      p.set = (fun claimant version desired => do
        let some before ← last.swap none | throw (IO.userError "missing worker observation")
        unless target.claimant == claimant && before.view.version == version do
          throw (IO.userError "wrong claimant or worker resourceVersion")
        let rotate := desired && !before.view.desired
        let revision ← if rotate then do
          unless before.current do throw (IO.userError "worker drain not yet observed")
          let pods ← IO.ofExcept (inventory (← selected exe args target "pods") false)
          unless pods.isEmpty do throw (IO.userError "worker Pods still present")
          pure (activationRevision before.generation)
        else do
          let nonce := Hydra.Hex.encode (← IO.getRandomBytes 16)
          pure (if before.activation.isSome then activePrefix ++ nonce else nonce)
        let body := patch target version revision desired rotate
        let json ← invoke exe args #["patch", "deployment/" ++ target.name, "--type=merge", "-p", body.compress]
        let ack ← IO.ofExcept (inspect config history scope target json (some revision) none)
        let expected := nextActivation before.activation before.view.desired desired revision
        unless ack.view.version != version && ack.view.desired == desired && ack.activation == expected &&
            ack.generation ≥ before.generation do
          throw (IO.userError "unconfirmed worker Deployment change")
        if desired then pending.set (some (revision, ack))) := by
  apply Triple.of_ok created; unfold provider providerFor; vcgen; subst_vars
  exact ⟨exe, args, last, pending, _, ‹_›,
    BaseIO.toEIO_eq_ok.mpr ‹IO.mkRef none a = _›,
    BaseIO.toEIO_eq_ok.mpr ‹IO.mkRef none _ = _›, rfl⟩

/-- A hot write must consume the cached version. -/
public theorem refresh {claimant : UInt64} {version : String}
    (created : provider config history scope target a = .ok p b)
    (hot : HotCache a s version)
    (write : p.set claimant version true s = .ok () t) :
    target.claimant = claimant ∧ Reissued config history scope target version a b s t := by
  obtain ⟨exe, args, last, pending, r, configured, allocated, saved, hset⟩ := provider_ok created
  rw [hset] at write; clear hset
  obtain ⟨_ | before, _, pop, rest⟩ := EIO.bind_ok write
  · apply Triple.of_ok rest; vcgen
  dsimp only at rest; split at rest
  case isFalse => apply Triple.of_ok rest; vcgen
  rename_i hsame
  simp only [Bool.and_eq_true, beq_iff_eq] at hsame
  have desired := hot last before _ _ allocated pop hsame.2
  simp only [desired, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at rest
  apply Triple.of_ok rest; unfold invoke; vcgen
  all_goals try grind
  subst_vars
  have valid := ‹(_ && _) = true›
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at valid
  rename_i bytes _ hnonce _ hran hzero hparsed hchecked _ _ hsetP
  exact ⟨_, valid.1.1.1, last, pending, before, ack, bytes, _, json, r, _, _, _,
    allocated, saved, pop, hsame.2, desired, hnonce, rfl,
    ⟨exe, args, configured, result, hran, beq_iff_eq.mp hzero, hparsed⟩,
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

/-- The read cache survives to the idle close, and nonce allocation succeeds.
This premise identifies the cache by the provider's allocation, independently
of the outcome of the subsequent command. -/
public def ZeroCache (allocated consumed issued : World) (version revision : String)
    (activation : Option String) (generation : Nat) : Prop :=
  ∀ (last : IO.Ref (Option Observation)) r,
    (do IO.mkRef none : IO (IO.Ref (Option Observation))) allocated = .ok last r →
    ∃ before u bytes,
      (do last.swap none : IO (Option Observation)) consumed = .ok (some before) u ∧
      before.view.version = version ∧ before.activation = activation ∧
      before.generation = generation ∧ IO.getRandomBytes 16 u = .ok bytes issued ∧
      revision = (if activation.isSome then "active-" ++ Hydra.Hex.encode bytes
                  else Hydra.Hex.encode bytes)

/-- Command and reply at the process boundary for a conditional scale-down. -/
public def zeroReply (exe : System.FilePath) (args : Array String) (target : Target)
    (version revision : String) : IO Json := do
  let body := Json.mkObj [
    ("metadata", Json.mkObj [("uid", toJson target.uid), ("resourceVersion", toJson version),
      ("labels", Json.mkObj [("hydra.io/scale-revision", toJson revision)])]),
    ("spec", Json.mkObj [("replicas", toJson (0 : Nat))])]
  let command := #["patch", "deployment/" ++ target.name, "--type=merge", "-p", body.compress]
  let result ← IO.Process.output { cmd := exe.toString, args := args ++ command ++ #["-o", "json"] }
  unless result.exitCode == 0 do
    throw (IO.userError s!"Kubernetes command failed with exit code {result.exitCode}")
  IO.ofExcept (Json.parse result.stdout)

/-- Exact conditional scale-down, including the reply checks. No template
or activation label appears in the merge patch. -/
public def sendZero (exe : System.FilePath) (args : Array String) (config : Config)
    (history scope : String) (target : Target) (version revision : String)
    (activation : Option String) (generation : Nat) : IO Unit := do
  let json ← zeroReply exe args target version revision
  let ack ← IO.ofExcept (inspect config history scope target json (some revision))
  unless ack.view.version != version && ack.view.desired == false && ack.activation == activation &&
      ack.generation ≥ generation do
    throw (IO.userError "unconfirmed worker Deployment change")
  pure ()

/-- The client and its options are those of the configured provider. -/
public def ConfiguredClient (config : Config) (exe : System.FilePath) (args : Array String) : Prop :=
  config.client = .ok (exe, args)

variable {revision : String} {activation : Option String} {generation : Nat} {x : World}

end Rebind

end Hydra.Controller.WarmPool.Kubernetes
