module
public import HydraElasticityKubernetes.WarmPool
import HydraFoundationProof.WP
import all HydraElasticityKubernetes.WarmPool
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
public import HydraElasticitySession.Protocol.WarmPool
public import HydraElasticityLaws.Protocol.WarmPool

namespace Hydra.Controller.WarmPool.Kubernetes

open Lean
open Hydra.Agent (WorkerInstance)
open Hydra.Protocol.WarmPool
open Hydra.WP Std.WP

set_option experimental.vcgen true

private theorem eioBindOk {α β : Type} {x : IO α} {f : α → IO β} {b : β}
    {s t : ST.Internal.Void IO.RealWorld}
    (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  vcgen
  rename_i a u hx _ _ hf hb ht
  subst hb ht
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {α : Type} {a b : α} {s t : ST.Internal.Void IO.RealWorld}
    (h : (pure a : IO α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  vcgen
  · assumption
  · assumption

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
  cases action with
  | error => contradiction
  | ok a => exact ⟨a, rfl, ok⟩

private theorem field_getObjValAs {α : Type} [FromJson α]
    {obj : Std.TreeMap.Raw String Json compare} {key : String} {v : α}
    (hv : Hydra.Config.field obj key = .ok v) :
    (Json.obj obj).getObjValAs? α key = .ok v := by
  unfold Hydra.Config.field Hydra.Config.fieldWith at hv
  cases hit : obj.get? key with
  | none => simp [hit, Hydra.Config.Validate.fail] at hv
  | some raw =>
    simp only [hit, Hydra.Config.Validate.ofExcept, Hydra.Config.Validate.mapErrors] at hv
    cases p : fromJson? (α := α) raw with
    | error => simp [p] at hv
    | ok val =>
      simp only [p] at hv
      cases hv
      simp [Json.getObjValAs?, Json.getObjValD, Json.getObjVal?, hit]
      exact p

private theorem field_getObjVal {obj : Std.TreeMap.Raw String Json compare} {key : String} {v : Json}
    (hv : Hydra.Config.field obj key = .ok v) :
    (Json.obj obj).getObjVal? key = .ok v := by
  unfold Hydra.Config.field Hydra.Config.fieldWith at hv
  cases hit : obj.get? key with
  | none => simp [hit, Hydra.Config.Validate.fail] at hv
  | some raw =>
    simp only [hit, fromJson?, FromJson.fromJson?, Hydra.Config.Validate.ofExcept,
      Hydra.Config.Validate.mapErrors] at hv
    cases hv
    simp [Json.getObjVal?, hit]
    rfl

private theorem decodeObj_field_ok {α : Type} [FromJson α] {json : Json} {key : String} {v : α} :
    (Hydra.Config.decodeObj json (Hydra.Config.field · key) = .ok v) →
    json.getObjValAs? α key = .ok v := by
  intro ok
  unfold Hydra.Config.decodeObj at ok
  obtain ⟨obj, isObj, ok'⟩ := bound ok
  cases json <;> simp [Json.getObj?] at isObj
  cases isObj
  dsimp only [Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept] at ok'
  cases fv : Hydra.Config.field (α := α) obj key with
  | error => rw [fv] at ok'; cases ok'
  | ok a =>
    rw [fv] at ok'
    cases ok'
    exact field_getObjValAs fv

private theorem decodeObj_pair_ok {α β : Type} [FromJson α] [FromJson β]
    {json : Json} {k1 k2 : String} {v1 : α} {v2 : β} :
    (Hydra.Config.decodeObj json fun obj =>
      Prod.mk <$> Hydra.Config.field obj k1 <*> Hydra.Config.field obj k2) = .ok (v1, v2) →
    ∃ obj, json = .obj obj ∧ Hydra.Config.field obj k1 = .ok v1 ∧ Hydra.Config.field obj k2 = .ok v2 := by
  intro ok
  unfold Hydra.Config.decodeObj at ok
  obtain ⟨obj, isObj, ok'⟩ := bound ok
  cases json <;> simp [Json.getObj?] at isObj
  cases isObj
  dsimp only [Functor.map, Hydra.Config.Validate.map, Seq.seq, Hydra.Config.Validate.seq,
    Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept] at ok'
  cases f1 : Hydra.Config.field (α := α) obj k1 <;>
    cases f2 : Hydra.Config.field (α := β) obj k2 <;>
    simp only [f1, f2] at ok' <;> cases ok'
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
  · rename_i tests
    simp only [Bool.and_eq_true, beq_iff_eq] at tests
    obtain ⟨rfl, rfl⟩ := tests
    obtain ⟨⟨name, uid⟩, idEq, parsed⟩ := bound d
    obtain ⟨podObj, rfl, fs, fm⟩ := decodeObj_pair_ok smEq
    have metaRead : (Json.obj podObj).getObjVal? "metadata" = .ok metadata := field_getObjVal fm
    have read : (Json.obj podObj).getObjVal? "status" = .ok status := field_getObjVal fs
    have phaseOk : status.getObjValAs? String "phase" = .ok "Running" :=
      decodeObj_field_ok phaseEq
    unfold identity at idEq
    obtain ⟨⟨n0, u0⟩, pairEq, idEq⟩ := bound idEq
    dsimp only at idEq
    split at idEq
    · cases idEq
      obtain ⟨metaObj, rfl, _, fu⟩ := decodeObj_pair_ok pairEq
      have uidOk : (Json.obj metaObj).getObjValAs? String "uid" = .ok uid := field_getObjValAs fu
      simp only [WorkerInstance.parse] at parsed
      split at parsed
      · cases parsed
        exact ⟨_, _, _, _, selected, metaRead, uidOk, read, phaseOk, readyEq⟩
      · contradiction
    · cases idEq
  · contradiction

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
    dsimp only at ok
    split at ok
    · obtain ⟨j, found, ok⟩ := bound ok
      cases ok
      cases live
      exact ⟨list, rfl, checked found⟩
    · contradiction

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {history scope : String} {p : Provider} {a b s t : Token}

private theorem ofExcept_ok {α : Type} {x : Except String α} {y : α}
    (ok : IO.ofExcept x s = .ok y t) : x = .ok y ∧ s = t := by
  apply Triple.of_ok ok
  vcgen
  · rename_i a h ha ht; subst ha ht; exact h
  · assumption

/-- Adjacent successful Deployment and inventory calls through the configured client. -/
public def Reads (config : Config) (target : Target) (deployment list : Json)
    (revision : Option String) (s t : Token) : Prop :=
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
  obtain ⟨list, _, got, rest⟩ := eioBindOk ok
  obtain ⟨eqOpt, rfl⟩ := eioPureEq rest
  cases eqOpt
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
  obtain ⟨⟨exe, args⟩, _, client, rest⟩ := eioBindOk created
  dsimp only at rest
  by_cases valid : (validName target.name && !target.uid.trimAscii.isEmpty) = true
  · rw [ite_eq_left valid] at rest
    obtain ⟨last, _, _, r1⟩ := eioBindOk rest
    obtain ⟨pending, _, _, r2⟩ := eioBindOk r1
    obtain ⟨eqP, rfl⟩ := eioPureEq r2
    cases eqP
    change observe _ _ _ _ _ _ _ _ claimant none s = .ok view t at read
    unfold observe at read
    dsimp only at read
    by_cases key : (target.claimant == claimant) = true
    · rw [ite_eq_left key] at read
      refine ⟨beq_iff_eq.mp key, ?_⟩
      obtain ⟨⟨⟩, _, reset, r3⟩ := eioBindOk read
      obtain ⟨previous, _, pop, r4⟩ := eioBindOk r3
      obtain ⟨json, _, got, r5⟩ := eioBindOk r4
      obtain ⟨now, _, inspected, r6⟩ := eioBindOk r5
      obtain ⟨x, same⟩ := ofExcept_ok inspected
      cases same
      generalize revEq : previous.map Prod.fst = revision at x
      split at r6
      focus
        split at r6
        rotate_left
        apply Triple.of_ok r6; vcgen
      all_goals
        split at r6
        · obtain ⟨resources, _, fetched, r7⟩ := eioBindOk r6
          obtain ⟨list, rfl, selectedList⟩ := mapped fetched
          obtain ⟨observed, _, resolved, r8⟩ := eioBindOk r7
          obtain ⟨⟨⟩, _, save, r9⟩ := eioBindOk r8
          obtain ⟨eqView, rfl⟩ := eioPureEq r9
          obtain ⟨resolution, same⟩ := ofExcept_ok resolved
          cases same
          have decoded : decode config history scope target json revision (some list) = .ok view := by
            unfold decode
            rw [x]
            dsimp only [bind, Except.bind]
            rw [← eqView]
            exact resolution
          obtain ⟨_, eq, eligible⟩ := decode_serving decoded live
          cases eq
          exact ⟨_, _, _, ⟨_, _, last, pending, _, _, _, _, _, _, (ofExcept_ok client).1,
            reset, pop, revEq.symm, got, selectedList, save⟩, decoded, eligible⟩
        · obtain ⟨_, _, absent, r7⟩ := eioBindOk r6
          obtain ⟨eqAbs, rfl⟩ := eioPureEq absent
          cases eqAbs
          obtain ⟨observed, _, resolved, r8⟩ := eioBindOk r7
          obtain ⟨⟨⟩, _, save, r9⟩ := eioBindOk r8
          obtain ⟨eqView, rfl⟩ := eioPureEq r9
          subst eqView
          have empty := (ofExcept_ok resolved).1
          cases empty
          cases live
    · rw [ite_eq_right key] at read; apply Triple.of_ok read; vcgen
  · rw [ite_eq_right valid] at rest; apply Triple.of_ok rest; vcgen

/-- The second read in the activation session supplies the running,
ready Pod whose UID reopens the gate. The calls do not establish
simultaneity or continued physical availability. -/
public theorem activated_pod {ledger : Ledger} {grace : Nat} {clock : IO Nat}
    {worker : Worker} {since idle : Option Idle}
    (created : provider config history scope target a = .ok p b)
    (ok : reconcile ledger p grace clock worker since s = .ok (idle, .activated) t) :
    target.claimant = worker.claimant ∧
    ∃ demand now first fresh i x y u v w deployment revision list,
      ledger.observe worker.claimant s = .ok demand x ∧ clock x = .ok now y ∧
      p.observe worker.claimant y = .ok first u ∧
      p.set worker.claimant first.version true u = .ok () v ∧
      p.observe worker.claimant v = .ok fresh w ∧
      Reads config target deployment list revision v w ∧
      decode config history scope target deployment revision (some list) = .ok fresh ∧
      fresh.desired = true ∧ fresh.version ≠ first.version ∧
      Eligible config target list i ∧ fresh.serving = some i ∧
      ledger.reopen worker.claimant i w = .ok () t ∧
      ∀ store : Store, ∃ final,
        let messages := activation worker demand first fresh i
        network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
          ∀ role, final.net role = .nil := by
  obtain ⟨d, now, first, fresh, x, y, u, v, w, demand, tick, previous, _, write, read, desired, _, changed, i,
    live, reopen, trace⟩ := activated_trace ok
  obtain ⟨key, deployment, revision, list, reads, decoded, eligible⟩ := observed created read live
  exact ⟨key, d, now, first, fresh, i, x, y, u, v, w, deployment, revision, list, demand, tick, previous, write, read, reads,
    decoded, desired, changed, eligible, live, reopen, trace⟩

end Hydra.Controller.WarmPool.Kubernetes
