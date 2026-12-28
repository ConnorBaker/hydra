module

public import HydraElasticity.WarmPool
public import HydraWorkerRecovery.WorkerInstance
public import Lean.Data.Json
import HydraFoundation.Config
import HydraFoundation.Hex
import HydraFoundationIo.Process

/-! One pinned Deployment per claimant. The operator provides a trusted
kubectl or K3s executable and kubeconfig. Only this controller writes scale.
Neither successful submission nor an old ready count proves availability. -/

namespace Hydra.Controller.WarmPool.Kubernetes

open Lean
open Hydra.Agent (WorkerInstance)

/-- One control plane. Use exactly one client executable. -/
public structure Config where
  kubectl : Option System.FilePath := none
  k3s : Option System.FilePath := none
  kubeconfig : System.FilePath
  «namespace» : String
  deriving FromJson

/-- A replacement at the same name requires an explicit change of binding. -/
public structure Target where
  name : String
  uid : String
  claimant : UInt64
  baseline : Bool
  deriving FromJson

private def validName (name : String) : Bool :=
  !name.isEmpty && name.length ≤ 63 && !name.startsWith "-" && !name.endsWith "-" &&
    name.toList.all (fun c => c.isLower || c.isDigit || c == '-')

private def absolute (path : System.FilePath) : Bool :=
  Hydra.Config.isSafeAbsolutePath path

private def Config.client (config : Config) : Except String (System.FilePath × Array String) := do
  let (cmd, args) ← match config.kubectl, config.k3s with
    | some path, none => pure (path, #[])
    | none, some path => pure (path, #["kubectl"])
    | _, _ => throw "specify exactly one of kubectl or k3s"
  unless absolute cmd && absolute config.kubeconfig && validName config.«namespace» do
    throw "expected absolute Kubernetes paths and a namespace name"
  return (cmd, args ++ #["--kubeconfig", config.kubeconfig.toString, "--namespace",
    config.«namespace», "--request-timeout=10s"])

private def checkLabels (metadata : Json) (target : Target) : Except String Unit := do
  let (worker, claimant, autoscale) ← Hydra.Config.decodeObj metadata fun metaObj =>
    Hydra.Config.fieldWith metaObj "labels" fun raw =>
      Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj raw fun labels =>
        (fun w c a => (w, c, a)) <$>
          Hydra.Config.field labels "hydra.io/worker" <*>
          Hydra.Config.field labels "hydra.io/claimant" <*>
          Hydra.Config.field labels "hydra.io/autoscale"
  unless worker == target.name && claimant == toString target.claimant && autoscale == "true" do
    throw "unexpected worker identity or unmanaged Deployment"

@[expose] public def ownerKey := "hydra.io/scaler-owner"

@[expose] public def revisionKey := "hydra.io/scale-revision"
@[expose] public def activationKey := "hydra.io/activation"
private def activePrefix := "active-"

/-- Use the pre-activation generation within the pinned Deployment UID. -/
@[expose] public def activationRevision (generation : Nat) : String :=
  "active-" ++ toString generation

/-- Only a transition from zero to one rotates the Pod template. -/
@[expose] public def nextActivation (current : Option String) (wasDesired desired : Bool)
    (revision : String) : Option String :=
  if desired && !wasDesired then some revision else current

private structure Observation where
  view : View
  generation : Nat
  activation : Option String
  current : Bool

-- Omitted counts may include unknown terminating Pods. Require a
-- separate empty LIST before allowing a new activation.
private def currentCounts (deployment : Json) (generation replicas : Nat) : Except String Bool := do
  let some status ← Hydra.Config.decodeObj deployment (Hydra.Config.optField · "status")
    | return false
  Hydra.Config.decodeObj status fun statusObj =>
    let count := fun name => (Hydra.Config.optField (α := Nat) statusObj name).map (·.getD 0)
    (fun og rep upd rdy avl unav term =>
      og == generation && rep == replicas && upd == replicas &&
      rdy == replicas && avl == replicas && unav == 0 && term == 0) <$>
      count "observedGeneration" <*> count "replicas" <*> count "updatedReplicas" <*>
      count "readyReplicas" <*> count "availableReplicas" <*>
      count "unavailableReplicas" <*> count "terminatingReplicas"

private def inspect (config : Config) (history scope : String) (target : Target) (deployment : Json)
    (revision : Option String := none) (epoch : Option Nat := none) : Except String Observation := do
  let (apiVersion, kind, metadata, spec) ← Hydra.Config.decodeObj deployment fun obj =>
    (fun a k m s => (a, k, m, s)) <$>
      Hydra.Config.field obj "apiVersion" <*>
      Hydra.Config.field obj "kind" <*>
      Hydra.Config.field obj "metadata" <*>
      Hydra.Config.field obj "spec"
  let (metaObj, ns, name, uid, version, generation) ← Hydra.Config.decodeObj metadata fun obj =>
    (fun n nm u rv g => (obj, n, nm, u, rv, g)) <$>
      Hydra.Config.field obj "namespace" <*>
      Hydra.Config.field obj "name" <*>
      Hydra.Config.field obj "uid" <*>
      Hydra.Config.field obj "resourceVersion" <*>
      Hydra.Config.field obj "generation"
  unless apiVersion == "apps/v1" && kind == "Deployment" &&
      ns == config.«namespace» && name == target.name && uid == target.uid &&
      !metaObj.contains "deletionTimestamp" &&
      !version.trimAscii.isEmpty && generation > 0 do
    throw "invalid or replaced worker Deployment"
  let (pinHistory, pinScope) ← Hydra.Config.decodeObj metadata fun obj =>
    Hydra.Config.fieldWith obj "annotations" fun raw =>
      Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj raw fun pins =>
        Prod.mk <$> Hydra.Config.field pins "hydra.io/history" <*> Hydra.Config.field pins "hydra.io/scope"
  unless pinHistory == history && pinScope == scope do
    throw "worker Deployment history or scope mismatch"
  checkLabels metadata target
  let (template, replicas, strategyType, paused) ← Hydra.Config.decodeObj spec fun specObj =>
    (fun tmpl r st p => (tmpl, r, st, p)) <$>
      Hydra.Config.fieldWith specObj "template" (fun raw =>
        Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj raw (Hydra.Config.field · "metadata")) <*>
      Hydra.Config.field specObj "replicas" <*>
      Hydra.Config.fieldWith specObj "strategy" (fun raw =>
        Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj raw (Hydra.Config.field · "type")) <*>
      Hydra.Config.optField specObj "paused"
  checkLabels template target
  let (ownerVal, scale, activation) ← Hydra.Config.decodeObj metadata fun obj =>
    Hydra.Config.fieldWith obj "labels" fun raw =>
      Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj raw fun labels =>
        (fun o s a => (o, s, a)) <$>
          Hydra.Config.optField labels ownerKey <*>
          Hydra.Config.optField labels revisionKey <*>
          Hydra.Config.optField labels activationKey
  if let some owner := epoch then
    unless ownerVal == some (toString owner) do
      throw "unexpected Deployment scaler owner"
  if let some expected := revision then
    unless scale == some expected do throw "missing worker scale revision"
  let templateActivation ← Hydra.Config.decodeObj template fun tmplObj =>
    Hydra.Config.fieldWith tmplObj "labels" fun raw =>
      Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj raw (Hydra.Config.optField · activationKey)
  unless activation == templateActivation &&
      activation.isSome == scale.any (·.startsWith activePrefix) do
    throw "inconsistent worker activation labels"
  if let some stamp := activation then
    let some prior := (stamp.drop activePrefix.length).toString.toNat?
      | throw "invalid worker activation label"
    unless 0 < prior && prior < generation && stamp == activationRevision prior do
      throw "expected a worker activation from an earlier generation"
  unless replicas ≤ 1 && strategyType == "Recreate" && !paused.getD false do
    throw "expected an unpaused single worker Deployment"
  let current ← currentCounts deployment generation replicas
  return ⟨⟨version, replicas == 1, none⟩, generation, activation,
    current⟩

private def inventory (list : Json) (mixed : Bool) : Except String (Array Json) := do
  let (kind, apiVersion, metadata, items) ← Hydra.Config.decodeObj list fun obj =>
    (fun k av m it => (k, av, m, it)) <$>
      Hydra.Config.field obj "kind" <*>
      Hydra.Config.field obj "apiVersion" <*>
      Hydra.Config.optField obj "metadata" <*>
      Hydra.Config.field obj "items"
  unless apiVersion == "v1" && (kind == "List" || (!mixed && kind == "PodList")) do
    throw "expected a Kubernetes resource list"
  if let some metadata := metadata then
    let cont ← Hydra.Config.decodeObj metadata (Hydra.Config.optField · "continue")
    unless cont.getD "" == "" do
      throw "incomplete worker resource list"
  return items

private def identity (metadata : Json) : Except String (String × String) := do
  let (name, uid) ← Hydra.Config.decodeObj metadata fun obj =>
    Prod.mk <$> Hydra.Config.field obj "name" <*> Hydra.Config.field obj "uid"
  unless !name.trimAscii.isEmpty && !uid.trimAscii.isEmpty do
    throw "missing worker resource name or UID"
  return (name, uid)

private def controller (metadata : Json) (kind : String) : Except String (String × String) := do
  let owners ← Hydra.Config.decodeObj metadata (Hydra.Config.field (α := Array Json) · "ownerReferences")
  let controllers ← owners.filterM fun owner => do
    return (← Hydra.Config.decodeObj owner (Hydra.Config.optField · "controller")).getD false
  let #[owner] := controllers | throw "expected one controlling owner"
  let (apiVersion, ownerKind) ← Hydra.Config.decodeObj owner fun obj =>
    Prod.mk <$> Hydra.Config.field obj "apiVersion" <*> Hydra.Config.field obj "kind"
  unless apiVersion == "apps/v1" && ownerKind == kind do
    throw s!"expected a controlling {kind}"
  identity owner

private def checkMember (config : Config) (target : Target) (activation : Option String)
    (metadata : Json) : Except String Unit := do
  checkLabels metadata target
  let (metaObj, ns, memberActivation) ← Hydra.Config.decodeObj metadata fun obj =>
    (fun n a => (obj, n, a)) <$>
      Hydra.Config.field obj "namespace" <*>
      Hydra.Config.fieldWith obj "labels" (fun raw =>
        Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj raw (Hydra.Config.optField · activationKey))
  unless ns == config.«namespace» && !metaObj.contains "deletionTimestamp" &&
      memberActivation == activation do
    throw "expected a live member of this worker activation"

/-- Follow the sole selected Pod's controlling references through its
ReplicaSet to the pinned Deployment. Older ReplicaSets may coexist. -/
public def selectedPod (config : Config) (target : Target) (activation : Option String)
    (list : Json) : Except String Json := do
  let mut pods := #[]
  let mut sets := #[]
  for item in ← inventory list true do
    let (apiVersion, kind, itemObj) ← Hydra.Config.decodeObj item fun obj =>
      (fun av k => (av, k, obj)) <$>
        Hydra.Config.field obj "apiVersion" <*>
        Hydra.Config.field obj "kind"
    match apiVersion, kind with
    | "v1", "Pod" => pods := pods.push item
    | "apps/v1", "ReplicaSet" =>
      sets := sets.push (← (Hydra.Config.field itemObj "metadata").toExceptString)
    | _, _ => throw "unexpected worker resource"
  let #[pod] := pods | throw "expected exactly one worker Pod"
  let metadata ← Hydra.Config.decodeObj pod (Hydra.Config.field · "metadata")
  checkMember config target activation metadata
  let owner ← controller metadata "ReplicaSet"
  let matchesOwner ← sets.filterM fun rs => return (← identity rs) == owner
  let #[rs] := matchesOwner | throw "expected the worker Pod's controlling ReplicaSet"
  checkMember config target activation rs
  unless (← controller rs "Deployment") == (target.name, target.uid) do
    throw "ReplicaSet does not belong to the pinned Deployment"
  return pod

/-- Extract the value of the sole Ready condition. -/
public def readyCondition (status : Json) : Except String String := do
  let conditions ← Hydra.Config.decodeObj status (Hydra.Config.field (α := Array Json) · "conditions")
  let ready ← conditions.filterM fun c =>
    return (← Hydra.Config.decodeObj c (Hydra.Config.field · "type")) == "Ready"
  let #[condition] := ready | throw "expected one Pod readiness condition"
  Hydra.Config.decodeObj condition (Hydra.Config.field · "status")

private def serving (config : Config) (target : Target) (activation : Option String)
    (list : Json) : Except String WorkerInstance := do
  let pod ← selectedPod config target activation list
  let (status, metadata) ← Hydra.Config.decodeObj pod fun obj =>
    Prod.mk <$> Hydra.Config.field obj "status" <*> Hydra.Config.field obj "metadata"
  let phase ← Hydra.Config.decodeObj status (Hydra.Config.field · "phase")
  unless phase == "Running" && (← readyCondition status) == "True" do
    throw "expected a running, ready worker Pod"
  WorkerInstance.parse (← identity metadata).2

private def Observation.resolve (now : Observation) (config : Config) (target : Target)
    (resources : Option Json) : Except String View := do
  let some list := resources | return { now.view with serving := none }
  unless now.view.desired && now.current do throw "Deployment is not ready"
  return { now.view with serving := some (← serving config target now.activation list) }

/-- A Deployment observation alone cannot identify the serving worker.
Supply the selected Pods and ReplicaSets to check a ready instance. -/
public def decode (config : Config) (history scope : String) (target : Target) (deployment : Json)
    (revision : Option String := none) (resources : Option Json := none) : Except String View := do
  (← inspect config history scope target deployment revision).resolve config target resources

/-- Pure merge-patch plan separating Kubernetes patch construction from I/O. -/
public structure PatchPlan where
  body : Json
  revision : String
  rotate : Bool
  expectedActivation : Option String

/-- Build a Kubernetes Deployment merge patch body. -/
@[expose] public def patchBody (target : Target) (version revision : String) (desired rotate : Bool) : Json :=
  let marker := [(activationKey, toJson revision)]
  let template := Json.mkObj [("metadata", Json.mkObj [("labels", Json.mkObj marker)])]
  Json.mkObj [
    ("metadata", Json.mkObj [
      ("uid", toJson target.uid), ("resourceVersion", toJson version),
      ("labels", Json.mkObj ((revisionKey, toJson revision) :: if rotate then marker else []))]),
    ("spec", Json.mkObj (("replicas", toJson (if desired then 1 else 0 : Nat)) ::
      if rotate then [("template", template)] else []))]

/-- Compute the pure merge patch and expected post-patch activation metadata. -/
@[expose] public def planPatch (target : Target) (version : String)
    (wasDesired desired : Bool) (currentActivation : Option String)
    (revision : String) : PatchPlan :=
  let rotate := desired && !wasDesired
  ⟨patchBody target version revision desired rotate, revision, rotate,
    nextActivation currentActivation wasDesired desired revision⟩

/-- Pure owner-takeover merge patch pinning the scaler epoch on a Deployment. -/
@[expose] public def ownerPatch (target : Target) (version : String) (epoch : Nat) : Json :=
  Json.mkObj [("metadata", Json.mkObj [
    ("uid", toJson target.uid), ("resourceVersion", toJson version),
    ("labels", Json.mkObj [(ownerKey, toJson (toString epoch))])])]

private def invoke (exe : System.FilePath) (args command : Array String) : IO Json := do
  let stdout ← Hydra.Process.runChecked "Kubernetes command"
    { cmd := exe.toString, args := args ++ command ++ #["-o", "json"] } (includeOutput := false)
  IO.ofExcept (Json.parse stdout)

private def selected (exe : System.FilePath) (args : Array String) (target : Target)
    (kinds : String) : IO Json :=
  let selector := s!"hydra.io/worker={target.name},hydra.io/claimant={target.claimant},hydra.io/autoscale=true"
  invoke exe args #["get", kinds, "-l", selector, "--chunk-size=0"]

private def observe (config : Config) (history scope : String) (target : Target)
    (exe : System.FilePath) (args : Array String) (last : IO.Ref (Option Observation))
    (pending : IO.Ref (Option (String × Observation))) (claimant : UInt64)
    (epoch : Option Nat := none) : IO View := do
  let resource := "deployment/" ++ target.name
  unless target.claimant == claimant do throw (IO.userError "wrong worker claimant")
  last.set none
  let previous ← pending.swap none
  let json ← invoke exe args #["get", resource]
  let now ← IO.ofExcept (inspect config history scope target json (previous.map Prod.fst) epoch)
  if let some (_, ack) := previous then
    unless now.generation ≥ ack.generation && now.activation == ack.activation do
      throw (IO.userError "worker activation changed after acknowledgement")
  let resources ← if now.view.desired && now.current then
    some <$> selected exe args target "pods,replicasets"
  else pure none
  let view ← IO.ofExcept (now.resolve config target resources)
  last.set (some now)
  return view

private def setWorker (config : Config) (history scope : String) (target : Target)
    (exe : System.FilePath) (args : Array String) (last : IO.Ref (Option Observation))
    (pending : IO.Ref (Option (String × Observation))) (epoch : Option Nat)
    (claimant : UInt64) (version : String) (desired : Bool) : IO Unit := do
  let resource := "deployment/" ++ target.name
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
  let planned := planPatch target version before.view.desired desired before.activation revision
  let json ← invoke exe args #["patch", resource, "--type=merge", "-p", planned.body.compress]
  let ack ← IO.ofExcept (inspect config history scope target json (some planned.revision) epoch)
  unless ack.view.version != version && ack.view.desired == desired &&
      ack.activation == planned.expectedActivation && ack.generation ≥ before.generation do
    throw (IO.userError "unconfirmed worker Deployment change")
  if desired then pending.set (some (planned.revision, ack))

/-- Serialize calls for this claimant. Match the previous observation by
version. Activation from zero requires a current drain and an empty Pod
list. Only that transition changes the template. Keep fencing delayed
writes on retries without restarting the worker. -/
private def providerFor (epoch : Option Nat) (config : Config) (history scope : String) (target : Target) : IO Provider := do
  let (exe, args) ← IO.ofExcept config.client
  unless validName target.name && !target.uid.trimAscii.isEmpty do
    throw (IO.userError "invalid worker name or UID")
  let last ← IO.mkRef (none : Option Observation)
  let pending ← IO.mkRef (none : Option (String × Observation))
  return {
    observe := fun claimant => observe config history scope target exe args last pending claimant epoch
    set := setWorker config history scope target exe args last pending epoch }

/-- A single externally serialized writer. Stop it before switching to takeover. -/
public def provider (config : Config) (history scope : String) (target : Target) : IO Provider :=
  providerFor none config history scope target

private def install (epoch : Nat) (ledger : Ledger) (config : Config) (history scope : String)
    (target : Target) : IO Provider := do
  let writer ← providerFor (some epoch) config history scope target
  let (exe, args) ← IO.ofExcept config.client
  let resource := "deployment/" ++ target.name
  let original ← invoke exe args #["get", resource]
  let before ← IO.ofExcept (inspect config history scope target original)
  let labels ← IO.ofExcept <| Hydra.Config.decodeObj original fun obj =>
    Hydra.Config.fieldWith obj "metadata" fun metadata =>
      Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj metadata fun metaObj =>
        Hydra.Config.fieldWith metaObj "labels" (Hydra.Config.Validate.ofExcept ∘ Json.getObj?)
  if let some value := labels.get? ownerKey then
    let text ← IO.ofExcept value.getStr?
    let some prior := text.toNat? | throw (IO.userError "invalid Deployment scaler owner")
    unless 0 < prior && prior < epoch && text == toString prior do
      throw (IO.userError "expected an earlier Deployment scaler owner")
  -- Test the issuing ledger after acquiring the version, including for
  -- installation itself. Do not refresh the version on conflict.
  discard <| ledger.observe target.claimant
  let body := ownerPatch target before.view.version epoch
  let reply ← invoke exe args #["patch", resource, "--type=merge", "-p", body.compress]
  let ack ← IO.ofExcept (inspect config history scope target reply none (some epoch))
  unless ack.view.version != before.view.version && ack.generation == before.generation &&
      ack.activation == before.activation &&
      (← IO.ofExcept (Hydra.Config.decodeObj reply (Hydra.Config.field (α := Json) · "spec"))) ==
        (← IO.ofExcept (Hydra.Config.decodeObj original (Hydra.Config.field (α := Json) · "spec"))) do
    throw (IO.userError "unconfirmed Deployment scaler takeover")
  return { writer with set := fun who version desired => do
    discard <| ledger.observe who
    writer.set who version desired }

/-- Supply the positive, non-reused epoch and ledger of one enrollment
and its entire validated roster. The caller establishes this correspondence.
Stop earlier unfenced writers and their retry loops before migration.
Both histories must survive failover without rollback. Only participating
writers may change scale and ownership. Serialize
calls for each claimant through its effect. The pinned UID and opaque
version identify one uninterrupted Deployment history.

Release no writers until all metadata changes are acknowledged and all
claimants rechecked. Earlier requests may commit on targets not yet
fenced. A conflict, lost reply or partial installation requires a new
enrollment, with no rollback of installed labels. This orders API writes,
not later Pod effects or readiness. -/
public def takeover (epoch : Nat) (ledger : Ledger) (config : Config) (history scope : String)
    (targets : Array Target) : IO (Array Provider) := do
  unless 0 < epoch && !targets.isEmpty do
    throw (IO.userError "expected a scaler epoch and roster")
  let writers ← targets.mapM (install epoch ledger config history scope)
  for target in targets do discard <| ledger.observe target.claimant
  return writers

end Hydra.Controller.WarmPool.Kubernetes
