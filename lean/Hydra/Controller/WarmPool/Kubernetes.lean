module

public import Hydra.Controller.WarmPool
public import Lean.Data.Json
import Hydra.Hex

/-! One pinned Deployment per claimant. The operator provides a trusted
kubectl or K3s executable and kubeconfig. Only this controller writes scale.
Neither successful submission nor an old ready count proves availability. -/

namespace Hydra.Controller.WarmPool.Kubernetes

open Lean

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
  path.isAbsolute && !path.toString.contains '\x00'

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
  let labels ← metadata.getObjVal? "labels"
  unless (← labels.getObjValAs? String "hydra.io/worker") == target.name &&
      (← labels.getObjValAs? String "hydra.io/claimant") == toString target.claimant &&
      (← labels.getObjValAs? String "hydra.io/autoscale") == "true" do
    throw "unexpected worker identity or unmanaged Deployment"

private def revisionKey := "hydra.io/scale-revision"
private def activationKey := "hydra.io/activation"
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
  drained : Bool

-- Omitted counts may include unknown terminating Pods. Require a
-- separate empty LIST before allowing a new activation.
private def currentCounts (deployment : Json) (generation replicas : Nat) : Except String Bool := do
  let some status ← deployment.getObjValAs? (Option Json) "status" | return false
  let count := fun name => do
    return (← status.getObjValAs? (Option Nat) name).getD 0
  return (← count "observedGeneration") == generation &&
    (← count "replicas") == replicas && (← count "updatedReplicas") == replicas &&
    (← count "readyReplicas") == replicas && (← count "availableReplicas") == replicas &&
    (← count "unavailableReplicas") == 0 && (← count "terminatingReplicas") == 0

private def inspect (config : Config) (history scope : String) (target : Target) (deployment : Json)
    (revision : Option String := none) : Except String Observation := do
  let metadata ← deployment.getObjVal? "metadata"
  let spec ← deployment.getObjVal? "spec"
  let version ← metadata.getObjValAs? String "resourceVersion"
  let generation ← metadata.getObjValAs? Nat "generation"
  unless (← deployment.getObjValAs? String "apiVersion") == "apps/v1" &&
      (← deployment.getObjValAs? String "kind") == "Deployment" &&
      (← metadata.getObjValAs? String "namespace") == config.«namespace» &&
      (← metadata.getObjValAs? String "name") == target.name &&
      (← metadata.getObjValAs? String "uid") == target.uid &&
      !(← metadata.getObj?).contains "deletionTimestamp" &&
      !version.trimAscii.isEmpty && generation > 0 do
    throw "invalid or replaced worker Deployment"
  let pins ← metadata.getObjVal? "annotations"
  unless (← pins.getObjValAs? String "hydra.io/history") == history &&
      (← pins.getObjValAs? String "hydra.io/scope") == scope do
    throw "worker Deployment history or scope mismatch"
  checkLabels metadata target
  let template ← (← spec.getObjVal? "template").getObjVal? "metadata"
  checkLabels template target
  let labels ← metadata.getObjVal? "labels"
  let scale ← labels.getObjValAs? (Option String) revisionKey
  if let some expected := revision then
    unless scale == some expected do throw "missing worker scale revision"
  let activation ← labels.getObjValAs? (Option String) activationKey
  unless activation == (← (← template.getObjVal? "labels").getObjValAs? (Option String) activationKey) &&
      activation.isSome == scale.any (·.startsWith activePrefix) do
    throw "inconsistent worker activation labels"
  if let some stamp := activation then
    let some prior := (stamp.drop activePrefix.length).toString.toNat?
      | throw "invalid worker activation label"
    unless 0 < prior && prior < generation && stamp == activationRevision prior do
      throw "expected a worker activation from an earlier generation"
  let replicas ← spec.getObjValAs? Nat "replicas"
  unless replicas ≤ 1 && (← (← spec.getObjVal? "strategy").getObjValAs? String "type") == "Recreate" &&
      !(← spec.getObjValAs? (Option Bool) "paused").getD false do
    throw "expected an unpaused single worker Deployment"
  let current ← currentCounts deployment generation replicas
  return ⟨⟨version, replicas == 1, replicas == 1 && current⟩, generation, activation,
    replicas == 0 && current⟩

/-- Validate a Deployment and report its own readiness. The provider
separately checks the selected Pods at the activation boundary. -/
public def decode (config : Config) (history scope : String) (target : Target) (deployment : Json)
    (revision : Option String := none) : Except String View :=
  Observation.view <$> inspect config history scope target deployment revision

private def checkPods (config : Config) (target : Target) (activation : Option String)
    (pods : Json) : Except String Unit := do
  unless (← pods.getObjValAs? String "apiVersion") == "v1" &&
      ["List", "PodList"].contains (← pods.getObjValAs? String "kind") do
    throw "expected a worker Pod list"
  let items ← pods.getObjValAs? (Array Json) "items"
  if let some metadata ← pods.getObjValAs? (Option Json) "metadata" then
    unless (← metadata.getObjValAs? (Option String) "continue").getD "" == "" do
      throw "incomplete worker Pod list"
  let some expected := activation | do
    unless items.isEmpty do throw "worker Pods still present"
    return
  let #[pod] := items | throw "expected exactly one worker Pod"
  let metadata ← pod.getObjVal? "metadata"
  checkLabels metadata target
  let status ← pod.getObjVal? "status"
  let conditions ← status.getObjValAs? (Array Json) "conditions"
  let ready ← conditions.filterM fun c => return (← c.getObjValAs? String "type") == "Ready"
  let #[condition] := ready | throw "expected one Pod readiness condition"
  unless (← pod.getObjValAs? String "apiVersion") == "v1" &&
      (← pod.getObjValAs? String "kind") == "Pod" &&
      (← metadata.getObjValAs? String "namespace") == config.«namespace» &&
      !(← metadata.getObjValAs? String "name").trimAscii.isEmpty &&
      !(← metadata.getObjValAs? String "uid").trimAscii.isEmpty &&
      !(← metadata.getObj?).contains "deletionTimestamp" &&
      (← (← metadata.getObjVal? "labels").getObjValAs? String activationKey) == expected &&
      (← condition.getObjValAs? String "status") == "True" do
    throw "expected a ready Pod of the current worker activation"

private def patch (target : Target) (version revision : String) (desired rotate : Bool) : Json :=
  let marker := [(activationKey, toJson revision)]
  let template := Json.mkObj [("metadata", Json.mkObj [("labels", Json.mkObj marker)])]
  Json.mkObj [
    ("metadata", Json.mkObj [
      ("uid", toJson target.uid), ("resourceVersion", toJson version),
      ("labels", Json.mkObj ((revisionKey, toJson revision) :: if rotate then marker else []))]),
    ("spec", Json.mkObj (("replicas", toJson (if desired then 1 else 0 : Nat)) ::
      if rotate then [("template", template)] else []))]

/-- Serialize calls for this claimant. Match the previous observation by
version. Activation from zero requires a current drain and an empty Pod
list. Only that transition changes the template. Keep fencing delayed
writes on retries without restarting the worker. -/
public def provider (config : Config) (history scope : String) (target : Target) : IO Provider := do
  let (exe, args) ← IO.ofExcept config.client
  unless validName target.name && !target.uid.trimAscii.isEmpty do
    throw (IO.userError "invalid worker name or UID")
  let resource := "deployment/" ++ target.name
  let invoke := fun (command : Array String) => do
    let result ← IO.Process.output { cmd := exe.toString, args := args ++ command ++ #["-o", "json"] }
    unless result.exitCode == 0 do
      throw (IO.userError s!"Kubernetes command failed with exit code {result.exitCode}")
    IO.ofExcept (Json.parse result.stdout)
  let selector := s!"hydra.io/worker={target.name},hydra.io/claimant={target.claimant},hydra.io/autoscale=true"
  let pods := fun activation => do
    let list ← invoke #["get", "pods", "-l", selector, "--chunk-size=0"]
    IO.ofExcept (checkPods config target activation list)
  let last ← IO.mkRef (none : Option Observation)
  let pending ← IO.mkRef (none : Option (String × Observation))
  return {
    observe := fun claimant => do
      unless target.claimant == claimant do throw (IO.userError "wrong worker claimant")
      last.set none
      let previous ← pending.swap none
      let json ← invoke #["get", resource]
      let now ← IO.ofExcept (inspect config history scope target json (previous.map Prod.fst))
      if let some (_, ack) := previous then
        unless now.generation ≥ ack.generation && now.activation == ack.activation do
          throw (IO.userError "worker activation changed after acknowledgement")
        if now.view.ready && now.activation.isSome then pods now.activation
      last.set (some now)
      return now.view
    set := fun claimant version desired => do
      let some before ← last.swap none | throw (IO.userError "missing worker observation")
      unless target.claimant == claimant && before.view.version == version do
        throw (IO.userError "wrong claimant or worker resourceVersion")
      let rotate := desired && !before.view.desired
      let revision ← if rotate then do
        unless before.drained do throw (IO.userError "worker drain not yet observed")
        pods none
        pure (activationRevision before.generation)
      else do
        let nonce := Hydra.Hex.encode (← IO.getRandomBytes 16)
        pure (if before.activation.isSome then activePrefix ++ nonce else nonce)
      let body := patch target version revision desired rotate
      let json ← invoke #["patch", resource, "--type=merge", "-p", body.compress]
      let ack ← IO.ofExcept (inspect config history scope target json (some revision))
      let expected := nextActivation before.activation before.view.desired desired revision
      unless ack.view.version != version && ack.view.desired == desired && ack.activation == expected &&
          ack.generation ≥ before.generation do
        throw (IO.userError "unconfirmed worker Deployment change")
      if desired then pending.set (some (revision, ack)) }

end Hydra.Controller.WarmPool.Kubernetes
