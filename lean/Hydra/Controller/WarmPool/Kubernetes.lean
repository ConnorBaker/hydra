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

private def ready (deployment : Json) (generation : Nat) : Except String Bool := do
  let some status ← deployment.getObjValAs? (Option Json) "status" | return false
  let count := fun name => do
    return (← status.getObjValAs? (Option Nat) name).getD 0
  return (← count "observedGeneration") == generation &&
    (← count "replicas") == 1 && (← count "updatedReplicas") == 1 &&
    (← count "readyReplicas") == 1 && (← count "availableReplicas") == 1 &&
    (← count "unavailableReplicas") == 0 && (← count "terminatingReplicas") == 0

/-- Check both the pinned Deployment and the worker template. The optional
revision witnesses the last acknowledged update on the subsequent GET. -/
public def decode (config : Config) (history scope : String) (target : Target) (deployment : Json)
    (revision : Option String := none) : Except String View := do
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
  checkLabels (← (← spec.getObjVal? "template").getObjVal? "metadata") target
  if let some expected := revision then
    unless (← (← metadata.getObjVal? "labels").getObjValAs? String revisionKey) == expected do
      throw "missing worker scale revision"
  let replicas ← spec.getObjValAs? Nat "replicas"
  unless replicas ≤ 1 && (← (← spec.getObjVal? "strategy").getObjValAs? String "type") == "Recreate" &&
      !(← spec.getObjValAs? (Option Bool) "paused").getD false do
    throw "expected an unpaused single worker Deployment"
  return { version, desired := replicas == 1, ready := replicas == 1 && (← ready deployment generation) }

private def patch (target : Target) (version revision : String) (desired : Bool) : Json :=
  Json.mkObj [
    ("metadata", Json.mkObj [
      ("uid", toJson target.uid), ("resourceVersion", toJson version),
      ("labels", Json.mkObj [(revisionKey, toJson revision)])]),
    ("spec", Json.mkObj [("replicas", toJson (if desired then 1 else 0 : Nat))])]

/-- Serialize calls for this claimant. A merge patch checks both UID and
resourceVersion. Even a 1 → 1 write changes a Deployment label outside the
pod template. Acknowledging the same version cannot fence a delayed 1 → 0.
Require a fresh read bearing that write before the controller can reopen. -/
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
  let pending ← IO.mkRef (none : Option String)
  return {
    observe := fun claimant => do
      unless target.claimant == claimant do throw (IO.userError "wrong worker claimant")
      let revision ← pending.get
      pending.set none
      let json ← invoke #["get", resource]
      IO.ofExcept (decode config history scope target json revision)
    set := fun claimant version desired => do
      unless target.claimant == claimant && !version.trimAscii.isEmpty do
        throw (IO.userError "wrong claimant or empty worker resourceVersion")
      let revision := Hydra.Hex.encode (← IO.getRandomBytes 16)
      let body := patch target version revision desired
      let json ← invoke #["patch", resource, "--type=merge", "-p", body.compress]
      let ack ← IO.ofExcept (decode config history scope target json (some revision))
      unless ack.version != version && ack.desired == desired do
        throw (IO.userError "unconfirmed worker Deployment change")
      if desired then pending.set (some revision) }

end Hydra.Controller.WarmPool.Kubernetes
