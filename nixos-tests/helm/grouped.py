"""Offline contract checks for grouped releases. No cluster or operator state."""

import json
import subprocess
import sys
from copy import deepcopy
from hashlib import sha256

import yaml

chart = sys.argv[1]
namespace = "hydra-fleet"


def helm(command, values, *args, ns=namespace, release=None):
    name = [release or "hydra-" + values["component"]] if command == "template" else []
    return subprocess.run(
        ["helm", command, *name, chart, "-n", ns, "-f", "-", *args],
        input=json.dumps(values), text=True, capture_output=True, check=False,
    )


def check(values):
    lint = helm("lint", values, "--strict")
    assert not lint.returncode, (lint.stdout, lint.stderr)
    rendered = helm("template", values)
    assert not rendered.returncode, rendered.stderr

    # Compare the full typed objects, independent of Helm's kind ordering.
    def inventory(objects):
        return sorted(json.dumps(obj, sort_keys=True) for obj in objects)
    expected = deepcopy(values["resources"])
    for obj in expected:
        if obj["kind"] == "ConfigMap":
            obj["metadata"]["annotations"] = {"helm.sh/resource-policy": "keep"}
    assert inventory(yaml.safe_load_all(rendered.stdout)) == inventory(expected)


def reject(values, reason, **kwargs):
    result = helm("template", values, **kwargs)
    assert result.returncode and reason in result.stderr, (reason, result.stderr)


if not __debug__:
    sys.exit("chart checks require assertions")

# A single frozen stateless service, not a second implementation of the fleet renderer.
fixed = yaml.safe_load("""
component: highs
resources:
  - apiVersion: policy/v1
    kind: PodDisruptionBudget
    metadata: {name: highs, namespace: hydra-fleet}
    spec:
      minAvailable: 1
      selector: &selector {matchLabels: &labels {app.kubernetes.io/name: highs}}
  - apiVersion: apps/v1
    kind: Deployment
    metadata: {name: highs, namespace: hydra-fleet}
    spec:
      replicas: 2
      selector: *selector
      strategy: {type: RollingUpdate, rollingUpdate: {maxSurge: 1, maxUnavailable: 0}}
      template:
        metadata: {labels: *labels}
        spec:
          automountServiceAccountToken: false
          terminationGracePeriodSeconds: 60
          securityContext: {fsGroup: 1000, seccompProfile: {type: RuntimeDefault}}
          topologySpreadConstraints:
            - {labelSelector: *selector, maxSkew: 1, topologyKey: topology.kubernetes.io/zone, whenUnsatisfiable: ScheduleAnyway}
          volumes: [{name: tmp, emptyDir: {}}]
          containers:
            - name: planner
              command: [/bin/hydra-scheduler-highs]
              args: ["0.0.0.0:50080"]
              image: example.invalid/hydra@sha256:0000000000000000000000000000000000000000000000000000000000000000
              readinessProbe: {grpc: {port: 50080}}
              resources: {requests: {cpu: 250m, memory: 512Mi}}
              securityContext:
                allowPrivilegeEscalation: false
                capabilities: {drop: [ALL]}
                readOnlyRootFilesystem: true
                runAsGroup: 1000
                runAsNonRoot: true
                runAsUser: 1000
              volumeMounts: [{name: tmp, mountPath: /tmp}]
""")
check(fixed)
pdb, deployment = fixed["resources"]
checked = deepcopy(fixed)
checked["resources"][1]["metadata"]["uid"] = "fixed-1"
check(checked)
checked["resources"][0]["metadata"]["uid"] = "wrong-kind"
reject(checked, "UID preconditions")
external = {"component": "highs", "externalScale": True, "resources": [pdb]}
check(external)
reject(fixed, "expected release", release="hydra-scaler")
reject(fixed, "expected release", ns="default")
reject(fixed | {"externalScale": True}, "expected [")
reject(external | {"externalScale": False}, "expected [")
reject(fixed | {"resources": [pdb, deployment, pdb]}, "duplicate")
reject(fixed | {"resources": [pdb, deployment | {"apiVersion": "apps/v2"}]}, "wrong API")
reject(fixed | {"component": "gateway"}, "foreign")
for field, value in [("name", "bad.name"), ("namespace", "default"), ("annotations", {"helm.sh/hook": "pre-install"})]:
    bad = deepcopy(fixed)
    bad["resources"][1]["metadata"][field] = value
    reject(bad, "schema")
    lint = helm("lint", bad, "--strict")
    assert lint.returncode and "[ERROR]" in lint.stdout, (lint.stdout, lint.stderr)
for kind in ("Namespace", "Secret", "Job", "Pod", "ClusterRole"):
    reject(fixed | {"resources": [deployment | {"kind": kind}]}, "schema")
for path, value in [
    (("replicas",), 1),
    (("replicas",), 3),
    (("replicas",), 2.5),
    (("replicas",), "2"),
    (("template", "spec", "hostNetwork"), True),
    (("template", "spec", "automountServiceAccountToken"), True),
    (("template", "spec", "serviceAccountName"), "hydra-scaler"),
    (("template", "spec", "containers", 0, "securityContext", "privileged"), True),
    (("template", "spec", "containers", 0, "command"), ["/bin/sh"]),
    (("template", "spec", "containers", 0, "envFrom"), [{"secretRef": {"name": "other"}}]),
]:
    bad = deepcopy(fixed)
    spec = bad["resources"][1]["spec"]
    for part in path[:-1]:
        spec = spec[part]
    spec[path[-1]] = value
    reject(bad, "unexpected Deployment fields")


# Protected listeners have immutable literal config even without a PDB.
def listener_config(body):
    data = {"evaluator.json": body}
    digest = sha256(json.dumps(data, separators=(",", ":")).encode()).hexdigest()[:10]
    return {
        "apiVersion": "v1", "kind": "ConfigMap", "immutable": True, "data": data,
        "metadata": {"name": "eval-a-" + digest, "namespace": namespace},
    }


config = listener_config(
    '{"postgresJournal":{"service":"journal_a"},"example":"{{ .Release.Name }} <&>\\n---", "id":18446744073709551615}'
)
listener = {"component": "eval-a", "externalScale": True, "resources": [config]}
check(listener)
wrong = listener_config('{"postgresJournal":{"service":"journal_b"}}')
reject(listener | {"resources": [wrong]}, "wrong evaluator journal")
private = listener_config('{"postgresJournal":{"service":"journal_a"},"password":"not allowed"}')
reject(listener | {"resources": [private]}, "public grouped configuration")
reject(listener | {"externalScale": False}, "invalid externalScale")
reject(listener | {"resources": [config | {"data": {"evaluator.json": {}}}]}, "schema")
reject(listener | {"resources": [config | {"data": {"evaluator.json": "{}"}}]}, "wrong immutable")
reject(listener | {"resources": [config, deployment | {"metadata": {"name": "eval-a", "namespace": namespace}}]}, "expected [")

scale = yaml.safe_load("""
component: eval-a-scale
resources:
  - apiVersion: autoscaling/v2
    kind: HorizontalPodAutoscaler
    metadata: {name: eval-a, namespace: hydra-fleet, labels: {hydra.io/control-scaling: cpu-v1}}
    spec:
      scaleTargetRef: {apiVersion: apps/v1, kind: Deployment, name: eval-a}
      minReplicas: 2
      maxReplicas: 3
      metrics: [{type: Resource, resource: {name: cpu, target: {type: Utilization, averageUtilization: 70}}}]
      behavior:
        scaleDown: {selectPolicy: Disabled}
        scaleUp: {stabilizationWindowSeconds: 0, policies: [{type: Pods, value: 1, periodSeconds: 60}]}
""")
check(scale)
for target in ("scaler", "staging-cache", "worker-a"):
    reject(scale | {"component": target + "-scale"}, "schema")
for patch in [{"minReplicas": 1}, {"maxReplicas": 4}, {"scaleTargetRef": {"name": "worker-a"}},
              {"behavior": {"scaleDown": {"selectPolicy": "Max"}}}]:
    bad = deepcopy(scale)
    bad["resources"][0]["spec"].update(patch)
    reject(bad, "unexpected HorizontalPodAutoscaler fields")
reject({"component": "network", "resources": [deployment]}, "missing service account")
