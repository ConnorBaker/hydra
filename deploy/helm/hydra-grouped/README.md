# Grouped Hydra service releases

This application chart owns the **namespaced, public service resources** of a
new grouped installation. It is not the standalone chart in `../hydra` and
is not an installation or recovery command. Use the grouped installer with
the same Hydra revision, installation evidence and trusted Nix render. It
must check the namespace UID, writers, receipts, routing, roster, live
controllers and scale profile **before** changing releases. Never interpret a
missing or failed Helm revision as permission to initialize or repeat a writer.

## Interface

Pass one JSON object on stdin: `component` (below), `resources` (the nonempty
array of corresponding Kubernetes objects, not a Kubernetes List), and
`externalScale: true` **only** for an externally owned Deployment. Everything
is in the existing `hydra-fleet` namespace. Release names are exactly
`hydra-<component>`. For example, given an already prepared component file:

```sh
chart=deploy/helm/hydra-grouped
component=$(jq -er .component < component.json)
helm lint --strict "$chart" -n hydra-fleet -f - < component.json
helm template "hydra-$component" "$chart" -n hydra-fleet -f - < component.json
```

The installer uses the ordinary Helm 4 release operation at the appropriate
phase, not `kubectl apply` on template output:

```sh
# Only after confirming the release is absent, including retained history:
helm install "hydra-$component" "$chart" -n hydra-fleet --server-side=true \
  --no-hooks --wait=hookOnly --timeout=600s -f - < component.json
# For a verified deployed release, not a retry of the install above:
helm upgrade "hydra-$component" "$chart" -n hydra-fleet --server-side=true \
  --no-hooks --wait=hookOnly --timeout=600s --reset-values -f - < component.json
```

Do not use `--take-ownership`, change profiles, reuse values from a previous
render or uninstall/roll back releases as a recovery mechanism. Dropping an
object from a Helm release can **delete** it. `externalScale` describes the
original ownership split; changing it on an installed fleet is unsafe.
`helm lint` uses a synthetic release name and logs ignored `fail` checks;
verify the real release name and namespace with `helm template` as well.

| Component | Objects in this release |
| --- | --- |
| `network` | Foundation ServiceAccounts (`hydra-scaler`, `hydra-cache-reader`, `hydra-cache-writer`), scaler Role and RoleBinding, default-deny NetworkPolicy, and paired Services and ingress NetworkPolicies for `highs`, `gateway`, both evaluators, every named worker and optional `staging-cache`. |
| `highs` | Planner Deployment and PodDisruptionBudget (PDB). With `externalScale: true`, PDB only. |
| `staging-cache` | Built-in staging Deployment and PDB. Omit this release for external staging. |
| `scaler` | Scaler Deployment, PDB and immutable ConfigMap (`kubeconfig` with a token **path**, `scaler.json` with the verified worker UIDs). |
| `coordinator` | Four-client Deployment, PDB and one immutable ConfigMap (shared and both lane schedules, both reconcile files). With `externalScale: true`, omit the Deployment. |
| `gateway` | Gateway/proxy Deployment, PDB, immutable ConfigMap (`gateway.json`) and the optional `gateway` Ingress. With `externalScale: true`, omit the Deployment. |
| `eval-a`, `eval-b` | Always `externalScale: true`. Only the corresponding immutable ConfigMap (`evaluator.json`) and, for elastic profiles, its zero-unavailable PDB. |
| `<name>-scale` | One `autoscaling/v2` CPU HPA targeting the matching **external** Deployment. Only `highs`, `gateway`, `coordinator`, `eval-a` and `eval-b` can have this release. |

Fixed service Deployments have exactly two replicas. The installer seeds
elastic Deployments at two **on create only**, preserving the live replica
count on subsequent template-only updates. Install the HPA only after the
target is ready; check `ScalingActive` and rollout separately. Evaluator
Deployments are always create-only under the installer’s active-producer
fence, including fixed listeners. Their HPAs disable scale-down. Neither
Helm nor this chart reads or writes the scale of an external Deployment.
Worker Deployments and worker config remain with their UID-guarded installer
and scaler. The optional `gateway-tls` overlay stays outside these releases.

## Trust boundary

The chart checks ownership, field sets, selectors, role commands, mount and
privilege boundaries, scale policy and local references. It emits one JSON
object per Helm document, preserving values except for object key and resource order and the mandatory
`helm.sh/resource-policy: keep` annotation on immutable ConfigMaps. Retain old
configuration until independent removal is safe. Only fixed Deployments may
carry a checked `metadata.uid` for an existing object. It checks the renderer’s ten-hex immutable ConfigMap suffix
against the serialized file map. File bodies remain **strings**; they are not
re-serialized as YAML or evaluated as templates. Helm supplies live release
ownership metadata at installation.

This is not a sandbox for untrusted manifests. Only the trusted renderer can
bind identities, configuration contents, image digests, network settings and
controller annotations to an approved installation across releases. The
installer must keep credentials, private keys, bootstrap/roster jobs and original operator checkpoints
out of Helm values and release history. Public runtime configuration includes
the lane setup receipts embedded in schedules, ledger identifiers and worker
UIDs. Treat Helm history as sensitive and restrict access accordingly. It is
not the operator’s independent recovery evidence. Secrets are
**referenced**, never created here. The only non-digest image form is for
the local preloaded test fleet. There are no hooks, database writers for
initialization, provider lookups or implicit adoption paths.
