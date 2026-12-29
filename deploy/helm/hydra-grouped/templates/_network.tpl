{{/* A single network release owns the default deny rule, the paired
     listeners and the scaler's namespaced grant over exactly this roster. */}}
{{- define "grouped.network" -}}
  {{- $objects := . -}}
  {{- range $name := list "hydra-cache-reader" "hydra-cache-writer" "hydra-scaler" -}}
    {{- $account := required "missing service account" (index $objects (printf "ServiceAccount/%s" $name)) -}}
    {{- include "grouped.object" (list $account (dict)) -}}
  {{- end -}}
  {{- $role := required "missing scaler Role" (index . "Role/hydra-scaler") -}}
  {{- $binding := required "missing scaler RoleBinding" (index . "RoleBinding/hydra-scaler") -}}
  {{- $workers := (first $role.rules).resourceNames -}}
  {{- if or (not $workers) (gt (len $workers) 32) (ne (len $workers) (len (uniq $workers))) }}{{ fail "invalid scaler roster" }}{{ end -}}
  {{- $rules := list
        (dict "apiGroups" (list "apps") "resources" (list "deployments") "resourceNames" $workers "verbs" (list "get" "patch"))
        (dict "apiGroups" (list "apps") "resources" (list "replicasets") "verbs" (list "list"))
        (dict "apiGroups" (list "") "resources" (list "pods") "verbs" (list "list")) -}}
  {{- $ref := dict "apiGroup" "rbac.authorization.k8s.io" "kind" "Role" "name" "hydra-scaler" -}}
  {{- $subject := dict "kind" "ServiceAccount" "name" "hydra-scaler" "namespace" "hydra-fleet" -}}
  {{- include "grouped.object" (list $role (dict "rules" $rules)) -}}
  {{- include "grouped.object" (list $binding (dict "roleRef" $ref "subjects" (list $subject))) -}}
  {{- $deny := required "missing default deny" (index . "NetworkPolicy/default-deny") -}}
  {{- $denySpec := dict "ingress" (list) "policyTypes" (list "Ingress") "podSelector" (dict "matchLabels" (dict)) -}}
  {{- include "grouped.object" (list $deny (dict "spec" $denySpec)) -}}

  {{- $ports := dict "highs" 50080 "gateway" 8080 "eval-a" 20060 "eval-b" 20060 -}}
  {{- $workerPeers := list -}}
  {{- $claimants := dict -}}
  {{- range $name := $workers -}}
    {{- if not (regexMatch `^worker-([ab]|[a-z][a-z0-9-]{0,29}[a-z0-9]-([1-9]|[12][0-9]|3[0-2]))$` $name) }}{{ fail "invalid scaler target" }}{{ end -}}
    {{- $service := required "missing worker Service" (index $objects (printf "Service/%s" $name)) -}}
    {{- $claim := index $service.spec.selector "hydra.io/claimant" -}}
    {{- if or (not (regexMatch `^[1-9][0-9]*$` $claim)) (hasKey $claimants $claim) }}{{ fail "invalid or duplicate worker claimant" }}{{ end -}}
    {{- $_ := set $claimants $claim $name -}}
    {{- $workerPeers = append $workerPeers (dict "podSelector" (dict "matchLabels" $service.spec.selector)) -}}
    {{- $_ := set $ports $name 20070 -}}
  {{- end -}}
  {{- if hasKey . "Service/staging-cache" }}{{ $_ := set $ports "staging-cache" 8081 }}{{ end -}}
  {{- if ne (int (add 6 (mul 2 (len $ports)))) (len $objects) }}{{ fail "unexpected network inventory" }}{{ end -}}
  {{- $app := "app.kubernetes.io/name" -}}
  {{- $coordinator := dict "podSelector" (dict "matchLabels" (dict $app "coordinator")) -}}
  {{- range $name, $port := $ports -}}
    {{- $service := required "missing paired Service" (index $objects (printf "Service/%s" $name)) -}}
    {{- $policy := required "missing paired NetworkPolicy" (index $objects (printf "NetworkPolicy/%s" $name)) -}}
    {{- $selector := dict $app $name -}}
    {{- $peers := list $coordinator -}}
    {{- if hasPrefix "worker-" $name -}}
      {{- $selector = dict "hydra.io/worker" $name "hydra.io/autoscale" "true" "hydra.io/claimant" (index $service.spec.selector "hydra.io/claimant") -}}
    {{- else if hasPrefix "eval-" $name -}}
      {{- $peers = list (dict "podSelector" (dict "matchLabels" (dict $app "gateway"))) $coordinator -}}
    {{- else if eq $name "gateway" -}}
      {{- $peers = list (dict "podSelector" (dict "matchLabels" (dict "hydra.io/submitter" "true"))) -}}
    {{- else if eq $name "staging-cache" -}}
      {{- $peers = $workerPeers -}}
    {{- end -}}
    {{- $listener := dict "port" $port "targetPort" $port "name" "http" -}}
    {{- if not (has $name (list "gateway" "staging-cache")) -}}
      {{- $_ := set $listener "name" "grpc" -}}
      {{- $_ := set $listener "appProtocol" "kubernetes.io/h2c" -}}
    {{- end -}}
    {{- $svc := dict "selector" $selector "ports" (list $listener) -}}
    {{- include "grouped.object" (list $service (dict "spec" $svc)) -}}
    {{- $portsTCP := list (dict "protocol" "TCP" "port" $port) -}}
    {{- $ingress := list (dict "from" $peers "ports" $portsTCP) -}}
    {{- if and (eq $name "gateway") (eq (len $policy.spec.ingress) 2) -}}
      {{- $cidr := (first (last $policy.spec.ingress).from).ipBlock.cidr -}}
      {{- $octet := `(0|[1-9][0-9]?|1[0-9]{2}|2[0-4][0-9]|25[0-5])` -}}
      {{- $private := printf `^(10\.%s|172\.(1[6-9]|2[0-9]|3[01])|192\.168)(\.%s){2}/([89]|[12][0-9]|3[0-2])$` $octet $octet -}}
      {{- $minimum := ternary 8 (ternary 12 16 (hasPrefix "172." $cidr)) (hasPrefix "10." $cidr) -}}
      {{- if or (not (regexMatch $private $cidr)) (lt (int (last (splitList "/" $cidr))) $minimum) -}}
        {{- fail "expected private gateway CIDR" -}}
      {{- end -}}
      {{- $ingress = append $ingress (dict "from" (list (dict "ipBlock" (dict "cidr" $cidr))) "ports" $portsTCP) -}}
    {{- end -}}
    {{- $spec := dict "ingress" $ingress "policyTypes" (list "Ingress") "podSelector" (dict "matchLabels" $selector) -}}
    {{- include "grouped.object" (list $policy (dict "spec" $spec)) -}}
  {{- end -}}
{{- end -}}
