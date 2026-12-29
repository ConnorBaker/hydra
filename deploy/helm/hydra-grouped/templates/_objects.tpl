{{/* Build just the selected API object. Equality catches fields that would be
     silently dropped by construction. JSON is YAML-safe even for file data. */}}
{{- define "grouped.object" -}}
  {{- $input := first . -}}
  {{- $object := merge (pick $input "apiVersion" "kind" "metadata") (last .) -}}
  {{- if ne (mustToJson $input) (mustToJson $object) -}}
    {{- fail (printf "unexpected %s fields for %s" $input.kind $input.metadata.name) -}}
  {{- end -}}
  {{- /* A superseded hash may still be mounted by an old ReplicaSet. */ -}}
  {{- if eq $input.kind "ConfigMap" -}}
    {{- $_ := set $object.metadata "annotations" (dict "helm.sh/resource-policy" "keep") -}}
  {{- end -}}
  {{- printf "---\n%s\n" (mustToJson $object) -}}
{{- end -}}

{{- define "grouped.config" -}}
  {{- $name := first . -}}
  {{- $cm := last . -}}
  {{- $files := dict "scaler" (list "kubeconfig" "scaler.json") "gateway" (list "gateway.json")
        "coordinator" (list "lane-a-schedule.json" "lane-b-schedule.json" "reconcile-a.json" "reconcile-b.json" "shared-schedule.json") -}}
  {{- $expected := index $files $name | default (list "evaluator.json") -}}
  {{- $digest := mustToRawJson $cm.data | sha256sum | trunc 10 -}}
  {{- if or (ne $cm.metadata.name (printf "%s-%s" $name $digest)) (ne (mustToJson (keys $cm.data | sortAlpha)) (mustToJson $expected)) -}}
    {{- fail "wrong immutable ConfigMap identity or files" -}}
  {{- end -}}
  {{- range $file, $body := $cm.data -}}
    {{- /* Inspect only; the original file, not the decoded JSON, is mounted. */ -}}
    {{- $doc := mustFromJson $body -}}
    {{- if or (not (kindIs "map" $doc)) (regexMatch `(?i)"(password|token|credentials|secret|privateKey|signingKey|client-key-data|client-certificate-data)":|-----BEGIN .*PRIVATE KEY` (mustToJson $doc)) -}}
      {{- fail "expected public grouped configuration only" -}}
    {{- end -}}
    {{- if eq $file "kubeconfig" -}}
      {{- $cluster := dict "name" "local" "cluster" (dict "server" "https://kubernetes.default.svc" "certificate-authority" "/run/hydra/scaler/ca.crt") -}}
      {{- $context := dict "name" "hydra" "context" (dict "cluster" "local" "user" "scaler" "namespace" "hydra-fleet") -}}
      {{- $user := dict "name" "scaler" "user" (dict "tokenFile" "/run/hydra/scaler/token") -}}
      {{- $kube := dict "apiVersion" "v1" "kind" "Config" "current-context" "hydra" "clusters" (list $cluster) "contexts" (list $context) "users" (list $user) -}}
      {{- if not (deepEqual $doc $kube) }}{{ fail "expected in-cluster scaler kubeconfig" }}{{ end -}}
    {{- else if eq $file "scaler.json" -}}
      {{- $client := dict "kubeconfig" "/run/hydra/scaler/kubeconfig" "kubectl" "/bin/kubectl" "namespace" "hydra-fleet" -}}
      {{- if or (not (deepEqual $doc.kubernetes $client)) (not $doc.workers) }}{{ fail "expected in-cluster scaler" }}{{ end -}}
      {{- $uids := dict -}}
      {{- range $worker := $doc.workers -}}
        {{- if or (not (hasPrefix "worker-" $worker.name)) (not $worker.uid) (hasKey $uids $worker.uid) }}{{ fail "invalid scaler worker identity" }}{{ end -}}
        {{- $_ := set $uids $worker.uid true -}}
      {{- end -}}
    {{- else if eq $file "evaluator.json" -}}
      {{- if ne $doc.postgresJournal.service (replace "eval-" "journal_" $name) }}{{ fail "wrong evaluator journal" }}{{ end -}}
    {{- else if eq $file "gateway.json" -}}
      {{- if ne (len $doc.remote.managedWarmQueues) 2 }}{{ fail "expected both gateway lanes" }}{{ end -}}
    {{- else if ne $doc.groupedManaged true }}{{ fail "expected grouped coordinator configuration" }}{{ end -}}
  {{- end -}}
  {{- include "grouped.object" (list $cm (dict "data" $cm.data "immutable" true)) -}}
{{- end -}}

{{- define "grouped.scale" -}}
  {{- $name := .metadata.name -}}
  {{- $util := (first .spec.metrics).resource.target.averageUtilization -}}
  {{- if not (regexMatch `^([4-8][0-9]|90)$` (mustToJson $util)) }}{{ fail "expected integer CPU target 40..90" }}{{ end -}}
  {{- $up := dict "stabilizationWindowSeconds" 0 "policies" (list (dict "type" "Pods" "value" 1 "periodSeconds" 60)) -}}
  {{- $down := dict "stabilizationWindowSeconds" 600 "policies" (list (dict "type" "Pods" "value" 1 "periodSeconds" 120)) -}}
  {{- if hasPrefix "eval-" $name }}{{ $down = dict "selectPolicy" "Disabled" }}{{ end -}}
  {{- $target := dict "type" "Utilization" "averageUtilization" $util -}}
  {{- $metric := dict "type" "Resource" "resource" (dict "name" "cpu" "target" $target) -}}
  {{- $ref := dict "kind" "Deployment" "apiVersion" "apps/v1" "name" $name -}}
  {{- $spec := dict "scaleTargetRef" $ref "minReplicas" 2 "maxReplicas" 3 "metrics" (list $metric) "behavior" (dict "scaleUp" $up "scaleDown" $down) -}}
  {{- include "grouped.object" (list . (dict "spec" $spec)) -}}
{{- end -}}

{{- define "grouped.ingress" -}}
  {{- $host := (first .spec.rules).host -}}
  {{- if or (gt (len $host) 253) (not (regexMatch `^[a-z0-9]([a-z0-9-]{0,61}[a-z0-9])?(\.[a-z0-9]([a-z0-9-]{0,61}[a-z0-9])?)+$` $host)) -}}
    {{- fail "expected gateway DNS name" -}}
  {{- end -}}
  {{- $backend := dict "service" (dict "name" "gateway" "port" (dict "number" 8080)) -}}
  {{- $path := dict "backend" $backend "path" "/api/v1/" "pathType" "Prefix" -}}
  {{- $rule := dict "host" $host "http" (dict "paths" (list $path)) -}}
  {{- $spec := dict "rules" (list $rule) "ingressClassName" (required "missing ingress class" .spec.ingressClassName) -}}
  {{- include "grouped.object" (list . (dict "spec" $spec)) -}}
{{- end -}}
