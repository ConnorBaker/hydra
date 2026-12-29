{{/* No evaluator or HPA target enters this constructor. A control component
     is a complete group; in particular a coordinator is four clients. */}}
{{- define "grouped.deployment" -}}
  {{- $dep := first . -}}
  {{- $name := $dep.metadata.name -}}
  {{- $config := last . -}}
  {{- $pod := $dep.spec.template.spec -}}
  {{- $roles := dict "highs" (list "planner") "staging-cache" (list "staging")
        "scaler" (list "scaler") "gateway" (list "gateway" "proxy")
        "coordinator" (list "scheduler" "observer" "reconciler-a" "reconciler-b") -}}
  {{- $expected := required "not a fixed service" (index $roles $name) -}}
  {{- $image := (first $pod.containers).image -}}
  {{- if not (regexMatch `^([a-z0-9.-]+(:[0-9]+)?/[a-z0-9._/-]+@sha256:[0-9a-f]{64}|docker\.io/library/hydra-[a-z0-9-]+:example)$` $image) -}}
    {{- fail "expected the pinned control image or offline test image" -}}
  {{- end -}}
  {{- $labels := dict "app.kubernetes.io/name" $name -}}
  {{- $selector := dict "matchLabels" $labels -}}
  {{- $meta := dict "labels" $labels -}}
  {{- if eq $name "gateway" }}{{ $_ := set $meta "annotations" (dict "hydra.io/registration" "registration-v2") }}{{ end -}}
  {{- $security := dict "seccompProfile" (dict "type" "RuntimeDefault") -}}
  {{- if ne $name "staging-cache" }}{{ $_ := set $security "fsGroup" 1000 }}{{ end -}}
  {{- $spread := dict "labelSelector" $selector "maxSkew" 1 "topologyKey" "topology.kubernetes.io/zone" "whenUnsatisfiable" "ScheduleAnyway" -}}
  {{- $workload := dict "securityContext" $security "automountServiceAccountToken" false
        "terminationGracePeriodSeconds" 60 "topologySpreadConstraints" (list $spread) -}}
  {{- if $dep.metadata.labels -}}
    {{- if not (has $name (list "scaler" "staging-cache")) }}{{ fail "cannot own a scaled Deployment" }}{{ end -}}
    {{- $_ := set $spread "whenUnsatisfiable" "DoNotSchedule" -}}
    {{- $_ := set $spread "nodeAffinityPolicy" "Honor" -}}
    {{- $_ := set $spread "nodeTaintsPolicy" "Honor" -}}
    {{- $terms := $pod.affinity.nodeAffinity.requiredDuringSchedulingIgnoredDuringExecution.nodeSelectorTerms -}}
    {{- $groups := (first (first $terms).matchExpressions) -}}
    {{- if or (ne $groups.operator "In") (ne (len $groups.values) 2) (ne (len (uniq $groups.values)) 2) -}}
      {{- fail "expected two service node groups" -}}
    {{- end -}}
    {{- $term := dict "matchExpressions" (list (pick $groups "key" "operator" "values")) -}}
    {{- $nodes := dict "requiredDuringSchedulingIgnoredDuringExecution" (dict "nodeSelectorTerms" (list $term)) -}}
    {{- $_ := set $workload "affinity" (dict "nodeAffinity" $nodes) -}}
  {{- end -}}
  {{- if eq $name "scaler" }}{{ $_ := set $workload "serviceAccountName" "hydra-scaler" }}{{ end -}}
  {{- $mounts := dict -}}
  {{- include "grouped.volumes" (list $name $config $pod.volumes $mounts) -}}
  {{- $_ := set $workload "volumes" $pod.volumes -}}
  {{- $containers := list -}}
  {{- range $i, $role := $expected -}}
    {{- $container := dict -}}
    {{- include "grouped.container" (list $container (index $pod.containers $i) $role $image $mounts) -}}
    {{- $containers = append $containers $container -}}
  {{- end -}}
  {{- $_ := set $workload "containers" $containers -}}
  {{- if $config -}}
    {{- $init := dict -}}
    {{- include "grouped.container" (list $init (first $pod.initContainers) "prepare-postgres" $image $mounts) -}}
    {{- $_ := set $workload "initContainers" (list $init) -}}
  {{- end -}}
  {{- $strategy := dict "type" "RollingUpdate" "rollingUpdate" (dict "maxUnavailable" 0 "maxSurge" 1) -}}
  {{- $spec := dict "replicas" 2 "selector" $selector "strategy" $strategy "template" (dict "metadata" $meta "spec" $workload) -}}
  {{- include "grouped.object" (list $dep (dict "spec" $spec)) -}}
{{- end -}}

{{/* Commands are role-specific, never bootstrap/install-roster actions.
     Only the init container may read the database Secret projection. */}}
{{- define "grouped.container" -}}
  {{- $result := index . 0 -}}
  {{- $c := index . 1 -}}
  {{- $role := index . 2 -}}
  {{- $image := index . 3 -}}
  {{- $mounts := index . 4 -}}
  {{- $invocations := dict
        "planner" (list "hydra-scheduler-highs" "0.0.0.0:50080")
        "staging" (list "" "staging-cache")
        "scaler" (list "hydra-managed-warm-scaler-postgres" "/run/hydra/scaler/scaler.json")
        "scheduler" (list "hydra-scheduler-postgres" "schedule-managed-warm-shared-group" "/run/hydra/config/shared-schedule.json")
        "observer" (list "hydra-scheduler-postgres" "advertise-managed-warm-group" "/run/hydra/config/lane-a-schedule.json")
        "reconciler-a" (list "hydra-evaluation-reconciler-postgres" "--poll-roster" "/run/hydra/config/reconcile-a.json")
        "reconciler-b" (list "hydra-evaluation-reconciler-postgres" "--poll-roster" "/run/hydra/config/reconcile-b.json")
        "gateway" (list "hydra-web-gateway" "/run/hydra/config/gateway.json" "8089")
        "proxy" (list "socat" "TCP4-LISTEN:8080,bind=0.0.0.0,reuseaddr,fork" "TCP4:127.0.0.1:8089") -}}
  {{- $ctx := dict "allowPrivilegeEscalation" false "readOnlyRootFilesystem" true "capabilities" (dict "drop" (list "ALL")) -}}
  {{- if ne $role "staging" -}}
    {{- $_ := set $ctx "runAsNonRoot" true -}}
    {{- $_ := set $ctx "runAsUser" 1000 -}}
    {{- $_ := set $ctx "runAsGroup" 1000 -}}
  {{- end -}}
  {{- $_ := set $result "name" $role -}}
  {{- $_ := set $result "image" $image -}}
  {{- $_ := set $result "securityContext" $ctx -}}
  {{- $cpu := required "missing CPU request" $c.resources.requests.cpu -}}
  {{- $memory := required "missing memory request" $c.resources.requests.memory -}}
  {{- $_ := set $result "resources" (dict "requests" (dict "cpu" $cpu "memory" $memory)) -}}
  {{- if eq $role "prepare-postgres" -}}
    {{- $_ := set $result "command" (list "/bin/install" "-m" "0400" "/source/pg_service.conf" "/source/ca.pem" "/target/") -}}
    {{- $_ := set $result "volumeMounts" (list (dict "name" "postgres" "mountPath" "/source" "readOnly" true) (dict "name" "pg-private" "mountPath" "/target")) -}}
  {{- else -}}
    {{- $invocation := index $invocations $role -}}
    {{- if first $invocation }}{{ $_ := set $result "command" (list (printf "/bin/%s" (first $invocation))) }}{{ end -}}
    {{- $_ := set $result "args" (rest $invocation) -}}
    {{- if has $role (list "planner" "staging" "gateway" "proxy") -}}
      {{- $cmd := list "/bin/curl" "--fail" "--silent" "--max-time" "4" "http://127.0.0.1:8089/api/v1/ready" -}}
      {{- $probes := dict
            "planner" (dict "grpc" (dict "port" 50080))
            "staging" (dict "httpGet" (dict "path" "/nix-cache-info" "port" 8081))
            "gateway" (dict "exec" (dict "command" $cmd) "periodSeconds" 3 "timeoutSeconds" 5)
            "proxy" (dict "httpGet" (dict "path" "/api/v1/ready" "port" 8080) "periodSeconds" 3) -}}
      {{- $_ := set $result "readinessProbe" (index $probes $role) -}}
    {{- end -}}
    {{- if eq $role "proxy" }}{{ $_ := set $result "ports" (list (dict "name" "http" "containerPort" 8080)) }}{{ end -}}
    {{- if not (has $role (list "planner" "staging" "proxy")) -}}
      {{- $_ := set $result "env" (list (dict "name" "LEAN_NUM_THREADS" "value" "2") (dict "name" "HOME" "value" "/tmp")) -}}
    {{- end -}}
    {{- $_ := set $result "volumeMounts" (ternary (list $mounts.tmp) $mounts.main (eq $role "proxy")) -}}
  {{- end -}}
{{- end -}}
