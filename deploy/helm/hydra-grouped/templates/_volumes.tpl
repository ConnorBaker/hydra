{{/* A closed set of mount/source pairs. No role can add an arbitrary secret,
     host path, token projection or writable mount to the application Pod. */}}
{{- define "grouped.volumes" -}}
  {{- $name := index . 0 -}}
  {{- $config := index . 1 -}}
  {{- $volumes := index . 2 -}}
  {{- $mounts := index . 3 -}}
  {{- $tmp := dict "name" "tmp" "mountPath" "/tmp" -}}
  {{- $scratch := dict "name" "tmp" "emptyDir" (dict) -}}
  {{- $expected := list $scratch -}}
  {{- $main := list $tmp -}}
  {{- if $config -}}
    {{- $source := dict "configMap" (dict "name" $config) -}}
    {{- $volume := dict "name" "config" "configMap" $source.configMap -}}
    {{- $secret := "hydra-postgres-control" -}}
    {{- if eq $name "scaler" -}}
      {{- $secret = "hydra-postgres-worker" -}}
      {{- $ca := dict "configMap" (dict "name" "kube-root-ca.crt" "items" (list (dict "key" "ca.crt" "path" "ca.crt"))) -}}
      {{- $token := dict "serviceAccountToken" (dict "expirationSeconds" 3600 "path" "token") -}}
      {{- $volume = dict "name" "scaler" "projected" (dict "defaultMode" 288 "sources" (list $source $ca $token)) -}}
    {{- end -}}
    {{- $pg := dict "name" "postgres" "secret" (dict "defaultMode" 288 "secretName" $secret) -}}
    {{- $private := dict "name" "pg-private" "emptyDir" (dict "medium" "Memory" "sizeLimit" "1Mi") -}}
    {{- $expected = list $volume $scratch $pg $private -}}
    {{- $main = list (dict "name" $volume.name "mountPath" (printf "/run/hydra/%s" $volume.name) "readOnly" true)
          (dict "name" "pg-private" "mountPath" "/run/hydra/postgres" "readOnly" true) $tmp -}}
  {{- else if eq $name "staging-cache" -}}
    {{- $key := dict "name" "staging-key" "secret" (dict "defaultMode" 256 "secretName" "hydra-staging-key") -}}
    {{- $keyMount := dict "name" "staging-key" "mountPath" "/run/hydra-staging" "readOnly" true -}}
    {{- if eq (first $volumes).name "nix-var" -}}
      {{- $expected = list (dict "name" "nix-var" "emptyDir" (dict)) $key $scratch -}}
      {{- $main = list (dict "name" "nix-var" "mountPath" "/nix/var") $keyMount $tmp -}}
    {{- else -}}
      {{- $socket := "/nix/var/nix/daemon-socket" -}}
      {{- $roots := "/var/lib/hydra-nix" -}}
      {{- $expected = list
            (dict "name" "nix-store" "hostPath" (dict "path" "/nix/store" "type" "DirectoryOrCreate"))
            (dict "name" "nix-socket" "hostPath" (dict "path" $socket "type" "DirectoryOrCreate"))
            (dict "name" "nix-roots" "hostPath" (dict "path" $roots "type" "DirectoryOrCreate")) $key $scratch -}}
      {{- $main = list
            (dict "name" "nix-store" "mountPath" "/host/nix/store" "readOnly" true)
            (dict "name" "nix-socket" "mountPath" $socket "readOnly" true)
            (dict "name" "nix-roots" "mountPath" $roots "readOnly" false) $keyMount $tmp -}}
    {{- end -}}
  {{- end -}}
  {{- if ne (mustToJson $volumes) (mustToJson $expected) }}{{ fail (printf "invalid %s volumes or config reference" $name) }}{{ end -}}
  {{- $_ := set $mounts "main" $main -}}
  {{- $_ := set $mounts "tmp" $tmp -}}
{{- end -}}
