{
  pkgs,
  image,
  worker,
}:
let
  inherit (pkgs) lib;
  stockRoots = [
    worker
    pkgs.busybox
    pkgs.cacert
    pkgs.nix
  ];
  expected = pkgs.closureInfo { rootPaths = stockRoots; };
in
pkgs.runCommand "hydra-managed-warm-worker-image-check"
  {
    nativeBuildInputs = [
      pkgs.jq
      pkgs.nix
      pkgs.skopeo
    ];
  }
  ''
    imageRoot="$TMPDIR/root"
    layout="$TMPDIR/oci"
    mkdir -p "$imageRoot" "$layout" "$out"
    skopeo --tmpdir "$TMPDIR" inspect --config "oci-archive:${image}:${image.imageTag}" > "$out/config.json"
    jq -e --arg architecture ${lib.escapeShellArg pkgs.stdenv.hostPlatform.go.GOARCH} '
      .os == "linux" and .architecture == $architecture and
      .config.Entrypoint == ["/bin/hydra-managed-warm-worker-postgres-pod"] and
      .config.User == "0:0" and (.config.Cmd // []) == [] and
      .config.Env == ["PATH=/bin", "HOME=/root", "USER=root", "NIX_SSL_CERT_FILE=/etc/ssl/certs/ca-bundle.crt"]
    ' "$out/config.json"

    tar -xf ${image} -C "$layout"
    jq -e '.imageLayoutVersion == "1.0.0"' "$layout/oci-layout"
    manifest=$(jq -er '.manifests | select(length == 1) | .[0].digest | sub("^sha256:"; "")' "$layout/index.json")
    jq -e '.schemaVersion == 2 and .mediaType == "application/vnd.oci.image.manifest.v1+json"' "$layout/blobs/sha256/$manifest"
    jq -er '.layers[].digest | sub("^sha256:"; "")' "$layout/blobs/sha256/$manifest" > "$TMPDIR/layers"
    while IFS= read -r layer; do
      if ! tar --extract --same-permissions --file "$layout/blobs/sha256/$layer" -C "$imageRoot" 2> "$TMPDIR/layer.log"; then
        cat "$TMPDIR/layer.log" >&2
        exit 1
      fi
    done < "$TMPDIR/layers"

    launcher=${lib.getExe worker}
    test "$(readlink "$imageRoot/bin/hydra-managed-warm-worker-postgres-pod")" = "$launcher"
    cmp "$imageRoot$launcher" "$launcher"
    test -x "$imageRoot$launcher"
    test "$(readlink "$imageRoot/bin/sh")" = busybox
    test "$(readlink "$imageRoot/bin/chmod")" = busybox
    test -x "$imageRoot$(readlink "$imageRoot/bin/busybox")"
    bundle=${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt
    test "$(readlink "$imageRoot/etc/ssl/certs/ca-bundle.crt")" = "$bundle"
    cmp "$imageRoot$bundle" "$bundle"
    test "$(stat -c %a "$imageRoot/root")" = 700
    test "$(stat -c %a "$imageRoot/tmp")" = 1777
    test -w "$imageRoot/nix/store"
    grep -Fx 'nixbld1:x:30000:30000:Nix build user:/var/empty:/bin/sh' "$imageRoot/etc/passwd"
    grep -Fx 'nixbld32:x:30031:30000:Nix build user:/var/empty:/bin/sh' "$imageRoot/etc/passwd"
    test "$(grep -c '^nixbld' "$imageRoot/etc/passwd")" = 32
    grep -E '^nixbld:x:30000:nixbld1,.*nixbld32$' "$imageRoot/etc/group"
    for setting in 'store = local' 'build-users-group = nixbld' 'builders =' 'substitute = false' \
      'substituters =' 'sandbox = true' 'sandbox-fallback = false'; do
      grep -Fx "$setting" "$imageRoot/etc/nix/nix.conf"
    done
    test ! -e "$imageRoot/execution"
    test ! -e "$imageRoot/run/hydra"
    test ! -e "$imageRoot/config"
    test ! -S "$imageRoot/nix/var/nix/daemon-socket/socket"
    test -s "$imageRoot/nix/var/nix/db/db.sqlite"

    # Only the runtime closure is shipped. Compare both the physical store
    # entries and the database's requisites for the packaged root set.
    sort ${expected}/store-paths > "$out/store-paths"
    find "$imageRoot/nix/store" -mindepth 1 -maxdepth 1 -name '*-*' -printf '/nix/store/%f\n' | sort > "$TMPDIR/layer-paths"
    cmp "$out/store-paths" "$TMPDIR/layer-paths"
    nix-store --store "local?root=$imageRoot" --query --requisites ${lib.escapeShellArgs stockRoots} \
      | sort -u > "$TMPDIR/registered-paths"
    cmp "$out/store-paths" "$TMPDIR/registered-paths"
  ''
