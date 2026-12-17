{
  pkgs,
  worker,
  name ? "hydra-managed-warm-worker-postgres-pod",
  tag ? "stock",
  extraContents ? [ ],
}:
let
  inherit (pkgs) lib;
  imageContents = [
    worker
    pkgs.busybox
    pkgs.cacert
    pkgs.nix
  ]
  ++ extraContents;
  buildUsers = lib.range 1 32;
  buildUserNames = map (i: "nixbld${toString i}") buildUsers;
  # The only source is the Docker archive produced by this Nix build.
  conversionPolicy = pkgs.writeText "${name}-conversion-policy.json" (
    builtins.toJSON {
      default = [ { type = "reject"; } ];
      transports.docker-archive."" = [ { type = "insecureAcceptAnything"; } ];
    }
  );
  dockerArchive = pkgs.dockerTools.buildLayeredImage {
    inherit name tag;
    contents = imageContents;
    includeNixDB = true;
    extraCommands = ''
      mkdir -p etc/nix root tmp
      chmod 0700 root
      chmod 1777 tmp
      cat > etc/passwd <<'PASSWD'
      root:x:0:0:root:/root:/bin/sh
      ${lib.concatMapStringsSep "\n" (
        i: "nixbld${toString i}:x:${toString (29999 + i)}:30000:Nix build user:/var/empty:/bin/sh"
      ) buildUsers}
      PASSWD
      cat > etc/group <<'GROUP'
      root:x:0:
      nixbld:x:30000:${lib.concatStringsSep "," buildUserNames}
      GROUP
      cat > etc/nix/nix.conf <<'NIX'
      experimental-features = nix-command flakes
      store = local
      build-users-group = nixbld
      builders =
      substitute = false
      substituters =
      sandbox = true
      sandbox-fallback = false
      sandbox-build-dir = /build
      NIX
    '';
    config = {
      Entrypoint = [ "/bin/hydra-managed-warm-worker-postgres-pod" ];
      User = "0:0";
      Env = [
        "PATH=/bin"
        "HOME=/root"
        "USER=root"
        "NIX_SSL_CERT_FILE=/etc/ssl/certs/ca-bundle.crt"
      ];
    };
  };
in
assert pkgs.stdenv.hostPlatform.isLinux;
pkgs.runCommand "${name}-oci.tar"
  {
    nativeBuildInputs = [ pkgs.skopeo ];
    passthru = {
      inherit (dockerArchive) imageName imageTag;
      inherit imageContents;
    };
    meta = {
      description = "Stock Linux Hydra PostgreSQL worker OCI image";
      platforms = lib.platforms.linux;
    };
  }
  ''
    umask 022
    layout="$TMPDIR/oci"
    skopeo --tmpdir "$TMPDIR" --policy ${conversionPolicy} copy ${lib.escapeShellArg "docker-archive:${dockerArchive}"} "oci:$layout:"${lib.escapeShellArg tag}
    tar --create --file "$out" --directory "$layout" --format=ustar --sort=name \
      --mtime=@1 --owner=0 --group=0 --numeric-owner blobs index.json oci-layout
  ''
