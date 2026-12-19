{
  pkgs,
  leanRuntime,
  detachedWorker,
  fresh ? false,
  publicationClosure ? false,
  liveInputDirectory ? null,
  extraContents ? [ ],
}:
let
  inherit (pkgs) lib;
  inherit (pkgs.stdenv.hostPlatform) system;
  processManager = pkgs.callPackage ../../packages/substrates/nix/implementations/linux-process/package.nix { };
  worker = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-worker-postgres.wrapPod {
    inherit detachedWorker processManager;
  };
  contents = "realized by the Kubernetes warm worker\n";
  jobFor =
    suffix:
    pkgs.writeText "managed-warm-pod-job${suffix}.nix" (
      lib.optionalString publicationClosure ''
        let
          dependency = derivation {
            name = "hydra-managed-private-publication-leaf";
            system = "${system}";
            builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
            allowSubstitutes = false;
            args = [ "-ec" "printf 'private publication dependency\\n' > \"$out\"" ];
          };
        in
      ''
      + ''
        derivation {
          name = "hydra-managed-warm-pod-output${suffix}";
          system = "${system}";
          builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
          coreutils = builtins.storePath "${pkgs.coreutils}";
          allowSubstitutes = false;${lib.optionalString publicationClosure "\n  inherit dependency;"}${
            lib.optionalString (liveInputDirectory != null)
              "\n  fixtureInput = builtins.toFile \"hydra-live-evaluation-input\" (builtins.readFile \"${liveInputDirectory}/input\");"
          }
          args = [ "-ec" ${builtins.toJSON ''
            "$coreutils/bin/mkfifo" "$PWD/release"
            exec 4<> "$PWD/release"
            IFS= read -r -t 180 signal <&4
            test "$signal" = release
            printf '%s' ${lib.escapeShellArg contents} > "$out"${lib.optionalString publicationClosure ''

              printf '%s\n' "$dependency" >> "$out"
            ''}${
              lib.optionalString (liveInputDirectory != null) ''

                "$coreutils/bin/cat" "$fixtureInput" >> "$out"
              ''
            }
          ''} ];
        }
      ''
    );
  job = jobFor "";
  freshJob = jobFor "-fresh";
  stage = pkgs.writeShellScriptBin "managed-warm-pod-entry" ''
    set -eu
    ${pkgs.coreutils}/bin/chmod 0700 /execution
    ${
      lib.optionalString (liveInputDirectory == null)
        "${pkgs.nix}/bin/nix-instantiate --store local ${job}${lib.optionalString fresh "; ${pkgs.nix}/bin/nix-instantiate --store local ${freshJob}"}\n"
    }exec ${lib.getExe worker} /config/worker.json
  '';
  # Resolve the FIFO only in a live non-root sandbox in this Pod.
  gate = pkgs.writeShellScriptBin "managed-warm-pod-sandbox" ''
    set -eu
    for process in /proc/[0-9]*; do
      fifo="$process/root/build/release"
      if test -p "$fifo" &&
         test "$(${pkgs.coreutils}/bin/stat -Lc %u "$fifo")" = 30000 &&
         test "$(${pkgs.coreutils}/bin/readlink "$process/ns/mnt")" != "$(${pkgs.coreutils}/bin/readlink /proc/1/ns/mnt)" &&
         test "$(${pkgs.coreutils}/bin/readlink "$process/exe")" = "${pkgs.bash}/bin/bash"; then
        printf '%s\n' "$fifo"
        exit 0
      fi
    done
    exit 1
  '';
  # The worker has a private local store in its writable container layer.
  workerImage = pkgs.dockerTools.buildLayeredImage {
    name = "hydra-managed-warm-stock-pod";
    tag =
      if liveInputDirectory != null then
        "live-staging"
      else if publicationClosure then
        "publication"
      else
        "fixture";
    contents = [
      pkgs.busybox
      stage
      gate
    ]
    ++ extraContents;
    includeNixDB = true;
    extraCommands = ''
      mkdir -p etc/nix root tmp
      chmod 1777 tmp
      cat > etc/passwd <<'PASSWD'
      root:x:0:0:root:/root:/bin/sh
      nixbld1:x:30000:30000:Nix build user:/var/empty:/bin/sh
      PASSWD
      cat > etc/group <<'GROUP'
      root:x:0:
      nixbld:x:30000:nixbld1
      GROUP
      cat > etc/nix/nix.conf <<'NIX'
      experimental-features = nix-command flakes
      build-users-group = nixbld
      builders =
      substitute = false
      sandbox = true
      sandbox-build-dir = /build
      NIX
    '';
    config.Env = [
      "PATH=/bin"
      "HOME=/root"
      "USER=root"
    ];
  };
  image = "docker.io/library/${workerImage.imageName}:${workerImage.imageTag}";
in
{
  inherit
    worker
    workerImage
    image
    stage
    gate
    job
    freshJob
    contents
    ;
}
