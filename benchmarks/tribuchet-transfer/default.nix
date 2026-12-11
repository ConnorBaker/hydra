{
  pkgs,
  tribuchet,
}:

let
  probe = tribuchet.overrideAttrs (previous: {
    pname = "tribuchet-transfer-probe";
    postPatch = (previous.postPatch or "") + ''
      cp ${./probe.rs} crates/tribuchet/src/transfer_probe.rs
      cat >> crates/tribuchet/Cargo.toml <<'TOML'

      [[bin]]
      name = "tribuchet-transfer-probe"
      path = "src/transfer_probe.rs"
      TOML
    '';
    buildPhase = ''
      runHook preBuild
      cargoBuildLog=$(mktemp cargoBuildLogXXXX.json)
      cargoWithProfile build --locked -p tribuchet --bin tribuchet-transfer-probe \
        --message-format json-render-diagnostics > "$cargoBuildLog"
      runHook postBuild
    '';
    doCheck = false;
    meta = (previous.meta or { }) // {
      mainProgram = "tribuchet-transfer-probe";
    };
  });
in
assert pkgs.stdenv.hostPlatform.isLinux;
pkgs.writeShellApplication {
  name = "tribuchet-transfer-benchmark";
  inheritPath = false;
  runtimeInputs = [
    pkgs.coreutils
    pkgs.git
    pkgs.python3
  ];
  text = ''
    mkdir -p .lake/tmp
    export TMPDIR="$PWD/.lake/tmp"
    exec python3 ${./run.py} \
      ${pkgs.lib.getExe probe} ${pkgs.nix}/bin/nix-store "$@"
  '';
}
