# This probe uses private chunk and pack modules from the pinned workspace.
# Build it as a separate binary with that workspace's dependency graph.
{ tribuchet }:

tribuchet.overrideAttrs (previous: {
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
})
