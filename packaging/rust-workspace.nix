# One dependency build (cargoArtifacts) shared by every workspace crate, so
# CI only recompiles hydra's own crates.
{
  lib,
  version,
  craneLib,
  protobuf,
  pkg-config,
  rust-jemalloc-sys,
  postgresql_17,

  stdenv,
  freebsd,
  xz,

  # Features are a property of the workspace, not of an individual crate: cargo
  # resolves them once for the whole `--workspace` build, so a per-crate knob
  # would just fork the build. Override this on the scope to move every crate
  # at once.
  withOtel ? false,
}:
let
  src = lib.fileset.toSource {
    root = ../.;
    fileset = lib.fileset.unions [
      ../Cargo.toml
      ../Cargo.lock
      ../clippy.toml
      ../.cargo
      ../.sqlx
      ../subprojects/hydra-queue-runner/Cargo.toml
      ../subprojects/hydra-queue-runner/src
      ../subprojects/hydra-queue-runner/examples
      ../subprojects/hydra-builder/Cargo.toml
      ../subprojects/hydra-builder/src
      ../subprojects/hydra-evaluator/Cargo.toml
      ../subprojects/hydra-evaluator/src
      ../subprojects/hydra-ws/Cargo.toml
      ../subprojects/hydra-ws/src
      ../subprojects/hydra-ad-hoc/Cargo.toml
      ../subprojects/hydra-ad-hoc/src
      ../subprojects/crates
      # For unit tests which want to spin up a fresh database
      ../subprojects/hydra/sql/hydra.sql
      ../subprojects/proto
    ];
  };

  commonArgs = {
    inherit src;
    pname = "hydra-rust-workspace";
    version = "0.0.0";
    strictDeps = true;
    __structuredAttrs = true;

    nativeBuildInputs = [
      pkg-config
      protobuf
    ];

    buildInputs = [
      rust-jemalloc-sys
    ]
    ++ lib.optionals stdenv.hostPlatform.isFreeBSD [
      freebsd.libgeom
      xz
    ];
  };

  cargoArtifacts = craneLib.buildDepsOnly commonArgs;

  # A virtual manifest rejects a bare `--features`, so name the members. Every
  # member that has the feature gets it: enabling it for only some of them
  # would fork the workspace build.
  features = lib.optionals withOtel [
    "hydra-builder/otel"
    "hydra-queue-runner/otel"
    "hydra-ws/otel"
    "hydra-ad-hoc/otel"
  ];

  # Keep workspace feature unification (including optional dependencies)
  # for every binary. --bin restricts the build roots without the feature
  # changes caused by selecting a single package with --package.
  cargoExtraArgs = lib.concatStringsSep " " (
    [ "--locked --workspace" ]
    ++ lib.optional (features != [ ]) "--features ${lib.concatStringsSep "," features}"
  );
  buildArgs = commonArgs // {
    inherit version cargoExtraArgs;
    # Share the matching dependency build across telemetry-enabled binaries.
    cargoArtifacts =
      if withOtel then
        craneLib.buildDepsOnly (commonArgs // { inherit cargoExtraArgs; })
      else
        cargoArtifacts;
    doCheck = false;
  };
  workspace = craneLib.buildPackage buildArgs;

  # Follow local production dependencies, including build scripts and all
  # target tables. Cargo resolves versions, features and platform predicates.
  workspaceDeps = (lib.importTOML ../Cargo.toml).workspace.dependencies;
  localDeps =
    { key }:
    let
      manifest = lib.importTOML (key + "/Cargo.toml");
      paths =
        table:
        lib.concatLists (
          lib.mapAttrsToList (
            name: dep:
            if dep ? path then
              [ { key = key + "/${dep.path}"; } ]
            else if dep.workspace or false && workspaceDeps.${name} ? path then
              [ { key = ../. + "/${workspaceDeps.${name}.path}"; } ]
            else
              [ ]
          ) table
        );
    in
    lib.concatMap (
      section: paths (section.dependencies or { }) ++ paths (section.build-dependencies or { })
    ) ([ manifest ] ++ builtins.attrValues (manifest.target or { }));

  componentSource =
    pname:
    let
      members = map (m: m.key) (
        builtins.genericClosure {
          startSet = [ { key = ../subprojects + "/${pname}"; } ];
          operator = localDeps;
        }
      );
    in
    lib.fileset.toSource {
      root = ../.;
      fileset = lib.fileset.unions (
        [
          ../Cargo.toml
          ../Cargo.lock
          ../.cargo
          ../.sqlx
        ]
        ++ lib.optional (lib.elem ../subprojects/crates/proto members) ../subprojects/proto
        ++ lib.concatMap (dir: [
          (dir + "/Cargo.toml")
          (dir + "/src")
          (lib.fileset.maybeMissing (dir + "/build.rs"))
          (lib.fileset.maybeMissing (dir + "/sqlx.toml"))
        ]) members
      );
    };

  # Cargo still needs targets for every manifest in the workspace. Reuse
  # Crane's dependency skeleton for members outside this binary's closure.
  dummySrc = craneLib.mkDummySrc commonArgs;
  mkCrate =
    { pname, meta }:
    craneLib.buildPackage (
      buildArgs
      // {
        inherit pname;
        src = componentSource pname;
        postPatch = ''
          cp -r --update=none ${dummySrc}/subprojects .
        '';
        cargoBuildExtraArgs = "--bin ${pname}";
        meta = {
          mainProgram = pname;
        }
        // meta;
      }
    );

  # Lints with the default features only: enabling more would not match
  # `cargoArtifacts` and recompile every dependency.
  clippy = craneLib.cargoClippy (
    commonArgs
    // {
      inherit cargoArtifacts;
      cargoClippyExtraArgs = "--workspace --all-targets -- -D warnings";
    }
  );

  # Runs the workspace's unit tests. DB tests spin up their own Postgres via
  # `test-utils`, so it only has to be on PATH.
  tests = craneLib.cargoNextest (
    commonArgs
    // {
      inherit cargoArtifacts;
      nativeBuildInputs = commonArgs.nativeBuildInputs ++ [ postgresql_17 ];
      cargoNextestExtraArgs = "--workspace";
    }
  );

  # Lints feature-gated code (e.g. `otel`) too, at the cost of its own
  # dependency build, since the features change the dependency graph.
  allFeaturesArgs = commonArgs // {
    cargoExtraArgs = "--locked --workspace --all-features";
  };
  clippyAll = craneLib.cargoClippy (
    allFeaturesArgs
    // {
      cargoArtifacts = craneLib.buildDepsOnly allFeaturesArgs;
      cargoClippyExtraArgs = "--all-targets -- -D warnings";
    }
  );
in
{
  inherit
    cargoArtifacts
    workspace
    clippy
    clippyAll
    tests
    ;

  hydra-builder = mkCrate {
    pname = "hydra-builder";
    meta.description = "Hydra builder (Rust)";
  };

  hydra-queue-runner = mkCrate {
    pname = "hydra-queue-runner";
    meta.description = "Hydra queue runner (Rust)";
  };

  hydra-evaluator = mkCrate {
    pname = "hydra-evaluator";
    meta.description = "Hydra evaluator (Rust)";
  };

  hydra-ws = mkCrate {
    pname = "hydra-ws";
    meta.description = "Hydra ws server (Rust)";
  };

  hydra-ad-hoc = mkCrate {
    pname = "hydra-ad-hoc";
    meta.description = "hydra-ad-hoc (experimental, optional): Hydra Builds for ad hoc jobs and ad hoc store usage, over the nix daemon protocol";
  };
}
