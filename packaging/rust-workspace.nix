# One dependency build (cargoArtifacts) shared by every workspace crate, so
# CI only recompiles hydra's own crates.
{
  lib,
  callPackage,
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
  # Keep embedded SQL alongside Rust. Other workspace-wide inputs include
  # the offline SQLx descriptions and schemas compiled by build scripts.
  sources = lib.fileset.fileFilter (file: file.hasExt "rs" || file.hasExt "sql");
  schemas = lib.fileset.fileFilter (file: file.hasExt "proto") ../subprojects/proto;
  config = lib.fileset.fileFilter (file: file.hasExt "toml") ../.cargo;
  queries = lib.fileset.fileFilter (file: file.hasExt "json") ../.sqlx;
  src = lib.fileset.toSource {
    root = ../.;
    fileset = lib.fileset.unions [
      ../Cargo.toml
      ../Cargo.lock
      ../clippy.toml
      config
      queries
      ../subprojects/hydra-queue-runner/Cargo.toml
      (sources ../subprojects/hydra-queue-runner/src)
      (sources ../subprojects/hydra-queue-runner/examples)
      ../subprojects/hydra-builder/Cargo.toml
      (sources ../subprojects/hydra-builder/src)
      ../subprojects/hydra-evaluator/Cargo.toml
      (sources ../subprojects/hydra-evaluator/src)
      ../subprojects/hydra-ws/Cargo.toml
      (sources ../subprojects/hydra-ws/src)
      ../subprojects/hydra-ad-hoc/Cargo.toml
      (sources ../subprojects/hydra-ad-hoc/src)
      (sources ../subprojects/crates)
      (lib.fileset.fileFilter (
        file:
        lib.elem file.name [
          "Cargo.toml"
          "sqlx.toml"
          "LICENSE"
        ]
      ) ../subprojects/crates)
      # For unit tests which want to spin up a fresh database
      ../subprojects/hydra/sql/hydra.sql
      schemas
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

  # Include dev-dependencies only for the crate under test. Follow build scripts and all
  # target tables. Cargo resolves versions, features and platform predicates.
  workspaceDeps = (lib.importTOML ../Cargo.toml).workspace.dependencies;
  localDeps =
    {
      key,
      testRoot ? false,
    }:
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
      section:
      paths (section.dependencies or { })
      ++ paths (section.build-dependencies or { })
      ++ lib.optionals testRoot (paths (section.dev-dependencies or { }))
    ) ([ manifest ] ++ builtins.attrValues (manifest.target or { }));

  componentSource =
    {
      crate,
      testRoot ? false,
    }:
    let
      members = map (m: m.key) (
        builtins.genericClosure {
          startSet = [
            {
              key = crate;
              inherit testRoot;
            }
          ];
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
          config
          queries
        ]
        ++ lib.optional (lib.elem ../subprojects/crates/proto members) schemas
        ++ lib.optional (lib.elem ../subprojects/crates/test-utils members) ../subprojects/hydra/sql/hydra.sql
        ++ lib.concatMap (dir: [
          (dir + "/Cargo.toml")
          (sources (dir + "/src"))
          (lib.fileset.maybeMissing (dir + "/build.rs"))
          (lib.fileset.maybeMissing (dir + "/sqlx.toml"))
        ]) members
      );
    };

  # Cargo still needs targets for every manifest in the workspace. Reuse
  # Crane's dependency skeleton for members outside the selected target's closure.
  dummySrc = craneLib.mkDummySrc commonArgs;
  componentArgs = args: {
    src = componentSource args;
    postPatch = ''
      cp -r --update=none ${dummySrc}/subprojects .
    '';
  };
  buildHydraBinary =
    { crate, meta }:
    let
      pname = (lib.importTOML (crate + "/Cargo.toml")).package.name;
    in
    craneLib.buildPackage (
      buildArgs
      // componentArgs { inherit crate; }
      // {
        inherit pname;
        cargoBuildExtraArgs = "--bin ${pname}";
        meta = {
          mainProgram = pname;
          license = lib.licenses.gpl3Only;
          platforms = lib.platforms.unix;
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

  protoTests = callPackage ../subprojects/crates/proto/package.nix {
    inherit craneLib;
    testArgs =
      crate:
      commonArgs
      // componentArgs {
        inherit crate;
        testRoot = true;
      }
      // {
        inherit cargoArtifacts;
        doInstallCargoArtifacts = false;
      };
  };

  hydra-builder = callPackage ../subprojects/hydra-builder/package.nix { inherit buildHydraBinary; };

  hydra-queue-runner = callPackage ../subprojects/hydra-queue-runner/package.nix {
    inherit buildHydraBinary;
  };

  hydra-evaluator = callPackage ../subprojects/hydra-evaluator/package.nix {
    inherit buildHydraBinary;
  };

  hydra-ws = callPackage ../subprojects/hydra-ws/package.nix { inherit buildHydraBinary; };

  hydra-ad-hoc = callPackage ../subprojects/hydra-ad-hoc/package.nix { inherit buildHydraBinary; };
}
