{
  pkgs,
  leanToolchain,
  withFixtures ? true,
}:

let
  inherit (pkgs) lib;
  inherit (pkgs.stdenv.hostPlatform) isLinux;
  # The shared graph also indexes the manual. Its dependencies belong to
  # the separate documentation build, including for the interpreter.
  graph = lib.filterAttrs (
    file: _:
    lib.any (prefix: lib.hasPrefix prefix file) [
      "lean/"
      "lean-tests/"
      "nixos-tests/"
      "examples/headless/"
    ]
  ) (builtins.fromJSON (builtins.readFile ./lean-imports.json));
  config = builtins.fromTOML (builtins.readFile ../lakefile.toml);
  production = import ./lean-components.nix {
    inherit lib graph;
    roles = import ./lean-roles.nix;
  } [ ];
  plan = import ./lean-components.nix {
    inherit lib graph;
    base = production.groups;
  };
  targets = dir: builtins.filter (target: target.srcDir == dir) config.lean_exe;
  verification = plan (targets "nixos-tests");
  example = plan (targets "examples/headless");
  allFiles = unit: unit.files ++ unit.inputs;
  external = files: lib.unique (lib.concatMap (file: graph.${file}.external) files);
  # A private import must not invalidate other applications' external artifacts.
  shared = lib.filterAttrs (_: unit: unit.shared) production.groups;
  sharedFiles = lib.concatMap (unit: unit.files) (builtins.attrValues shared);
  setupLake = import ./lean-prebuilt.nix {
    inherit pkgs leanToolchain;
    modules = external sharedFiles;
    commonModules = external (lib.intersectLists (production.libraries.direct or [ ]) sharedFiles);
  };
  leanShared = import ./lean-shared.nix { inherit pkgs leanToolchain; };
  helper = "hydra-managed-build";
  boundary = "lean/Hydra/Agent/NixExecutionBoundary.lean";
  # Lake reads both the dependency source and its traces. Each predecessor
  # exports only its own files. Copy source, link large artifacts read-only.
  stage = predecessors: ''
    mkdir -p .lake/build
    for group in ${lib.escapeShellArgs predecessors}; do
      cp -R --no-preserve=mode "$group/sources/." .
      cp -Rs --no-preserve=mode "$group/build/." .lake/build/
    done
  '';
  owns =
    library: file:
    let
      module = graph.${file}.module;
    in
    lib.hasPrefix "${library.srcDir}/" file
    && lib.any (root: module == root || lib.hasPrefix "${root}." module) (
      library.roots or [ library.name ]
    );
  build =
    groups: unit:
    let
      link = unit ? target;
      modules = external (allFiles unit);
      grpc = setupLake.hasGrpc modules;
      path = file: ../. + "/${file}";
      selected = builtins.filter (library: lib.any (owns library) (allFiles unit)) config.lean_lib;
      localConfig = config // {
        lean_lib = selected;
        # On Linux Lake puts moreLinkArgs before its default Lean archives.
        lean_exe = lib.optional link (
          unit.target
          // lib.optionalAttrs isLinux {
            moreLinkArgs =
              (unit.target.moreLinkArgs or [ ])
              ++ [ "-Wl,--as-needed" ]
              # Resolve the gRPC adapter against the same OpenSSL used for
              # its headers before Lean exposes its own crypto symbols.
              ++ lib.optionals grpc [
                "-L${lib.getLib pkgs.openssl}/lib"
                "-Wl,-rpath,${lib.getLib pkgs.openssl}/lib"
                "-lssl"
                "-lcrypto"
              ]
              ++ [
                "-lleanshared"
                "-lLake_shared"
                "-Wl,-rpath,${leanShared}/lib"
                "-Wl,-rpath,${leanShared.lake}/lib"
              ];
          }
        );
      };
      program = unit.target.name;
      targets = if link then [ program ] else map (file: "+${graph.${file}.module}:o") unit.files;
    in
    assert lib.assertMsg (
      !(isLinux && link && program == helper && builtins.elem boundary unit.inputs)
    ) "The managed build helper cannot import its execution boundary.";
    pkgs.stdenv.mkDerivation (
      {
        pname = if link then program else "hydra-module-${graph.${builtins.head unit.files}.module}";
        version = leanToolchain.version;
        src = lib.fileset.toSource {
          root = ../.;
          fileset = lib.fileset.unions (map path unit.files);
        };
        nativeBuildInputs = [
          leanToolchain
        ]
        ++ lib.optional grpc pkgs.pkg-config
        ++ lib.optional (isLinux && link) pkgs.patchelf;
        buildInputs = [ leanToolchain ] ++ lib.optional grpc pkgs.openssl;
        env.LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
        strictDeps = true;
        dontConfigure = true;
        dontFixup = !link;
        postPatch = lib.optionalString (isLinux && builtins.elem boundary unit.files) ''
          substituteInPlace ${boundary} \
            --replace-fail 'private def packagedBuildHelper : Option System.FilePath := none' \
              "private def packagedBuildHelper : Option System.FilePath := some \"${components.${helper}}/bin/${helper}\""
        '';
        buildPhase = ''
          runHook preBuild
          ${lib.optionalString (!link) ''
            mkdir -p "$out/sources"
            cp -R . "$out/sources/"
          ''}
          ${stage (map (dep: groups.${dep}) unit.deps)}
          ${setupLake.prepare {
            inherit modules;
            config = localConfig;
          }}
          lake build ${lib.escapeShellArgs targets}
          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
        ''
        + (
          if link then
            ''
              install -Dm755 ".lake/build/bin/${program}" "$out/bin/${program}"
              mkdir -p "$modules/lib/lean"
              (cd .lake/build/lib/lean
               find . -type f \( -name '*.olean*' -o -name '*.ilean' -o -name '*.ir*' \) \
                 ! -name '*.hash' -exec cp --parents -t "$modules/lib/lean" -- {} +)
            ''
          else
            ''
              find .lake/build -type l -delete
              mv .lake/build "$out/build"
            ''
        )
        + ''
          runHook postInstall
        '';
      }
      // lib.optionalAttrs link {
        outputs = [
          "out"
          "modules"
        ];
        meta = {
          mainProgram = program;
          outputsToInstall = [ "out" ];
        };
      }
      // lib.optionalAttrs (isLinux && link) (
        import ./lean-native-fixup.nix { inherit pkgs leanToolchain leanShared; }
      )
    );

  # Profiles are independent. Adding a verifier cannot repartition the
  # modules used to build a production program.
  compile =
    profile:
    let
      groups = lib.mapAttrs (
        _: unit: if unit.reuse == null then build groups unit else productionGroups.${unit.reuse}
      ) profile.groups;
    in
    {
      inherit groups;
      programs = lib.mapAttrs (_: build groups) profile.programs;
    };
  productionGroups = (compile production).groups;
  apps = lib.listToAttrs (
    map (target: lib.nameValuePair target.name (compile (plan [ target ])).programs.${target.name}) (
      targets "lean"
    )
  );
  verifiers = (compile verification).programs;
  components = apps // verifiers // (compile example).programs;
  farm =
    name: programs:
    pkgs.linkFarm name (
      lib.mapAttrsToList (program: drv: {
        name = "bin/${program}";
        path = lib.getExe drv;
      }) programs
    );
  binaries = farm "hydra-lean-production" apps;
  fixtures = farm "hydra-lean-fixtures" (apps // verifiers);

  # Only the interpreter needs the rest of the library, including adapter
  # proofs outside the Hydra umbrella import.
  libraries = builtins.filter (
    target:
    builtins.elem target.srcDir [
      "lean"
      "nixos-tests"
    ]
  ) config.lean_lib;
  inventory = plan (targets "lean");
  compiled = lib.concatMap (group: group.files) (builtins.attrValues inventory.groups);
  residual = builtins.filter (
    file: lib.any (library: owns library file) libraries && !(builtins.elem file compiled)
  ) (builtins.attrNames graph);
  interpreter = pkgs.stdenv.mkDerivation {
    pname = "hydra-lean-interpreter";
    version = leanToolchain.version;
    meta.mainProgram = "hydra-lean";
    src = lib.fileset.toSource {
      root = ../.;
      fileset = lib.fileset.unions (map (file: ../. + "/${file}") residual);
    };
    nativeBuildInputs = [
      leanToolchain
      pkgs.pkg-config
      pkgs.makeWrapper
    ];
    buildInputs = [
      leanToolchain
      pkgs.openssl
    ];
    env.LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
    strictDeps = true;
    dontConfigure = true;
    buildPhase = ''
      runHook preBuild
      ${stage (builtins.attrValues (compile inventory).groups)}
      ${setupLake.prepare {
        modules = external (builtins.attrNames graph);
        config = config // {
          lean_lib = libraries;
          lean_exe = [ ];
        };
      }}
      lake build ${lib.escapeShellArgs (map (library: library.name) libraries)}
      runHook postBuild
    '';
    installPhase = ''
      runHook preInstall
      mkdir -p "$out/bin" "$out/lib/lean"
      for modules in .lake/build/lib/lean .lake/packages/*/.lake/build/lib/lean; do
        if [ -d "$modules" ]; then
          (
            cd "$modules"
            find -L . -type f \( -name '*.olean*' -o -name '*.ilean' -o -name '*.ir*' \) \
              ! -name '*.hash' -exec cp -L --no-preserve=mode --parents -t "$out/lib/lean" -- {} +
          )
        fi
      done
      makeWrapper ${leanToolchain}/bin/lean "$out/bin/hydra-lean" --set LEAN_PATH "$out/lib/lean"
      runHook postInstall
    '';
  };
  library =
    name: executables: programs:
    pkgs.runCommand name { nativeBuildInputs = [ pkgs.makeWrapper ]; } ''
      mkdir -p "$out/bin" "$out/lib/lean"
      ln -s ${executables}/bin/* "$out/bin/"
      for package in ${interpreter} ${
        lib.escapeShellArgs (map (drv: drv.modules) (builtins.attrValues programs))
      }; do
        cp -Rs --no-preserve=mode "$package/lib/lean/." "$out/lib/lean/"
      done
      makeWrapper ${leanToolchain}/bin/lean "$out/bin/hydra-lean" --set LEAN_PATH "$out/lib/lean"
    '';
  # GrpcRegistrations imports each production executable root dynamically.
  productionLibrary = library "hydra-lean-production-library" binaries apps;
  lean = library "hydra-lean-library" fixtures (apps // verifiers);
in
binaries
// {
  inherit components;
  programs = apps;
  production = binaries;
}
// lib.optionalAttrs withFixtures {
  inherit
    fixtures
    verifiers
    lean
    interpreter
    productionLibrary
    ;
}
