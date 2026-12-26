{
  pkgs,
  packages ? null,
  directPackages ? null,
  config,
  prebuilt ? [ ],
  extend ? false,
  # The manual renderer already has a writable copy of its pinned tools.
  metadataOnly ? false,
}:

let
  inherit (pkgs) lib;
  manifest = builtins.fromJSON (builtins.readFile ../../lake-manifest.json);
  selected =
    dependency:
    let
      name = directory dependency.name;
    in
    (packages == null || builtins.elem name packages)
    && (directPackages == null || dependency.inherited or false || builtins.elem name directPackages);
  # Preserve local Lake package boundaries and use the root manifest's
  # original path entries. Only Git pins move beneath .lake/packages.
  local = builtins.filter (req: req ? path) config.require;
  paths = builtins.filter (
    dep:
    dep.type == "path"
    && builtins.elem {
      name = directory dep.name;
      path = dep.dir;
    } local
  ) manifest.packages;
  external = builtins.filter (dep: dep.type == "git") manifest.packages;
  dependencies = builtins.filter selected external;
  # The Lake manifest selects the Git revisions. Nix verifies the fetched trees.
  hashes = {
    Cli = "sha256-NnTgSgU7C+gkxDGiA6i02Qr3KIZEznrGpmdBaw781Gk=";
    LeanSearchClient = "sha256-vh/AnWZ/oSwj7BMdLFaRH02NtaLLwSu7Zmg91uST8aM=";
    MD4Lean = "sha256-YmuN60p6LbxyAQKNFxhNZ8GyedagmBy9Gw9Dkq/sByA=";
    Qq = "sha256-IphClrQZNOjCAUijNerLwEh+Rlvu7c0rR9dx5sNi8o4=";
    VersoBlueprint = "sha256-z/A/zGdErrzJTb5y233faBMrYwcr09RkSKXKdG2Isps=";
    aesop = "sha256-YqqSmoLdkw6KVgauWirXLRJCtMhkrxKs0pWUeWHVaC8=";
    batteries = "sha256-RcvfaoaxNUn7035cHFZoydut+fl83Lu8GOi8XIpcieY=";
    cslib = "sha256-F5uUV0hT//G84r7Ou5ObGtKFiNSqbA6Qv4FlNJYWJvQ=";
    illuminate = "sha256-tGdtlgUedj/wL4RqxCzEpoLBfw4UoZINDoG7jS5IUck=";
    importGraph = "sha256-5meSf2/s6uxGR4ASeKugiqrELxJg3JWZiOpqpmiL4QU=";
    "lean-grpc" = "sha256-mi9AUKYZgUJL3L0fVZ9fRSVUkxrEB+RnINaDg1i3g1c=";
    lean_vir = "sha256-7P5j1Tww1GIyXr37uoMZ50mz+LRq886G5g3vWChRZkU=";
    loogle = "sha256-GuTo/ScaeEAUJo/iD1Trd97IPEXojrkOlbzFMRSZoh0=";
    mathlib = "sha256-6bvPrW7/U0eQlldkKh0hPyxIvKmQIEAE2VuZfFfifS0=";
    plausible = "sha256-DHorlYSWyizvqKbUWr3PNp71u/TvGlAVQd9cCv6OdjU=";
    proofwidgets = "sha256-HMx4RWZ6Vr9Y6/MEdY9H3Ze5s3dNsnjTRXegvKssSRw=";
    repl = "sha256-S6JVw30GSPMM4wXyFmMQMjh+lRLhMWuzI+XjB1MqmZI=";
    subverso = "sha256-3P5MtNP5ULEtf9xXnL8O0B3J0X6LphF5IHOsX5LVfPQ=";
    verso = "sha256-7lA4qoWy5+rY+/BNERBpPa5fQQjBx+/MOIna9euZqEU=";
    "verso-slides" = "sha256-G0zVrN1wF+e+9V+HU6p59vpoLd4jMLHvHnboIIK7ByE=";
  };
  directory = name: lib.removePrefix "«" (lib.removeSuffix "»" name);
  grpc = builtins.filter (dep: directory dep.name == "lean-grpc") external;
  required = (builtins.fromTOML (builtins.readFile ../../lakefile.toml)).require;
  locked = map (
    dep:
    {
      name = directory dep.name;
    }
    // (
      if dep.type == "git" then
        {
          git = dep.url;
          rev = dep.inputRev;
        }
      else
        {
          path = dep.dir;
        }
    )
  ) (builtins.filter (dep: !dep.inherited) manifest.packages);
  byName = lib.sort (a: b: a.name < b.name);
  localPath = name: ".lake/packages/${directory name}";
  localManifest = pkgs.writeText "hydra-local-lake-manifest.json" (
    builtins.toJSON (
      manifest
      // {
        packages =
          paths
          ++ map (dependency: {
            inherit (dependency)
              name
              scope
              inherited
              manifestFile
              configFile
              ;
            type = "path";
            dir = localPath dependency.name;
          }) dependencies;
      }
    )
  );
  localConfig = (pkgs.formats.toml { }).generate "hydra-local-lakefile.toml" (
    config
    // {
      require =
        local
        ++ map (dependency: {
          inherit (dependency) name;
          path = localPath dependency.name;
        }) (builtins.filter (dep: !(dep ? path) && selected dep) config.require);
    }
  );
  fetch =
    dependency:
    pkgs.fetchgit {
      inherit (dependency) url rev;
      hash = hashes.${directory dependency.name};
      fetchSubmodules = false;
    };
  install =
    lib.concatMapStringsSep "\n" (dependency: ''
      cp -R ${fetch dependency} ${localPath dependency.name}
      chmod -R u+w ${localPath dependency.name}
    '') dependencies
    + lib.optionalString (selected { name = "lean-grpc"; }) ''
      ${pkgs.patch}/bin/patch --batch --forward --fuzz=0 -d ${localPath "lean-grpc"} -p1 \
        < ${../patches/lean-grpc-compression-pipes.patch}
      ${pkgs.patch}/bin/patch --batch --forward --fuzz=0 -d ${localPath "lean-grpc"} -p1 \
        < ${../patches/lean-grpc-finished-body.patch}
      ${pkgs.patch}/bin/patch --batch --forward --fuzz=0 -d ${localPath "lean-grpc"} -p1 \
        < ${../patches/lean-grpc-unary-encodings.patch}
      ${pkgs.patch}/bin/patch --batch --forward --fuzz=0 -d ${localPath "lean-grpc"} -p1 \
        < ${../patches/lean-grpc-module-system.patch}
      ${pkgs.patch}/bin/patch --batch --forward --fuzz=0 -d ${localPath "lean-grpc"} -p1 \
        < ${../patches/lean-grpc-total-decode.patch}
    ''
    # Only the native runtime imports Vir.Hash directly. Building its owner's
    # shared library would put the builder's link order in downstream module
    # traces and cause Lake to rewrite an immutable predecessor.
    + lib.optionalString (packages != null && selected { name = "lean_vir"; }) ''
      substituteInPlace .lake/packages/lean_vir/lakefile.lean \
        --replace-fail 'precompileModules := true' 'precompileModules := false'
    '';
  # Fixture builds can add modules beside the production artifacts.
  reuse = lib.concatMapStringsSep "\n" (
    dep:
    if extend then
      ''
        cp -Rs --no-preserve=mode ${dep}/. .lake/packages/
      ''
    else
      ''
        ln -s ${dep}/* .lake/packages/
      ''
  ) prebuilt;
in
assert lib.assertMsg (
  builtins.length grpc == 1
  && (builtins.head grpc).name == "«lean-grpc»"
  && (builtins.head grpc).inputRev == (builtins.head grpc).rev
) "Expected the pinned lean-grpc revision and Lake identifier";
assert lib.assertMsg (
  byName required == byName locked
  && builtins.all (
    dep: dep.type == "git" || (dep.type == "path" && !dep.inherited && !dep.copy)
  ) manifest.packages
) "Lake manifest disagrees with root requirements";
assert lib.assertMsg (
  lib.sort builtins.lessThan (map (dep: directory dep.name) external) == builtins.attrNames hashes
) "Lake Git dependencies disagree with pinned Nix hashes";
assert lib.assertMsg (
  builtins.length paths == builtins.length local
) "Unpinned local Lake requirement";
''
  # Lake and the Blueprint generator use Lean’s task pool. stdenv normalizes the core count.
  export LEAN_NUM_THREADS="$NIX_BUILD_CORES"
  mkdir -p .lake/packages
  ${
    if metadataOnly then
      ""
    else if prebuilt == [ ] then
      install
    else
      reuse
  }
  cp --remove-destination ${localConfig} lakefile.toml
  cp --remove-destination ${localManifest} lake-manifest.json
''
