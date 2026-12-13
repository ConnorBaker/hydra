{
  pkgs,
  packages ? null,
  directPackages ? null,
  config ? builtins.fromTOML (builtins.readFile ../lakefile.toml),
  prebuilt ? [ ],
  extend ? false,
}:

let
  inherit (pkgs) lib;
  manifest = builtins.fromJSON (builtins.readFile ../lake-manifest.json);
  selected =
    dependency:
    let
      name = directory dependency.name;
    in
    (packages == null || builtins.elem name packages)
    && (directPackages == null || dependency.inherited or false || builtins.elem name directPackages);
  dependencies = builtins.filter selected manifest.packages;
  # The Lake manifest selects the Git revisions. Nix verifies the fetched trees.
  hashes = {
    Cli = "sha256-j8AEbo1Hqoz3XvDyT0H4zF/TGbpe9DP2Az+d9QPixu0=";
    LeanSearchClient = "sha256-FXlZPLGB7klYt95hu9ciX5x5l7wxGlqRgUxGqDawZqo=";
    MD4Lean = "sha256-J9JZUxfiKQRg4VvLamtWztjMzudnNR+NqLIS7hLQOlY=";
    Qq = "sha256-xH/f3pUCPJf2yYZ5sflZCWw66ina4msxzPsc2btVNUw=";
    VersoBlueprint = "sha256-z/A/zGdErrzJTb5y233faBMrYwcr09RkSKXKdG2Isps=";
    aesop = "sha256-YXrdUVW1UOJS2xctYElGFwQHSyTND85GRmeR4Lrgv/E=";
    batteries = "sha256-fUwJAidSPZ/NRy15674BgT+RZAv7iBCm3yiIFRkVWZg=";
    cslib = "sha256-JPpOie8gJyfcFnAIyOWm5Dm7CS8eflzr0ymTsVSHxXw=";
    illuminate = "sha256-wJ77pLbbwxlAQaK+i7LbRsppQpL2lcjBLagGSGkihkk=";
    importGraph = "sha256-KyUka4yBhmbCAWIr01kcccZhNaF2AEKKrWg9oRDC2D0=";
    "lean-grpc" = "sha256-mi9AUKYZgUJL3L0fVZ9fRSVUkxrEB+RnINaDg1i3g1c=";
    lean_vir = "sha256-7P5j1Tww1GIyXr37uoMZ50mz+LRq886G5g3vWChRZkU=";
    loogle = "sha256-GuTo/ScaeEAUJo/iD1Trd97IPEXojrkOlbzFMRSZoh0=";
    mathlib = "sha256-l/3nPVFTC2irWLb6TpAz8j24ItJsgrj4B1b4zmAl+zw=";
    plausible = "sha256-fKeBWeJZKnICjY0r+x6GB3wan3Vc7f4HfwVUI02bpaY=";
    proofwidgets = "sha256-JEOWh7PsZfVP4aPEC2ReVYHOGR/Ov7wytSgvUQ5xPNg=";
    repl = "sha256-csdt2TXVITHBIvfzwxkZ+4vJOYuLgl0axZgFHI6zLco=";
    subverso = "sha256-Gpr02vyVY5qVnwyAKn0BLL0BWxP9cNAknzyp8TJG0Lk=";
    verso = "sha256-c1FTaeTpli1trFlp8QOC05rYCdS8ovi3jAU1mJS+D6Q=";
    "verso-slides" = "sha256-G0zVrN1wF+e+9V+HU6p59vpoLd4jMLHvHnboIIK7ByE=";
  };
  directory = name: lib.removePrefix "«" (lib.removeSuffix "»" name);
  localPath = name: ".lake/packages/${directory name}";
  localManifest = pkgs.writeText "hydra-local-lake-manifest.json" (
    builtins.toJSON (
      manifest
      // {
        packages = map (dependency: {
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
      require = map (dependency: {
        inherit (dependency) name;
        path = localPath dependency.name;
      }) (builtins.filter selected config.require);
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
        < ${./patches/lean-grpc-compression-pipes.patch}
      ${pkgs.patch}/bin/patch --batch --forward --fuzz=0 -d ${localPath "lean-grpc"} -p1 \
        < ${./patches/lean-grpc-finished-body.patch}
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
''
  # Lake and the Blueprint generator use Lean’s task pool. stdenv normalizes the core count.
  export LEAN_NUM_THREADS="$NIX_BUILD_CORES"
  mkdir -p .lake/packages
  ${if prebuilt == [ ] then install else reuse}
  cp --remove-destination ${localConfig} lakefile.toml
  cp --remove-destination ${localManifest} lake-manifest.json
''
