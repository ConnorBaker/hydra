{ pkgs }:

let
  inherit (pkgs) lib stdenv;
  version = lib.removePrefix "leanprover/lean4:v" (lib.trim (builtins.readFile ../../lean-toolchain));
  archives = {
    x86_64-linux = {
      platform = "linux";
      hash = "sha256:dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1";
    };
    aarch64-linux = {
      platform = "linux_aarch64";
      hash = "sha256:58a922df91f3ffb084639f0cacc2cf370716c520a41d26c2a4da7e22fc31078f";
    };
    aarch64-darwin = {
      platform = "darwin_aarch64";
      hash = "sha256:0df6123af7fc756bd9f5688afebf700f1bf6412d997e581b27e341afb45c8a75";
    };
  };
  inherit (archives.${stdenv.hostPlatform.system}) platform hash;
  leanToolchain = stdenv.mkDerivation {
    pname = "hydra-lean-toolchain";
    inherit version;

    # The upstream release includes Lean, Lake, leantar, and both Beam entry points.
    src = pkgs.fetchurl {
      url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-${platform}.tar.zst";
      inherit hash;
    };

    nativeBuildInputs = [
      pkgs.zstd
    ]
    ++ lib.optionals stdenv.hostPlatform.isLinux [ pkgs.patchelf ];
    dontConfigure = true;
    dontBuild = true;
    dontPatchELF = true;
    dontStrip = true;

    installPhase = ''
      runHook preInstall
      mkdir -p "$out"
      cp -a . "$out"
      ${lib.optionalString stdenv.hostPlatform.isLinux ''
        # Preserve the bundled LLVM and Lean libraries' relative search paths.
        for program in "$out"/bin/*; do
          if patchelf --print-interpreter "$program" >/dev/null 2>&1; then
            patchelf --set-interpreter ${stdenv.cc.bintools.dynamicLinker} "$program"
          fi
        done
      ''}
      runHook postInstall
    '';
  };

  # Keep Lake and its additional SONAME dependencies separate for programs
  # that import only the Lean runtime.
  leanShared = stdenv.mkDerivation {
    pname = "hydra-lean-shared";
    version = leanToolchain.version;
    outputs = [
      "out"
      "lake"
    ];
    __structuredAttrs = true;
    outputChecks.out.disallowedRequisites = [ leanToolchain ];
    outputChecks.lake.disallowedRequisites = [ leanToolchain ];
    nativeBuildInputs = [ pkgs.patchelf ];
    stripDebugFlags = [
      "--strip-unneeded"
      "-p"
    ];
    dontUnpack = true;
    dontConfigure = true;
    dontBuild = true;
    installPhase = ''
      runHook preInstall
      libdir=${leanToolchain}/lib/lean
      install -Dm755 "$libdir/libleanshared.so" "$out/lib/libleanshared.so"
      install -Dm755 -t "$lake/lib" "$libdir"/{libLake_shared,libInit_shared,libleanshared_*}.so
      patchelf --set-rpath '$ORIGIN':"$out/lib" "$lake/lib/libLake_shared.so"
      runHook postInstall
    '';
  };
in
{
  inherit leanToolchain leanShared;
}
