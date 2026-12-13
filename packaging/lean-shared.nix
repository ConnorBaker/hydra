{ pkgs, leanToolchain }:

# Keep Lake and its additional SONAME dependencies separate for programs
# that import only the Lean runtime.
pkgs.stdenv.mkDerivation {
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
}
