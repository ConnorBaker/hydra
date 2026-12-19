{
  lib,
  stdenv,
  fetchgit,
  zlib,
  leanGrpcSrc ? null,
}:

let
  manifest = builtins.fromJSON (builtins.readFile ../../lake-manifest.json);
  grpcMatches = builtins.filter (
    dep: dep.type == "git" && dep.name == "«lean-grpc»"
  ) manifest.packages;
  grpc =
    assert lib.assertMsg (
      builtins.length grpcMatches == 1
    ) "Expected exactly one pinned lean-grpc entry in lake-manifest.json";
    builtins.head grpcMatches;
  src =
    if leanGrpcSrc != null then
      leanGrpcSrc
    else
      fetchgit {
        inherit (grpc) url rev;
        hash = "sha256-mi9AUKYZgUJL3L0fVZ9fRSVUkxrEB+RnINaDg1i3g1c=";
        fetchSubmodules = false;
      };
in
stdenv.mkDerivation {
  pname = "lean-grpc-zlib-helper";
  version = builtins.substring 0 7 grpc.rev;

  inherit src;

  strictDeps = true;
  dontConfigure = true;

  buildInputs = [ zlib ];

  buildPhase = ''
    runHook preBuild
    "$CC" -fPIC -O2 -c native/zlib_bridge.c -o zlib_bridge.o
    "$CC" -O2 -o lean-grpc-zlib-helper native/zlib_helper.c zlib_bridge.o -lz
    runHook postBuild
  '';

  installPhase = ''
    runHook preInstall
    install -Dm755 lean-grpc-zlib-helper "$out/bin/lean-grpc-zlib-helper"
    runHook postInstall
  '';

  meta = {
    description = "Pinned zlib gzip helper for lean-grpc";
    mainProgram = "lean-grpc-zlib-helper";
    platforms = lib.platforms.unix;
  };
}
