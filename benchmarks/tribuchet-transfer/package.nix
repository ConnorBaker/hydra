{
  stdenv,
  writeShellApplication,
  coreutils,
  git,
  python3,
  nix,
  lib,
  probe,
}:
assert stdenv.hostPlatform.isLinux;
writeShellApplication {
  name = "tribuchet-transfer-benchmark";
  inheritPath = false;
  runtimeInputs = [
    coreutils
    git
    python3
  ];
  text = ''
    mkdir -p .lake/tmp
    export TMPDIR="$PWD/.lake/tmp"
    exec python3 ${./run.py} \
      ${lib.getExe probe} ${nix}/bin/nix-store "$@"
  '';
}
