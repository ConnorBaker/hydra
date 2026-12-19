{
  lib,
  stdenv,
  python3,
}:

stdenv.mkDerivation {
  name = "hydra-local-build-manager";
  dontUnpack = true;
  buildPhase = ''
    $CC -std=c11 -Wall -Wextra -Werror -O2 ${./manager.c} -o hydra-local-build-manager
  '';
  doCheck = stdenv.buildPlatform.canExecute stdenv.hostPlatform;
  checkPhase = ''
    ${python3}/bin/python3 ${./check.py} "$PWD/hydra-local-build-manager"
  '';
  installPhase = ''
    install -Dm755 hydra-local-build-manager "$out/bin/hydra-local-build-manager"
  '';
  meta = {
    description = "Join local Linux build descendants for a scoped managed worker";
    mainProgram = "hydra-local-build-manager";
    platforms = lib.platforms.linux;
  };
}
