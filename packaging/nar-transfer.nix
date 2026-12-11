{ pkgs, craneLib }:

craneLib.buildPackage {
  pname = "hydra-nar-transfer";
  version = "0.1.0";
  src = ../subprojects/nar-transfer;
  cargoArtifacts = null;
  strictDeps = true;
  doCheck = true;
  env.NIX_STORE_EXE = "${pkgs.nix}/bin/nix-store";
  meta = {
    description = "Content-defined transfer and verification of exact NAR bytes";
    license = pkgs.lib.licenses.mit;
    mainProgram = "hydra-nar-transfer";
    platforms = pkgs.lib.platforms.unix;
  };
}
