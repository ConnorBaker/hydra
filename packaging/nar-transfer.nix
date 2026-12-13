{ pkgs, craneLib }:

let
  inherit (pkgs) lib;
  root = ../subprojects/nar-transfer;
  source =
    extra:
    lib.fileset.toSource {
      inherit root;
      fileset = lib.fileset.unions (
        [
          (root + "/Cargo.toml")
          (root + "/Cargo.lock")
          (root + "/src")
        ]
        ++ extra
      );
    };
  common = {
    pname = "hydra-nar-transfer";
    version = "0.1.0";
    src = source [ ];
    strictDeps = true;
  };
  cargoArtifacts = craneLib.buildDepsOnly common;
  transfer = craneLib.buildPackage (
    common
    // {
      inherit cargoArtifacts;
      doCheck = false;
      passthru.tests.integration = craneLib.cargoTest (
        common
        // {
          inherit cargoArtifacts;
          src = source [ (root + "/tests") ];
          doInstallCargoArtifacts = false;
          env.HYDRA_NAR_TRANSFER_EXE = lib.getExe transfer;
          env.NIX_STORE_EXE = "${pkgs.nix}/bin/nix-store";
        }
      );
      meta = {
        description = "Content-defined transfer and verification of exact NAR bytes";
        license = lib.licenses.mit;
        mainProgram = "hydra-nar-transfer";
        platforms = lib.platforms.unix;
      };
    }
  );
in
transfer
