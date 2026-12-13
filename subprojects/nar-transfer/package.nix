{
  lib,
  craneLib,
  nix,
}:

let
  rust = lib.fileset.fileFilter (file: file.hasExt "rs");
  manifest = (lib.importTOML ./Cargo.toml).package;
  source =
    extra:
    lib.fileset.toSource {
      root = ./.;
      fileset = lib.fileset.unions (
        [
          ./Cargo.toml
          ./Cargo.lock
          (rust ./src)
        ]
        ++ extra
      );
    };
  common = {
    pname = manifest.name;
    inherit (manifest) version;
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
          src = source [ (rust ./tests) ];
          doInstallCargoArtifacts = false;
          env.HYDRA_NAR_TRANSFER_EXE = lib.getExe transfer;
          env.NIX_STORE_EXE = "${nix}/bin/nix-store";
        }
      );
      meta = {
        description = "Content-defined transfer and verification of exact NAR bytes";
        license = lib.licenses.mit;
        mainProgram = common.pname;
        platforms = lib.platforms.unix;
      };
    }
  );
in
transfer
