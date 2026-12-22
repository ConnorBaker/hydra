# The `nixDependencies`, `nixComponents` and `hydraComponents` scopes for a
# given `pkgs`, spliced for cross compilation. The first two come from Nix's
# own `packaging/scopes.nix`; this adds `hydraComponents` on top.
{
  lib,
  version,
  releaseVersion,
  crane,
  # Source of the `nix` flake input.
  nix-src,
  # Source of the `nix-eval-jobs` flake input.
  nix-eval-jobs-src,
}:

let
  nixScopes = import (nix-src + "/packaging/scopes.nix") {
    inherit lib;
    officialRelease = true;
    src = nix-src;
  };
in

rec {
  packageSetsFor =
    args@{
      pkgs,
      getStdenv ? pkgs: pkgs.stdenv,
    }:
    let
      inherit (nixScopes.packageSetsFor args) nixDependencies nixComponents;

      hydraComponentsSplices = lib.mapCrossIndex (
        pkgs': (packageSetsFor (args // { pkgs = pkgs'; })).hydraComponents
      ) (lib.renameCrossIndexFrom "pkgs" pkgs);

      # Also on Nix's dependencies, so things that link Nix agree on
      # libraries.
      hydraComponents =
        lib.makeScopeWithSplicing'
          {
            inherit (pkgs) splicePackages;
            inherit (nixDependencies) newScope;
          }
          {
            otherSplices = lib.renameCrossIndexTo "self" hydraComponentsSplices;
            f = scope: {
              inherit version releaseVersion;
              rustWorkspace = scope.callPackage ../subprojects/rust-workspace.nix {
                craneLib = crane.mkLib pkgs;
              };
              hydra-cargo-deps = scope.rustWorkspace.cargoArtifacts;
              hydra-clippy = scope.rustWorkspace.clippy;
              hydra-clippy-all = scope.rustWorkspace.clippyAll;
              hydra-rust-tests = scope.rustWorkspace.tests;
              nix-eval-jobs = scope.callPackage nix-eval-jobs-src {
                inherit nixComponents;
              };
              nix-perl = scope.callPackage ../subprojects/nix-perl/package.nix {
                inherit (nixComponents) nix-store;
              };
              hydra-perl = scope.callPackage ../subprojects/hydra/package.nix {
                inherit nixComponents;
              };
              hydra-static = scope.callPackage ../subprojects/hydra-static/package.nix { };
              inherit
                (scope.callPackage ../subprojects/hydra/wrappers.nix {
                  inherit nixComponents;
                })
                hydra
                hydra-server
                hydra-gateway-server
                hydra-notify
                hydra-evaluator-helpers
                ;
              # Which programs each of Hydra's programs runs; not a package.
              hydraPrograms = scope.callPackage ./programs.nix {
                nix = nixComponents.nix-cli;
              };
              hydra-tests = scope.callPackage ../subprojects/hydra-tests/package.nix {
                inherit nixComponents;
              };
              hydra-manual = scope.callPackage ../subprojects/hydra-manual/package.nix { };
              hydra-perl-linters = scope.callPackage ../subprojects/hydra-perl-linters/package.nix { };
              inherit (scope.rustWorkspace)
                hydra-queue-runner
                hydra-builder
                hydra-evaluator
                hydra-ws
                hydra-ad-hoc
                ;
            };
          };

      # Some splices, like `pkgsTargetTarget`, are largely empty package sets
      # without `newScope` (or even `lib`, hence the `lib` argument above);
      # give empty scopes for those, as Nix does.
      fixup = lib.mapAttrs (k: v: if !(pkgs ? newScope) then { } else v);
    in
    fixup {
      inherit nixDependencies;
      inherit nixComponents;
      inherit hydraComponents;
    };
}
