{
  lib,
  stdenv,
  managedBuild,
  mkLeanLibrary,
}:

let
  boundary = "HydraNixExecution/NixExecutionBoundary/Core.lean";
in
mkLeanLibrary {
  src = ./.;
  meta.description = "Worker execution of Nix builds, output roots and telemetry";
  postPatch =
    files:
    lib.optionalString (stdenv.hostPlatform.isLinux && builtins.elem boundary files) ''
      substituteInPlace ${boundary} \
        --replace-fail 'private def packagedBuildHelper : Option System.FilePath := none' \
          "private def packagedBuildHelper : Option System.FilePath := some \"${lib.getExe managedBuild}\""
    '';
}
