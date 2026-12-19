{
  pkgs,
  leanToolchain,
  scope,
}:

let
  inherit (pkgs) lib;
  nativeLibraries = map (pkg: pkg.library) (
    lib.filter (pkg: pkg.hasNative or false) (builtins.attrValues scope.libraries)
  );
  loadFlags = lib.concatMapStringsSep " " (
    libPath: "--add-flags ${lib.escapeShellArg "--load-dynlib=${libPath}"}"
  ) nativeLibraries;
  wrap = ''
    makeWrapper ${leanToolchain}/bin/lean "$out/bin/hydra-lean" --set LEAN_PATH "$out/lib/lean" ${loadFlags}
  '';
  # Copy only the artifacts Lean reads. Pointing LEAN_PATH at the developer
  # packages would retain their source, Lake traces and native build products.
  interpreter =
    pkgs.runCommand "hydra-lean-interpreter-${leanToolchain.version}"
      {
        nativeBuildInputs = [ pkgs.makeWrapper ];
        meta.mainProgram = "hydra-lean";
      }
      ''
        mkdir -p "$out/bin" "$out/lib/lean"
        copyModules() (
          cd "$1/.lake/build/lib/lean"
          find -L . -type f \( -name '*.olean*' -o -name '*.ilean' -o -name '*.ir*' \) \
            ! -name '*.hash' -exec cp -L --no-preserve=mode --parents -t "$out/lib/lean" -- {} +
        )
        for package in ${lib.escapeShellArgs (builtins.attrValues scope.libraries)}; do
          copyModules "$package"
        done
        for package in ${lib.escapeShellArgs (builtins.attrValues scope.external.packages)}; do
          if [ -d "$package/.lake/build/lib/lean" ]; then copyModules "$package"; fi
        done
        ${wrap}
      '';
in
{
  inherit interpreter;
  library =
    name: executables: programs:
    pkgs.runCommand name { nativeBuildInputs = [ pkgs.makeWrapper ]; } ''
      mkdir -p "$out/bin" "$out/lib/lean"
      ln -s ${executables}/bin/* "$out/bin/"
      for package in ${interpreter} ${
        lib.escapeShellArgs (map (drv: drv.modules) (builtins.attrValues programs))
      }; do
        cp -Rs --no-preserve=mode "$package/lib/lean/." "$out/lib/lean/"
      done
      ${wrap}
    '';
}
