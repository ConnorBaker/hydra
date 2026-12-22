{
  pkgs,
  leanToolchain,
  scope,
}:

let
  inherit (pkgs) lib;
  inherit (pkgs.stdenv.hostPlatform) isLinux;
  nativeLibraries = map (pkg: pkg.library) (
    lib.filter (pkg: pkg.hasNative or false) (builtins.attrValues scope.libraries)
  );
  needsOpenSsl = lib.any (pkg: pkg.openssl or false) (builtins.attrValues scope.libraries);
  ssl = lib.getLib pkgs.openssl;
  loadFlags = lib.concatMapStringsSep " " (
    libPath: "--add-flags ${lib.escapeShellArg "--load-dynlib=${libPath}"}"
  ) nativeLibraries;
  wrapWith = binary: ''
    makeWrapper ${binary} "$out/bin/hydra-lean" --set LEAN_PATH "$out/lib/lean" ${loadFlags}
  '';
  # Copy only the artifacts Lean reads. Pointing LEAN_PATH at the developer
  # packages would retain their source, Lake traces and native build products.
  interpreter =
    pkgs.runCommand "hydra-lean-interpreter-${leanToolchain.version}"
      {
        nativeBuildInputs = [ pkgs.makeWrapper ] ++ lib.optional (isLinux && needsOpenSsl) pkgs.patchelf;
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
        ${lib.optionalString (isLinux && needsOpenSsl) ''
          mkdir -p "$out/libexec/bin"
          cp ${leanToolchain}/bin/lean "$out/libexec/bin/lean"
          chmod 0755 "$out/libexec/bin/lean"
          # Keep Lean's relative sysroot lookup (dirname(exe)/../lib) pointing at the toolchain.
          ln -s ${leanToolchain}/lib "$out/libexec/lib"
          # Ensure system OpenSSL 3 loads before libleanshared.so (which statically
          # exports OpenSSL 4 symbols) without setting LD_PRELOAD or LD_LIBRARY_PATH.
          existing_rpath="$(patchelf --print-rpath "$out/libexec/bin/lean" || true)"
          patchelf \
            --set-rpath "${ssl}/lib:${leanToolchain}/lib:${leanToolchain}/lib/lean''${existing_rpath:+:$existing_rpath}" \
            --add-needed libcrypto.so.3 \
            --add-needed libssl.so.3 \
            "$out/libexec/bin/lean"
        ''}
        ${wrapWith (if isLinux && needsOpenSsl then ''"$out/libexec/bin/lean"'' else "${leanToolchain}/bin/lean")}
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
      ${wrapWith (if isLinux && needsOpenSsl then "${interpreter}/libexec/bin/lean" else "${leanToolchain}/bin/lean")}
    '';
}
