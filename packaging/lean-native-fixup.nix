{ pkgs, leanToolchain }: {
  __structuredAttrs = true;
  outputChecks.out.disallowedRequisites = [ leanToolchain ];
  postFixup = ''
    # Lake's search path selects its bundled libgcc for native binaries.
    # Keep the other entries and resolve libgcc through stdenv's library output.
    for program in "$out/bin/"*; do
      oldRunpath=$(patchelf --print-rpath "$program")
      IFS=: read -r -a searchPaths <<< "$oldRunpath"
      for index in "''${!searchPaths[@]}"; do
        if [[ "''${searchPaths[$index]}" == "${leanToolchain}/lib" ]]; then
          searchPaths[$index]="${pkgs.stdenv.cc.cc.libgcc}/lib"
        fi
      done
      newRunpath=$(IFS=:; printf '%s' "''${searchPaths[*]}")
      if [[ "$newRunpath" != "$oldRunpath" ]]; then
        patchelf --set-rpath "$newRunpath" "$program"
      fi
      interpreter="${pkgs.stdenv.cc.bintools.dynamicLinker}"
      if [[ "$(patchelf --print-interpreter "$program")" != "$interpreter" ]]; then
        patchelf --set-interpreter "$interpreter" "$program"
      fi
      env -u LD_LIBRARY_PATH -u LD_PRELOAD "$interpreter" --inhibit-cache --list "$program" >/dev/null
    done
  '';
}
