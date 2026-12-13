# Reuse one native build of each external package family throughout a program.
# Mathlib imports can extend a common set without relinking its objects.
{
  pkgs,
  leanToolchain,
  leanShared,
  prebuilt,
}:
modules:
let
  inherit (pkgs) lib;
  inherit (pkgs.stdenv.hostPlatform) isLinux isDarwin;
  link =
    {
      name,
      root,
      previous ? null,
      parents ? [ ],
      ...
    }:
    let
      soname = "libhydra-lean-${name}${pkgs.stdenv.hostPlatform.extensions.sharedLibrary}";
      ssl = lib.getLib pkgs.openssl;
      # On Darwin use the pinned toolchain dylibs directly. The split
      # runtime and its patchelf fixups apply only to ELF targets.
      flags =
        if isDarwin then
          ''-dynamiclib -Wl,-install_name,"$out/lib/${soname}" -Wl,-dead_strip_dylibs''
        else
          "-shared -Wl,-soname,${soname} -Wl,-z,defs -Wl,--as-needed";
      runtime = if isDarwin then "${leanToolchain}/lib/lean" else "${leanShared}/lib";
      lake = if isDarwin then runtime else "${leanShared.lake}/lib";
      objects =
        if previous == null then
          ''
            find -L ${root}/*/.lake/build/ir -type f -name '*.c.o.export' | LC_ALL=C sort > objects
            test -s objects
          ''
        else
          ''
            collectNativeObjects() (
              cd "$1"
              find -L ./*/.lake/build/ir -type f -name '*.c.o.export' | LC_ALL=C sort
            )
            collectNativeObjects ${previous} > inherited
            collectNativeObjects ${root} > complete
            while IFS= read -r object; do
              if [[ ! ${previous}/"$object" -ef ${root}/"$object" ]] &&
                ! cmp -s ${previous}/"$object" ${root}/"$object"; then
                echo "Mathlib extension changed inherited object $object" >&2
                exit 1
              fi
            done < inherited
            LC_ALL=C comm -23 complete inherited | sed 's|^|${root}/|' > objects
          '';
      drv =
        pkgs.runCommandCC "hydra-lean-${name}-shared"
          {
            strictDeps = true;
            nativeBuildInputs = lib.optional isLinux pkgs.patchelf;
            __structuredAttrs = true;
            outputChecks.out.disallowedRequisites = [
              root
            ]
            ++ lib.optional (previous != null) previous
            ++ lib.optional isLinux leanToolchain;
          }
          ''
            mkdir -p "$out/lib"
            # Extensions symlink earlier packages and objects. Include each
            # installed package's IR once, without walking its source tree.
            ${objects}libs=()
            ${
              lib.optionalString (name == "grpc") ''
                # Follow the pinned Grpc library's native target. Keep OpenSSL
                # before Lean, which exports some of the same crypto symbols.
                grpc=${root}/lean-grpc/.lake/build
                if test -e "$grpc/ir/Grpc/Native/Tls.c.o.export"; then
                  libs+=("$grpc/native/tls_ffi.o" -L${ssl}/lib -Wl,-rpath,${ssl}/lib -lssl -lcrypto)
                fi
              ''
            }${
              lib.optionalString (parents != [ ]) ''
                libs+=(${
                  lib.escapeShellArgs (
                    lib.concatMap (parent: [
                      "-Wl,-rpath,${builtins.dirOf parent}"
                      parent
                    ]) parents
                  )
                })
              ''
            }
            cc ${flags} \
              @objects "''${libs[@]}" \
              -L${runtime} -Wl,-rpath,${runtime} -lleanshared \
              ${lib.optionalString isLinux "-L${lake} -Wl,-rpath,${lake}"} -lLake_shared \
              -lm -o "$out/lib/${soname}"
            ${lib.optionalString isLinux ''patchelf --shrink-rpath "$out/lib/${soname}"''}
          '';
    in
    "${drv}/lib/${soname}";
  nativeLibraries =
    group:
    if group.name != "mathlib" then
      [ (link group) ]
    else
      (lib.foldl'
        (
          { previous, libraries }:
          root: {
            previous = root;
            libraries = libraries ++ [
              (link {
                inherit root previous;
                name =
                  if previous == null then
                    group.name
                  else
                    "${group.name}-layer-${toString (builtins.length libraries)}";
                parents = libraries;
              })
            ];
          }
        )
        {
          previous = null;
          libraries = [ ];
        }
        group.layers
      ).libraries;
  providers = map (group: group // { libraries = nativeLibraries group; }) (
    prebuilt.providers modules
  );
  roots = names: map (name: builtins.head (lib.splitString "." name)) names;
  forModules =
    names:
    assert check names;
    builtins.filter (p: lib.intersectLists (roots names) p.roots != [ ]) providers;
  supported = [
    "Init"
    "Std"
    "Lean"
    "Lake"
  ]
  ++ lib.concatMap (p: p.roots) providers;
  check =
    names:
    let
      unknown = lib.subtractLists supported (lib.unique (roots names));
    in
    lib.assertMsg (
      unknown == [ ]
    ) "Missing native Lean providers for ${lib.concatStringsSep ", " unknown}";
in
assert isLinux || isDarwin;
assert check modules;
{
  inherit providers forModules;
  packages = builtins.listToAttrs (
    lib.concatMap (p: map (name: lib.nameValuePair name "${p.root}/${name}") p.packages) providers
  );
  libraries = lib.concatMap (p: p.libraries) providers;
}
