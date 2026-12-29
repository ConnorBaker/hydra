{
  pkgs,
  leanToolchain,
  leanShared,
  graph,
}:
let
  leanPackages = pkgs.leanPackages.overrideScope (_: _: { lean4 = leanToolchain; });
in
{
  pkg,
  isLibrary,
  files,
  deps,
  families,
}:
{
  src,
  postPatch ? "",
  cFiles ? [ ],
  cFlags ? [ ],
  extraLinkFlags ? [ ],
  usesOpenSsl ? false,
  meta ? { },
  ...
}@args:

let
  inherit (pkgs) lib;
  inherit (pkgs.stdenv.hostPlatform) isLinux extensions;
  name = pkg.name;
  lakeName = value: if lib.hasInfix "-" value then "«${value}»" else value;
  paths = map (lib.removePrefix "${pkg.path}/") files;
  sharedName = "lib${name}${extensions.sharedLibrary}";
  # Imported families are fixed by the application. The same Lake package
  # must never resolve to different variants along two arms of a diamond.
  foreign = lib.concatMap (
    family:
    map (dir: {
      outPath = "${family.root}/${dir}";
      passthru.lakePackageName = lakeName dir;
    }) family.packages
  ) families;
  available = lib.concatMap (provider: provider.packages) families;
  required =
    if pkg.config ? require then
      lib.intersectLists available (map (req: req.name) pkg.config.require)
    else
      available;
  config = (pkgs.formats.toml { }).generate "${name}-lakefile.toml" (
    pkg.config
    // {
      require = map (dep: { name = dep.pname; }) deps ++ map (dir: { name = dir; }) required;
    }
  );
  linked = lib.unique (
    lib.concatMap (dep: [ dep.library ] ++ dep.linked) deps
    ++ lib.concatMap (family: family.libraries) families
  );
  leanPaths =
    if isLinux then
      [
        "${leanShared}/lib"
        "${leanShared.lake}/lib"
      ]
    else
      [ "${leanToolchain}/lib/lean" ];
  ssl = lib.getLib pkgs.openssl;
  grpc = lib.any (family: family.name == "grpc") families || lib.any (dep: dep.grpc) deps;
  openssl = usesOpenSsl || grpc || lib.any (dep: dep.openssl or false) deps;
  linkFlags =
    lib.optionals (!isLibrary && openssl) (
      lib.optional isLinux "-Wl,--push-state,--no-as-needed"
      ++ [
        "-L${ssl}/lib"
        "-Wl,-rpath,${ssl}/lib"
      ]
      ++ (
        if isLinux then
          [
            "-lssl"
            "-lcrypto"
          ]
        else
          [
            "-Wl,-needed-lssl"
            "-Wl,-needed-lcrypto"
          ]
      )
      ++ lib.optional isLinux "-Wl,--pop-state"
    )
    ++ lib.concatMap (dir: [
      "-Wl,-rpath,${dir}"
      "-L${dir}"
    ]) (lib.unique (map builtins.dirOf linked) ++ leanPaths)
    ++ linked
    ++ extraLinkFlags
    ++ [
      "-lleanshared"
      "-lLake_shared"
      "-lm"
    ];
  runtimeOutput = if isLibrary then "runtime" else "out";

  drv =
    (leanPackages.buildLakePackage (
      (removeAttrs args [
        "src"
        "postPatch"
        "cFiles"
        "cFlags"
        "extraLinkFlags"
        "usesOpenSsl"
        "meta"
      ])
      // {
        pname = name;
        inherit (leanToolchain) version;
        inherit isLibrary;
        leanPackageName = lakeName name;
        leanDeps = deps ++ foreign;
        outputs = [
          "out"
          (if isLibrary then "runtime" else "modules")
        ];
        outputChecks = lib.optionalAttrs isLinux {
          ${runtimeOutput}.disallowedRequisites = [ leanToolchain ];
        };
        src = lib.fileset.toSource {
          root = src;
          fileset = lib.fileset.unions (map (path: src + "/${path}") (paths ++ cFiles));
        };
        postPatch = if builtins.isFunction postPatch then postPatch paths else postPatch;
        # Lake consumes the projected dependencies via nixpkgs' --packages.
        # Prevent a manifest refresh from consulting sibling source trees.
        preBuild = ''
          cp ${config} lakefile.toml
          echo '${
            builtins.toJSON {
              version = "1.2.0";
              name = lakeName name;
              lakeDir = ".lake";
              packagesDir = ".lake/packages";
              packages = [ ];
            }
          }' > lake-manifest.json
        '';
        buildTargets = map (file: "+${graph.${file}.module}:o") files;
        # Lake's executable facet includes dependency objects. Link only the
        # current package's own objects against its dependencies' shared outputs.
        postBuild = ''
          find .lake/build/ir -name '*.c.o.export' -type f | sort > objects
        ''
        + lib.optionalString (cFiles != [ ]) ''
          mkdir -p .lake/build/c
          # Check each FFI definition against Lean's actual declarations before
          # linking. The linker alone would accept incompatible C signatures.
          sed 's/\.o\.export$//' objects > .lake/build/c/units
          cflags=(-fPIC -O2 -I"${leanToolchain}/include" ${lib.escapeShellArgs cFlags})
          for c_file in ${lib.escapeShellArgs cFiles}; do
            c_obj=".lake/build/c/''${c_file}.o"
            mkdir -p "$(dirname "$c_obj")"
            "$CC" "''${cflags[@]}" -fsyntax-only -include "$c_file" @.lake/build/c/units
            "$CC" "''${cflags[@]}" -c "$c_file" -o "$c_obj"
            printf '%s\n' "$c_obj" >> objects
          done
        ''
        + (
          if isLibrary then
            ''
              mkdir -p "$runtime/lib"
              cc ${
                if isLinux then
                  "-shared -Wl,-soname,${sharedName}"
                else
                  "-dynamiclib -Wl,-install_name,$runtime/lib/${sharedName}"
              } \
                -o "$runtime/lib/${sharedName}" \
            ''
          else
            ''
              mkdir -p .lake/build/bin
              cc -o ".lake/build/bin/${name}" \
            ''
        )
        + ''
          ${if isLinux then "-Wl,-z,defs -Wl,--as-needed" else "-Wl,-dead_strip_dylibs"} \
          @objects ${lib.escapeShellArgs linkFlags}
        '';
        postInstall =
          if isLibrary then
            ''
              # Native consumers link the DSO. Do not redistribute its object files.
              find "$out/.lake/build/ir" -name '*.c.o.export*' -delete
              rm -rf "$out/.lake/build/c" "$out/objects"
            ''
          else
            ''
              mkdir -p "$modules/lib/lean"
              (cd .lake/build/lib/lean
               find . -type f \( -name '*.olean*' -o -name '*.ilean' -o -name '*.ir*' \) \
                 ! -name '*.hash' -exec cp --parents -t "$modules/lib/lean" -- {} +)
            '';
        postFixup = lib.optionalString (isLinux && !isLibrary) (
          ''
            program="$out/bin/${name}"
            interpreter="${pkgs.stdenv.cc.bintools.dynamicLinker}"
            [[ "$(patchelf --print-interpreter "$program")" == "$interpreter" ]]
            loaded=$(env -i "$interpreter" --inhibit-cache --list "$program")
            [[ "$loaded" == *"libleanshared.so => ${leanShared}/lib/libleanshared.so "* ]]
          ''
          + lib.optionalString openssl ''
            [[ "$loaded" == *"libcrypto.so.3 => ${ssl}/lib/libcrypto.so.3 "* ]]
            [[ "$loaded" == *"libssl.so.3 => ${ssl}/lib/libssl.so.3 "* ]]
            crypto_line=$(awk -v s="libcrypto.so.3 => ${ssl}/lib/libcrypto.so.3 " 'index($0, s) { print NR; exit }' <<< "$loaded")
            ssl_line=$(awk -v s="libssl.so.3 => ${ssl}/lib/libssl.so.3 " 'index($0, s) { print NR; exit }' <<< "$loaded")
            lean_line=$(awk -v s="libleanshared.so => ${leanShared}/lib/libleanshared.so " 'index($0, s) { print NR; exit }' <<< "$loaded")
            [[ -n "$crypto_line" && -n "$ssl_line" && -n "$lean_line" ]]
            (( crypto_line < lean_line && ssl_line < lean_line ))
          ''
        );
        meta = {
          platforms = [ pkgs.stdenv.hostPlatform.system ];
        }
        // lib.optionalAttrs (!isLibrary) {
          mainProgram = name;
          outputsToInstall = [ "out" ];
        }
        // meta;
        passthru = {
          inherit files;
          hasNative = cFiles != [ ] || lib.any (dep: dep.hasNative or false) deps;
        }
        // lib.optionalAttrs isLibrary {
          inherit linked grpc openssl;
          library = "${drv.runtime}/lib/${sharedName}";
        };
      }
    )).overrideAttrs
      (_: {
        # External package directories share a provider output. Lake sees their
        # path overrides, stdenv only accepts derivations as propagated inputs.
        propagatedBuildInputs = lib.optionals isLibrary deps;
        buildInputs = lib.optionals (!isLibrary) deps;
      });
in
drv
