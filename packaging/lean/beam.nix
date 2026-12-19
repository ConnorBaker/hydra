{
  pkgs,
  leanToolchain,
}:

let
  inherit (pkgs) lib stdenv;
  rev = "01079ce9225eaa5ec16e1c9ce381696983d5e072";
  src = pkgs.fetchFromGitHub {
    owner = "leanprover";
    repo = "lean-beam";
    inherit rev;
    hash = "sha256-zTguWuI+/gCSUxWxZtfmYH0OgUlTRgOjQiG+G7WKG70=";
  };
in
stdenv.mkDerivation {
  pname = "hydra-lean-beam";
  version = "0.2.0-${builtins.substring 0 8 rev}";
  inherit src;

  nativeBuildInputs = [
    pkgs.cmake
    pkgs.python3
    leanToolchain
  ]
  ++ lib.optionals stdenv.hostPlatform.isLinux [ pkgs.patchelf ];

  dontConfigure = true;
  dontPatchELF = true;
  dontStrip = true;
  env.LEAN_CC = "${stdenv.cc}/bin/cc";

  postPatch = ''
    python3 - << 'PY'
    from pathlib import Path
    def patch(path, old, new):
        p = Path(path)
        s = p.read_text()
        assert old in s, f"missing {old!r} in {path}"
        p.write_text(s.replace(old, new, 1))

    patch(
        "scripts/build-toolchain.cmake",
        'execute_process(COMMAND git rev-parse HEAD WORKING_DIRECTORY "''${BEAM_SOURCE}"\n'
        '  OUTPUT_VARIABLE SOURCE_COMMIT OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)',
        'set(SOURCE_COMMIT "${rev}")',
    )
    patch(
        "scripts/build-toolchain.cmake",
        "--unset=LEAN_CC ",
        "",
    )
    patch(
        "scripts/build-toolchain.cmake",
        'execute_process(COMMAND "''${BUILD}/bin/beam-cli''${EXE}" toolchain-build-info',
        """${lib.optionalString stdenv.hostPlatform.isLinux ''
    foreach(NAME beam-cli beam-daemon lean-beam-mcp)
      set(EXECUTABLE "''${BUILD}/bin/''${NAME}")
      set(MATERIALIZED "''${EXECUTABLE}.beam-stage-''${BEAM_BUILD_ID}")
      file(COPY_FILE "''${EXECUTABLE}" "''${MATERIALIZED}")
      file(CHMOD "''${MATERIALIZED}" PERMISSIONS OWNER_READ OWNER_WRITE OWNER_EXECUTE GROUP_READ GROUP_EXECUTE WORLD_READ WORLD_EXECUTE)
      file(RENAME "''${MATERIALIZED}" "''${EXECUTABLE}")
      execute_process(COMMAND "${pkgs.patchelf}/bin/patchelf" "--set-interpreter" "${stdenv.cc.bintools.dynamicLinker}" "''${EXECUTABLE}" COMMAND_ERROR_IS_FATAL ANY)
    endforeach()
    ''}execute_process(COMMAND "''${BUILD}/bin/beam-cli''${EXE}" toolchain-build-info""",
    )
    patch(
        "lakefile.lean",
        '      else if flag == "--sysroot" || (flag == "-isystem" && System.Platform.isWindows) then',
        '      else if flag == "--sysroot" || flag == "-isystem" then',
    )
    patch(
        "lakefile.lean",
        'let sdk ← IO.Process.output { cmd := "xcrun", args := #["--show-sdk-path"] }\n'
        '    unless sdk.exitCode == 0 do error s!"cannot locate the native Apple SDK: {sdk.stderr}"\n'
        '    pure #["-isysroot", sdk.stdout.trimAscii.toString]',
        'match ← IO.getEnv "SDKROOT" with\n'
        '    | some path => pure #["-isysroot", path]\n'
        '    | none =>\n'
        '      let sdk ← IO.Process.output { cmd := "xcrun", args := #["--show-sdk-path"] }\n'
        '      unless sdk.exitCode == 0 do error s!"cannot locate the native Apple SDK: {sdk.stderr}"\n'
        '      pure #["-isysroot", sdk.stdout.trimAscii.toString]',
    )
    PY
  '';

  buildPhase = ''
    runHook preBuild
    export HOME="$TMPDIR/beam-home"
    mkdir -p "$HOME"
    cmake -DLEAN_PREFIX=${leanToolchain} -P scripts/build-toolchain.cmake
    runHook postBuild
  '';

  installPhase = ''
    runHook preInstall
    mkdir -p "$out/bin" "$out/lib/lean"
    for item in ${leanToolchain}/*; do
      name=$(basename "$item")
      case "$name" in
        bin|lib) ;;
        *) ln -s "$item" "$out/$name" ;;
      esac
    done
    for entry in ${leanToolchain}/bin/*; do
      name=$(basename "$entry")
      case "$name" in
        lean-beam|beam-daemon|lean-beam-mcp) ;;
        lean|lake) cp -p "$entry" "$out/bin/$name" ;;
        *) ln -s "$entry" "$out/bin/$name" ;;
      esac
    done
    for entry in ${leanToolchain}/lib/*; do
      name=$(basename "$entry")
      case "$name" in
        lean|lean-beam) ;;
        *) ln -s "$entry" "$out/lib/$name" ;;
      esac
    done
    for entry in ${leanToolchain}/lib/lean/*; do
      ln -s "$entry" "$out/lib/lean/$(basename "$entry")"
    done
    cmake -DLEAN_PREFIX=${leanToolchain} -DPREFIX="$out" -P scripts/install-toolchain.cmake
    runHook postInstall
  '';

  meta = {
    description = "Lean toolchain overlay bundling leanprover/lean-beam from main";
    mainProgram = "lean-beam";
  };
}
