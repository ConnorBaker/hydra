{ pkgs }:

let
  inherit (pkgs) lib stdenv;
  version = lib.removePrefix "leanprover/lean4:v" (lib.trim (builtins.readFile ../lean-toolchain));
  archives = {
    x86_64-linux = {
      platform = "linux";
      hash = "sha256:2e1bbb832870bb81b7131cb70b13aec2cc7ed9f22e2bdbb236b86076ae20382d";
    };
    aarch64-linux = {
      platform = "linux_aarch64";
      hash = "sha256:ab28c2c36d3f5e79b5ef389896f585ef04c6a726a626f7037aef67595c13d04a";
    };
    aarch64-darwin = {
      platform = "darwin_aarch64";
      hash = "sha256:2d0d5d7fb6b6aef18bdb46f70354156d8c1071723d26ec55c12babbec5ddec93";
    };
  };
  inherit (archives.${stdenv.hostPlatform.system}) platform hash;
in
stdenv.mkDerivation {
  pname = "hydra-lean-toolchain";
  inherit version;

  # The upstream release includes Lean, Lake, leantar, and both Beam entry points.
  src = pkgs.fetchurl {
    url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-${platform}.tar.zst";
    inherit hash;
  };

  nativeBuildInputs = [
    pkgs.zstd
  ]
  ++ lib.optionals stdenv.hostPlatform.isLinux [ pkgs.patchelf ];
  dontConfigure = true;
  dontBuild = true;
  dontPatchELF = true;
  dontStrip = true;

  installPhase = ''
    runHook preInstall
    mkdir -p "$out"
    cp -a . "$out"
    ${lib.optionalString stdenv.hostPlatform.isLinux ''
      # Preserve the bundled LLVM and Lean libraries' relative search paths.
      for program in "$out"/bin/*; do
        if patchelf --print-interpreter "$program" >/dev/null 2>&1; then
          patchelf --set-interpreter ${stdenv.cc.bintools.dynamicLinker} "$program"
        fi
      done
    ''}
    runHook postInstall
  '';
}
