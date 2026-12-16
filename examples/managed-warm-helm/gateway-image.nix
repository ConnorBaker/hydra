{
  hydra,
  system ? "x86_64-linux",
}:
let
  pkgs = hydra.inputs.nixpkgs.legacyPackages.${system};
in
pkgs.dockerTools.buildLayeredImage {
  name = "hydra-scheduled-gateway";
  tag = "operator";
  contents = [
    hydra.packages.${system}.hydra-lean-runtime.programs.hydra-web-gateway
    pkgs.postgresql_17
    pkgs.curl
    pkgs.socat
    pkgs.gzip
    pkgs.dockerTools.fakeNss
  ];
  config.Env = [ "PATH=/bin" ];
}
