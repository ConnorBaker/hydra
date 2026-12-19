{
  pkgs,
  leanRuntime,
}:

let
  tools = pkgs.writeText "hydra-headless-tools.json" (
    builtins.toJSON {
      system = pkgs.stdenv.hostPlatform.system;
      register = pkgs.lib.getExe leanRuntime.components.hydra-headless-register;
      scheduler = pkgs.lib.getExe leanRuntime.components.hydra-scheduler;
      worker = pkgs.lib.getExe leanRuntime.components.hydra-worker;
      sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
      nix = "${pkgs.nix}/bin/nix";
      nixStore = "${pkgs.nix}/bin/nix-store";
      nixInstantiate = "${pkgs.nix}/bin/nix-instantiate";
      bash = "${pkgs.pkgsStatic.bashNonInteractive}/bin/bash";
    }
  );
  example = pkgs.writeShellApplication {
    name = "hydra-headless-example";
    inheritPath = false;
    runtimeEnv.HYDRA_HEADLESS_TOOLS = tools;
    text = ''
      exec ${pkgs.python3}/bin/python3 -I ${./run.py} "$@"
    '';
    meta.description = "Schedule and build a fixed local example without the web service";
  };
  ingress = pkgs.callPackage leanRuntime.programs.hydra-build-ingress.wrap { };
  python = pkgs.python3.withPackages (p: [
    p.grpcio
    p.protobuf
    p.grpcio-tools
  ]);
in
example
// {
  tests.build-ingress = pkgs.runCommand "hydra-build-ingress-test" { } ''
    export TMPDIR="$PWD/ingress-tmp"
    mkdir -p "$TMPDIR" generated
    cp ${../../services/build-ingress/build_ingress.proto} generated/build_ingress.proto
    ${python}/bin/python3 -m grpc_tools.protoc --proto_path=generated \
      --python_out=generated --grpc_python_out=generated generated/build_ingress.proto
    export PYTHONPATH="$PWD/generated"
    ${python}/bin/python3 ${../../lean-tests/gateways/BuildIngress.py} ${./run.py} ${tools} ${pkgs.lib.getExe ingress}
    touch "$out"
  '';
}
