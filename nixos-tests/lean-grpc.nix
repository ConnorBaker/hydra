{ pkgs }:

let
  runtime = pkgs.python3.withPackages (ps: [
    ps.grpcio
    ps.protobuf
  ]);
  generator = pkgs.python3.withPackages (ps: [ ps.grpcio-tools ]);
  fixture = pkgs.runCommand "hydra-lean-grpc-fixture" { nativeBuildInputs = [ generator ]; } ''
    mkdir -p "$out"
    cp ${./lean-completion.proto} completion.proto
    python -m grpc_tools.protoc --proto_path=. \
      --python_out="$out" --grpc_python_out="$out" completion.proto
    cp ${./lean-grpc.py} "$out/fixture.py"
  '';
in
{
  client = pkgs.writeShellApplication {
    name = "hydra-lean-grpc-client";
    text = ''
      exec ${runtime}/bin/python ${fixture}/fixture.py "$@"
    '';
  };
}
