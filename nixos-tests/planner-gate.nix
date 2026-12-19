{ pkgs }:

let
  runtime = pkgs.python3.withPackages (python: [
    python.grpcio
    python.protobuf
  ]);
  generator = pkgs.python3.withPackages (python: [ python.grpcio-tools ]);
  fixture = pkgs.runCommand "hydra-planner-gate" { nativeBuildInputs = [ generator ]; } ''
    mkdir -p "$out"
    cp ${../packages/compute/placement/implementations/grpc/HydraPlacementRpc/Grpc/scheduler.proto} scheduler.proto
    python -m grpc_tools.protoc --proto_path=. --python_out="$out" --grpc_python_out="$out" scheduler.proto
    cp ${./planner-gate.py} "$out/gate.py"
  '';
in
pkgs.writeShellScript "hydra-planner-gate" ''
  exec ${runtime}/bin/python3 ${fixture}/gate.py "$@"
''
