# Loopback CI client with only the public schema and ordinary Python gRPC.
{ pkgs }:

let
  python = pkgs.python3.withPackages (p: [
    p.grpcio
    p.grpcio-tools
    p.protobuf
  ]);
  client = pkgs.runCommand "scheduled-headless-client" { } ''
    mkdir "$out"
    cp ${../services/build-ingress/build_ingress.proto} build_ingress.proto
    ${python}/bin/python3 -m grpc_tools.protoc -I. --python_out="$out" --grpc_python_out="$out" build_ingress.proto
    cp ${./scheduled-headless-client.py} "$out/client.py"
  '';
in
pkgs.writeShellScript "scheduled-headless-client" ''
  exec ${python}/bin/python3 ${client}/client.py "$@"
''
