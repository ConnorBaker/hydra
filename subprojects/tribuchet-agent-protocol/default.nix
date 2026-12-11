{ tribuchet, system }:

let
  pkgs = tribuchet.inputs.nixpkgs.legacyPackages.${system};
  crane = tribuchet.inputs.crane.mkLib pkgs;
  # Use the pinned workspace manifest and lock for Cargo resolution. The build
  # selects only the standalone protocol library and runs its own tests.
  src = tribuchet.packages.${system}.default.src;
in
crane.mkCargoDerivation {
  pname = "tribuchet-agent-protocol";
  version = "0.1.0";
  inherit src;
  cargoArtifacts = null;
  doInstallCargoArtifacts = false;
  allowedReferences = [ ];
  nativeBuildInputs = [ pkgs.protobuf ];
  PROTOC = "${pkgs.protobuf}/bin/protoc";
  strictDeps = true;

  buildPhaseCargoCommand = ''
    cargoWithProfile test --locked --offline --package sandbox-proto --lib
  '';
  installPhaseCommand = ''
    share="$out/share/tribuchet-agent"
    install -Dm644 crates/sandbox-proto/proto/agent.proto "$share/agent.proto"
    install -Dm644 ${tribuchet}/LICENSE "$share/LICENSE"
    "$PROTOC" --proto_path="$share" --descriptor_set_out="$share/agent.pb" "$share/agent.proto"
  '';
}
