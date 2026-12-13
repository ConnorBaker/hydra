{ tribuchet, system }:

let
  pkgs = tribuchet.inputs.nixpkgs.legacyPackages.${system};
  crane = tribuchet.inputs.crane.mkLib pkgs;
  # The root manifest lists unrelated applications explicitly. Give Cargo
  # their target skeletons while testing only the real sandbox-proto crate.
  workspace = tribuchet.packages.${system}.default.src;
  dummy = crane.mkDummySrc { src = workspace; };
  src = pkgs.lib.sourceByRegex workspace [
    "Cargo[.](toml|lock)"
    "crates"
    "crates/sandbox-proto(/.*)?"
  ];
  license = builtins.path { path = "${tribuchet}/LICENSE"; };
in
crane.mkCargoDerivation {
  pname = "tribuchet-agent-protocol";
  version = "0.1.0";
  inherit src;
  postPatch = ''
    cp -r --update=none ${dummy}/crates .
  '';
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
    install -Dm644 ${license} "$share/LICENSE"
    "$PROTOC" --proto_path="$share" --descriptor_set_out="$share/agent.pb" "$share/agent.proto"
  '';
}
