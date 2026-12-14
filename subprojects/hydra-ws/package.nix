{ buildHydraBinary }:

buildHydraBinary {
  crate = ./.;
  meta.description = "Rust WebSocket server for live Hydra build and step logs";
}
