{ buildHydraBinary }:

buildHydraBinary {
  crate = ./.;
  meta.description = "Rust queue runner that dispatches Hydra build steps to builders over gRPC";
}
