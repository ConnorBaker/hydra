{ buildHydraBinary }:

buildHydraBinary {
  crate = ./.;
  meta.description = "Hydra queue runner (Rust)";
}
