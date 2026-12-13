{ buildHydraBinary }:

buildHydraBinary {
  crate = ./.;
  meta.description = "Hydra builder (Rust)";
}
