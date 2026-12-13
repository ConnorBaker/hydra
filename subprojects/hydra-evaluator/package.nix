{ buildHydraBinary }:

buildHydraBinary {
  crate = ./.;
  meta.description = "Hydra evaluator (Rust)";
}
