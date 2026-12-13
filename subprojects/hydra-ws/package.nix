{ buildHydraBinary }:

buildHydraBinary {
  crate = ./.;
  meta.description = "Hydra ws server (Rust)";
}
