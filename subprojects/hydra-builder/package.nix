{ buildHydraBinary }:

buildHydraBinary {
  crate = ./.;
  meta.description = "Rust worker that runs Nix builds assigned by the Hydra queue runner";
}
