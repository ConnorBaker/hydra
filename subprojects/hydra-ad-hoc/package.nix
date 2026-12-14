{ buildHydraBinary }:

buildHydraBinary {
  crate = ./.;
  meta.description = "Experimental Rust proxy for submitting ad hoc Hydra builds over the Nix daemon protocol";
}
