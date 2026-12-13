{ buildHydraBinary }:

buildHydraBinary {
  crate = ./.;
  meta.description = "hydra-ad-hoc (experimental, optional): Hydra Builds for ad hoc jobs and ad hoc store usage, over the nix daemon protocol";
}
