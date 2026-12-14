{ buildHydraBinary }:

buildHydraBinary {
  crate = ./.;
  meta.description = "Rust jobset evaluator that runs nix-eval-jobs and records results in PostgreSQL";
}
