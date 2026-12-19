{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Nix worker eligibility, offer encoding and locality for queue planning";
}
