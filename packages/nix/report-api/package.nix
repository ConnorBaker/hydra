{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Nix evaluation reports and retained journal profile checks";
}
