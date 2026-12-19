{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "File-backed Nix execution, retirement and recovery laws";
}
