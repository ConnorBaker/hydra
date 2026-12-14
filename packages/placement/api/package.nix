{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Placement snapshots, plans and their validation";
}
