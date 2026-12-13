{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Placement service and upload protocols";
}
