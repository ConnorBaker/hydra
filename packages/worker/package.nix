{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Worker dispatch, execution authority and activity observations";
}
