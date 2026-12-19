{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Shared JSON formats for notification journals and build decision rosters";
}
