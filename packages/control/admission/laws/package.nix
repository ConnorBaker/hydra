{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Admission, subscriber, and grant trace laws";
}
