{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Filesystem named delivery orders, locks, and acknowledgements";
}
