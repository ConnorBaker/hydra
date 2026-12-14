{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "PostgreSQL evaluation journal and retained page reader";
}
