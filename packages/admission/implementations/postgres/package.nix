{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "PostgreSQL grant proposal journal for recoverable admission";
}
