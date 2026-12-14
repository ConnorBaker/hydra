{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Named queue routing with a PostgreSQL executor directory and Kubernetes discovery";
}
