{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "In-memory and PostgreSQL executor directories, named queue routing and Kubernetes discovery";
}
