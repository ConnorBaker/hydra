{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Named queue routing, PostgreSQL executor registration and Kubernetes discovery";
}
