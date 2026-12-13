{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Exact evaluation trigger registration and durable run observations";
}
