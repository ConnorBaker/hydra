{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Durable and remote jobset gateway services";
}
