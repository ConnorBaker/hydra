{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Shard report materialization into realization registrations";
}
