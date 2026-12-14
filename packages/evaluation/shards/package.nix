{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Shard planning, parallel evaluation, authority interface and report materialization";
}
