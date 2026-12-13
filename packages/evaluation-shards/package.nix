{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Shard planning, parallel evaluation, authority and report materialization";
}
