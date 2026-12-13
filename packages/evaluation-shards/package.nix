{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Parallel evaluation, shard authority and report materialization";
}
