{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Placement constraints, shard planning and HiGHS integration";
}
