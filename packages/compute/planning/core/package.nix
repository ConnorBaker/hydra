{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Pure workload planning, forecast schemas, and locality models";
}
