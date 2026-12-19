{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Warm worker demand and scaler gates on a protected PostgreSQL named pool";
}
