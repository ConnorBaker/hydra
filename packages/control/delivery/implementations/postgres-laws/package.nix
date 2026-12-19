{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HydraDeliveryPostgresLaws conformance laws";
}
