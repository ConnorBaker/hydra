{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HydraDeliverySQLiteLaws conformance laws";
}
