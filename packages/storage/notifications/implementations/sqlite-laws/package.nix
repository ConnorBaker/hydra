{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HydraNotificationsSQLiteLaws conformance laws";
}
