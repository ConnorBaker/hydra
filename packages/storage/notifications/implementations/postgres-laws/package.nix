{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HydraNotificationsPostgresLaws conformance laws";
}
