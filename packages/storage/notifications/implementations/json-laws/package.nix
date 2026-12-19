{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HydraNotificationsJsonLaws conformance laws";
}
