{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Cross-component and multi-backend integration and failover laws";
}
