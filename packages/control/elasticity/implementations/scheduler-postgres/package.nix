{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "PostgreSQL warm-pool host launch and capacity admission wiring";
}
