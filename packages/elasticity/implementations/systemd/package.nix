{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Conditional warm worker lifecycle operations for a fixed systemd host";
}
