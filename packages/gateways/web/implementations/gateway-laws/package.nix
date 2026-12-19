{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Web gateway HTTP observation and recovery laws";
}
