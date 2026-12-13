{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Gateway protocol, HTTP observation and recovery laws";
}
