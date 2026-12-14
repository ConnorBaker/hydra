{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Gateway conformance, HTTP observation and recovery laws";
}
