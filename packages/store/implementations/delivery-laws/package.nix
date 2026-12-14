{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Conformance of named delivery, native publication and managed reclamation";
}
