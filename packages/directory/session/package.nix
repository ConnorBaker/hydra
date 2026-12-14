{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Executor directory registration and retry protocol";
}
