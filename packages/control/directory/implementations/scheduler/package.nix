{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Scheduler CLI commands and admission policy for the shared executor directory";
}
