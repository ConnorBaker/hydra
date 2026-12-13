{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Executor refresh, drain and warm pool history laws";
}
