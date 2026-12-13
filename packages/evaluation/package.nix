{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Evaluator capture, inventory and derivation publication";
}
