{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HiGHS placement model, solver invocation and checked solution decoding";
}
