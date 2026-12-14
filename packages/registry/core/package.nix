{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Jobset registration, invocation allocation and evaluation work";
}
