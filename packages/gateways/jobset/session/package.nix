{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Jobset gateway CSLib session and choreography specs";
}
