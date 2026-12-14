{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Queue enrollment, report selection and worker dispatch";
}
