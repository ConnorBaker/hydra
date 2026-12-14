{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Named queue admission against an executor directory snapshot";
}
