{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Forecast input from native profile files and Tribuchet SQLite archives";
}
