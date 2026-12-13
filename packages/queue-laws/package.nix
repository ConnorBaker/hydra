{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Queue eligibility, cursor progress and materialization laws";
}
