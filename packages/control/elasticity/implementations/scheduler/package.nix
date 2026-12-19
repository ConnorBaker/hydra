{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Scheduler admission and operator commands for a pinned executor directory";
}
