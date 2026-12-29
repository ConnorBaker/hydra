{ mkLeanProgram }:
mkLeanProgram {
  src = ./.;
  meta.description = "Initialize and recover a grouped PostgreSQL installation";
}
