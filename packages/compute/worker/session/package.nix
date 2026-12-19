{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "CSLib worker control LTS and choreographies";
}
