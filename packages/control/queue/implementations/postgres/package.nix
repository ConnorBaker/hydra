{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "PostgreSQL admission, held grants and report checkpoints for named queues";
}
