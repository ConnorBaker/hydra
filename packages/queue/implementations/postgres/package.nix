{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "PostgreSQL enrollment, held grants and report checkpoints for named queues";
}
