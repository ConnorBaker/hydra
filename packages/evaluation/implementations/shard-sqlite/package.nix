{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQLite evaluation shard authority, checkpointing and sealing";
}
