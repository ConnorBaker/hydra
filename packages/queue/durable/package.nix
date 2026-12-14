{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Durable evaluation and realization queues";
}
