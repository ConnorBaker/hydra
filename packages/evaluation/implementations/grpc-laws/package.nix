{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Evaluator gRPC report fallback, Start and shard admission laws";
}
