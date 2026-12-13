{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Evaluator gRPC endpoints and report range readers";
}
