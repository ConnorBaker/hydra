{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Protected evaluation restart through the admission gRPC client";
}
