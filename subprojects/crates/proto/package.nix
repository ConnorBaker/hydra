{
  lib,
  craneLib,
  testArgs,
}:
let
  pname = (lib.importTOML ./Cargo.toml).package.name;
in
# Compile both generated gRPC roles and the queue runner's DB conversions.
craneLib.cargoTest (
  testArgs ./.
  // {
    inherit pname;
    version = (lib.importTOML ../../../Cargo.toml).workspace.package.version;
    # The Rust encoding test constructs its own expected bytes. Check
    # the schema separately on the same tag-1, 38-byte store basename.
    preCheck = ''
      sample=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-hello
      printf '\x0a\x26%s' "$sample" > expected
      printf 'path: "%s"\n' "$sample" |
        protoc -Isubprojects/proto --encode=nix.store.v1.StorePath v1/store.proto |
        cmp expected -
    '';
    cargoTestExtraArgs = "--package ${pname} --lib --features client,server,db";
  }
)
