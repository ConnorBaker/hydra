{
  system,
  builder,
  releaseGate,
}:
let
  dependency = derivation {
    name = "hydra-iets-parallel-dependency";
    inherit system builder;
    outputs = [ "dev" ];
    args = [
      "-c"
      ''printf '%s\n' "headers" > "$dev"''
    ];
  };
  job =
    label: selected:
    derivation {
      name = "hydra-iets-parallel-${label}";
      inherit
        system
        builder
        label
        selected
        ;
      alternate = if selected == "out" then "debug" else "out";
      source = dependency.dev;
      outputs = [
        "out"
        "debug"
      ];
      args = [
        "-c"
        ''
          printf '%s\n' "$label" "$source" > "''${!selected}"
          printf '%s\n' "unselected" > "''${!alternate}"
        ''
      ];
    };
in
{
  ci = {
    first = job "first" "out";
    second = job "second" "debug";
    waitForConsumer = throw (import releaseGate);
  };
}
