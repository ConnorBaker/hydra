{
  system,
  builder,
  releaseGate ? null,
}:

let
  dependency = derivation {
    name = "hydra-iets-dependency";
    inherit system builder;
    outputs = [
      "out"
      "dev"
    ];
    args = [
      "-c"
      ''printf '%s\n' "base" > "$out"; printf '%s\n' "headers" > "$dev"''
    ];
  };
in
{
  ci = {
    job =
      (derivation {
        name = "hydra-iets-job";
        inherit system builder;
        source = dependency.dev;
        outputs = [
          "out"
          "debug"
        ];
        args = [
          "-c"
          ''printf '%s\n' "$source" > "$out"; printf '%s\n' "debug" > "$debug"''
        ];
      })
      // {
        meta.description = "Hydra evaluator JSON fixture";
      };
    rejected = throw (
      if releaseGate == null then "Intentional Hydra evaluator fixture error" else import releaseGate
    );
  };
}
