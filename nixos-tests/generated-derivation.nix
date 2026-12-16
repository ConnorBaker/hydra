{
  system,
  builder,
  releaseGate ? null,
}:

let
  leaf = builtins.toFile "hydra-generated-leaf" "retained dependency\n";
  reference = builtins.toFile "hydra-generated-reference" "${leaf}\n";
  template = derivation {
    name = "hydra-generated";
    outputs = [
      "out"
      "dev"
    ];
    inherit system builder;
    __contentAddressed = true;
    outputHashMode = "recursive";
    outputHashAlgo = "sha256";
    message = "from template";
    inherit reference;
    args = [
      "-c"
      ''
        printf '%s\n%s\n' "$message" "$reference" > "$out"
        printf 'dev %s\n' "$message" > "$dev"
      ''
    ];
  };
  # The producer determines the derivation that the next realization will see.
  producer = derivation {
    name = "${template.name}.drv";
    inherit system builder;
    __contentAddressed = true;
    outputHashMode = "text";
    outputHashAlgo = "sha256";
    templatePath = builtins.unsafeDiscardOutputDependency template.drvPath;
    args = [
      "-c"
      ''
        document=$(< "$templatePath")
        printf '%s' "''${document//from template/from generation}" > "$out"
      ''
    ];
  };
in
{
  ci = {
    job = producer;
    rejected = throw (
      if releaseGate == null then "Intentional generated fixture error" else import releaseGate
    );
  };
}
