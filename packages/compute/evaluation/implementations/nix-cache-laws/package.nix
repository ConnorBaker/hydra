{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HydraEvaluationNixCacheLaws conformance laws";
}
