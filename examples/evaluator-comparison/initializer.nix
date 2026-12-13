{
  lib,
  writeShellScriptBin,
  python3,
  hydra-evaluator-comparison,
  hydra-evaluator-worker,
}:

writeShellScriptBin "hydra-init-evaluator-comparison" ''
  exec ${lib.getExe python3} ${./initialize.py} \
    ${hydra-evaluator-comparison} \
    ${lib.getExe hydra-evaluator-worker} "$@"
''
