{
  lib,
  runCommandCC,
  leanToolchain,
}:

# Compile just the source contract and this adapter. This check does not need
# a worker deployment, a Nix daemon inside the test or the rest of Hydra.
runCommandCC "hydra-darwin-process-telemetry"
  {
    allowSubstitutes = false;
    preferLocalBuild = true;
    meta.platforms = lib.platforms.darwin;
  }
  ''
    mkdir -p "$out/bin" HydraMetering HydraMeteringDarwin
    flags=(-std=c17 -D_DARWIN_C_SOURCE -Wall -Wextra -Werror)
    "$CC" "''${flags[@]}" ${./read.c} -o "$out/bin/hydra-libproc"
    "$CC" "''${flags[@]}" ${./test-worker.c} -o test-worker

    export LEAN_PATH="$PWD"
    cp ${../../../core/HydraMetering/PhaseProfile.lean} HydraMetering/PhaseProfile.lean
    cp ${../../../core/HydraMetering/PhaseSampler.lean} HydraMetering/PhaseSampler.lean
    cp ${../HydraMeteringDarwin/ProcessTelemetry.lean} HydraMeteringDarwin/ProcessTelemetry.lean
    for name in HydraMetering/{PhaseProfile,PhaseSampler} HydraMeteringDarwin/ProcessTelemetry; do
      ${leanToolchain}/bin/lean -DwarningAsError=true -o "$name.olean" "$name.lean"
    done
    ${leanToolchain}/bin/lean -DwarningAsError=true --run ${../../../../../lean-tests/DarwinProcessTelemetry.lean} \
      "$out/bin/hydra-libproc" "$PWD/test-worker"
  ''
