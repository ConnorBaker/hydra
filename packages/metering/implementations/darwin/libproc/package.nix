{
  lib,
  runCommandCC,
  leanToolchain,
  population,
  writeShellScriptBin,
}:

# Compile the source contract, adapter and forecast projection. This check does not need
# a worker deployment, a Nix daemon inside the test or the rest of Hydra.
runCommandCC "hydra-darwin-process-telemetry"
  {
    allowSubstitutes = false;
    preferLocalBuild = true;
    meta.platforms = lib.platforms.darwin;
    # Keep Mathlib out of the native sampling path. Build the population
    # reader only after the supervised worker has produced its log.
    passthru.replay = writeShellScriptBin "hydra-darwin-population" ''
      export LEAN_PATH="${population}/lib/lean"
      exec ${leanToolchain}/bin/lean -DwarningAsError=true --run ${../../../../../lean-tests/DarwinPopulation.lean} "$@"
    '';
  }
  ''
    mkdir -p "$out/bin" HydraMetering HydraMeteringDarwin HydraForecast/PhaseTelemetry HydraPlacementApi/Snapshot
    flags=(-std=c17 -D_DARWIN_C_SOURCE -Wall -Wextra -Werror)
    "$CC" "''${flags[@]}" ${./read.c} -o "$out/bin/hydra-libproc"
    "$CC" "''${flags[@]}" ${./test-worker.c} -o test-worker

    export LEAN_PATH="$PWD"
    cp ${../../../core/HydraMetering/PhaseProfile.lean} HydraMetering/PhaseProfile.lean
    cp ${../../../core/HydraMetering/PhaseSampler.lean} HydraMetering/PhaseSampler.lean
    cp ${../HydraMeteringDarwin/ProcessTelemetry.lean} HydraMeteringDarwin/ProcessTelemetry.lean
    cp ${../../../core/HydraMetering/PhaseRecording.lean} HydraMetering/PhaseRecording.lean
    cp ${../../../../placement/api/HydraPlacementApi/Snapshot/Basic.lean} HydraPlacementApi/Snapshot/Basic.lean
    cp ${../../../../planning/forecast/HydraForecast/ForecastGuard.lean} HydraForecast/ForecastGuard.lean
    cp ${../../../../planning/forecast/HydraForecast/PhaseTelemetry/Metric.lean} HydraForecast/PhaseTelemetry/Metric.lean
    cp ${../../../../planning/forecast/HydraForecast/PhaseTelemetry/Projection.lean} HydraForecast/PhaseTelemetry/Projection.lean
    for name in HydraMetering/{PhaseProfile,PhaseSampler,PhaseRecording} HydraMeteringDarwin/ProcessTelemetry \
        HydraPlacementApi/Snapshot/Basic HydraForecast/ForecastGuard HydraForecast/PhaseTelemetry/{Metric,Projection}; do
      ${leanToolchain}/bin/lean -DwarningAsError=true -o "$name.olean" "$name.lean"
    done
    ${leanToolchain}/bin/lean -DwarningAsError=true --run ${../../../../../lean-tests/DarwinProcessTelemetry.lean} \
      "$out/bin/hydra-libproc" "$PWD/test-worker"
  ''
