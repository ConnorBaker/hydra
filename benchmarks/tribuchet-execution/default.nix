{
  pkgs,
  tribuchet,
  leanRuntime,
}:
let
  agent = builtins.path { path = "${tribuchet}/crates/tribuchet/src/worker/agent.rs"; };
  interpreter = leanRuntime.interpreterFor [ "lean-tests/compute/ExecutionReplay.lean" ];
  probe =
    pkgs.runCommand "tribuchet-execution-probe"
      {
        nativeBuildInputs = [
          pkgs.rustc
          pkgs.stdenv.cc
        ];
      }
      ''
        cp ${./probe.rs} probe.rs
        sed -n -e '/^impl Agent {/,/^}/p' \
          -e '/^fn spawn_plain(/,/^}/p' \
          -e '/^fn rewrite_tmp_dir_env(/,/^}/p' \
          -e '/^fn handle_adopt(/,/^}/p' \
          -e '/^fn handle_kill(/,/^}/p' \
          -e '/^fn handle_finish(/,/^}/p' \
          -e '/^fn handle_cleanup(/,/^}/p' \
          -e '/^fn notify_exit(/,/^}/p' ${agent} > agent.rs
        rustc --edition=2024 -Dwarnings probe.rs -o "$out"
      '';
in
pkgs.runCommand "tribuchet-execution-comparison" { } ''
  token=00000000000000000000000000000001
  mkdir upstream hydra
  (cd upstream && ${pkgs.coreutils}/bin/timeout 30s ${probe} run "$token")
  replay() {
    ${pkgs.coreutils}/bin/timeout 30s ${pkgs.lib.getExe interpreter} -DwarningAsError=true \
      --run ${../../lean-tests/compute/ExecutionReplay.lean} "$1" ${probe} "$token" "$PWD/hydra"
  }
  status=0
  replay start > reply || status=$?
  test "$status" = 75
  test ! -s reply
  replay recover
  touch "$out"
''
