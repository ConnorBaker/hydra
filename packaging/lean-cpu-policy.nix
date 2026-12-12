# Read-only sampler for dedicated Linux build services. No Cargo registry,
# Tribuchet workspace build, daemon or runtime dependency.
{ pkgs, tribuchet }:
let
  source = "${tribuchet}/crates/tribuchet/src";
in
pkgs.runCommand "hydra-cpu-policy"
  {
    nativeBuildInputs = [
      pkgs.rustc
      pkgs.stdenv.cc
    ];
    meta = {
      mainProgram = "hydra-cpu-policy";
      platforms = pkgs.lib.platforms.linux;
      license = [
        pkgs.lib.licenses.gpl3Only
        pkgs.lib.licenses.mit
      ];
    };
  }
  ''
    cp ${./lean-cpu-policy.rs} main.rs
    cp ${./lean-cpu-policy-tests.rs} lean-cpu-policy-tests.rs
    arbiter=${source}/worker/arbiter
    cp "$arbiter/policy.rs" policy.rs
    # memory's upstream tests depend on tempfile. Exercise its actual
    # budget with synthetic cgroup tests and run policy's own traces.
    sed '/^#\[cfg(test)\]$/,$d' "$arbiter/memory.rs" > memory.rs
    sed -n '/^pub fn stat_field(/,/^}$/p' ${source}/fsutil.rs > fsutil.rs
    # Only the standalone parser and moving average. The recursive
    # thread sampler in Tribuchet silently drops failed reads.
    sed -n '/^use std::collections::VecDeque;/p; /^fn stat_state(/,/^}$/{s/^fn /pub(super) fn /;p;}; /^pub(super) fn mean(/,/^}$/p' "$arbiter/sample.rs" > sample.rs
    rustc --edition=2024 -Dwarnings --test main.rs -o policy-tests
    ./policy-tests
    mkdir -p "$out/bin"
    rustc --edition=2024 -Dwarnings -O main.rs -o "$out/bin/hydra-cpu-policy"
    install -Dm644 ${tribuchet}/LICENSE "$out/share/licenses/hydra-cpu-policy/Tribuchet-MIT"
    install -Dm644 ${../COPYING} "$out/share/licenses/hydra-cpu-policy/Hydra-GPL"
  ''
