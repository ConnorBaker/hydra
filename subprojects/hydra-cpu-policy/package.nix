# Tribuchet supplies selected private modules at build time. The resulting
# binary uses only the Rust standard library and needs no Cargo registry.
{
  lib,
  runCommand,
  rustc,
  stdenv,
  tribuchet,
}:
let
  upstream = path: builtins.path { path = "${tribuchet}/${path}"; };
  source = path: upstream "crates/tribuchet/src/${path}";
  arbiter = name: source "worker/arbiter/${name}";
  nativeBuildInputs = [
    rustc
    stdenv.cc
  ];
  prepare = ''
    cp ${./src/main.rs} main.rs
    cp ${arbiter "policy.rs"} policy.rs
    # memory's upstream tests depend on tempfile. Exercise its actual
    # budget with synthetic cgroup tests and run policy's own traces.
    sed '/^#\[cfg(test)\]$/,$d' ${arbiter "memory.rs"} > memory.rs
    sed -n '/^pub fn stat_field(/,/^}$/p' ${source "fsutil.rs"} > fsutil.rs
    # Only the standalone parser and moving average. The recursive
    # thread sampler in Tribuchet silently drops failed reads.
    sed -n '/^use std::collections::VecDeque;/p; /^fn stat_state(/,/^}$/{s/^fn /pub(super) fn /;p;}; /^pub(super) fn mean(/,/^}$/p' ${arbiter "sample.rs"} > sample.rs
  '';
in
runCommand "hydra-cpu-policy"
  {
    inherit nativeBuildInputs;
    passthru.tests.unit = runCommand "hydra-cpu-policy-tests" { inherit nativeBuildInputs; } ''
      ${prepare}
      cp ${./src/tests.rs} tests.rs
      rustc --edition=2024 -Dwarnings --test main.rs -o policy-tests
      ./policy-tests
      touch "$out"
    '';
    meta = {
      mainProgram = "hydra-cpu-policy";
      platforms = lib.platforms.linux;
      license = [
        lib.licenses.gpl3Only
        lib.licenses.mit
      ];
    };
  }
  ''
    ${prepare}
    mkdir -p "$out/bin"
    rustc --edition=2024 -Dwarnings -O main.rs -o "$out/bin/hydra-cpu-policy"
    install -Dm644 ${upstream "LICENSE"} "$out/share/licenses/hydra-cpu-policy/Tribuchet-MIT"
    install -Dm644 ${../../COPYING} "$out/share/licenses/hydra-cpu-policy/Hydra-GPL"
  ''
