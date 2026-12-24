{
  pkgs,
  tribuchet,
  leanRuntime,
}:
let
  source = file: builtins.path { path = "${tribuchet}/crates/tribuchet/src/${file}"; };
  claims = source "worker/resume/delivery/claim.rs";
  worker = source "worker.rs";
  interpreter = leanRuntime.interpreterFor [ "lean-tests/control/SQLiteEvidence.lean" ];
  probe =
    pkgs.runCommand "tribuchet-report-claim"
      {
        nativeBuildInputs = [
          pkgs.rustc
          pkgs.stdenv.cc
        ];
      }
      ''
        cp ${./probe.rs} probe.rs
        # Run ack_delivery, claim, try_deliver, resumable_keys, held_runs,
        # adopt_assignment and remove_build_dir verbatim inside a serialized
        # single-threaded projection of WorkerCtx.
        sed -n -e '/^const CANCELLED:/p' \
          -e '/^static ADOPTIONS:/p' \
          -e '/^static WAITS:/p' ${worker} > worker_consts.rs
        {
          echo 'impl WorkerCtx {'
          sed -n -e '/^    fn resumable_keys(/,/^    }/p' \
            -e '/^    fn held_runs(/,/^    }/p' \
            -e '/^    fn adopt_assignment(/,/^    }/p' ${worker}
          echo '}'
        } > worker_methods.rs
        sed -n '/^pub(super) fn remove_build_dir(/,/^}/p' ${worker} > remove_build_dir.rs
        sed -n -e '/^static ACKED:/p' \
          -e '/^pub(in crate::worker) fn ack_delivery(/,/^}/p' \
          -e '/^fn claim(/,/^}/p' \
          -e '/^pub(in crate::worker) fn try_deliver(/,/^}/p' ${claims} > claim.rs
        sed -n 's/^ *Some(e) if \(.*\) => {$/\1/p' ${claims} > eligible.rs
        rustc --edition=2024 -Dwarnings probe.rs -o "$out"
      '';
in
pkgs.runCommand "tribuchet-reporting-comparison" { } ''
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s ${probe} \
    ${pkgs.lib.getExe interpreter} ${../../lean-tests/control/SQLiteEvidence.lean} ${pkgs.sqlite.bin}/bin/sqlite3
  touch "$out"
''
