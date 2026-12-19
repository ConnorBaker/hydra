{
  pkgs,
  tribuchet,
  leanRuntime,
}:
let
  source = file: builtins.path { path = "${tribuchet}/crates/tribuchet/src/${file}"; };
  claims = source "worker/resume/delivery/claim.rs";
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
        # Run claim verbatim. Select only the field updates, ask gate and
        # acknowledgement predicate used in the fixture's serialized projection.
        sed -n '/^fn claim(/,/^}/p' ${claims} > claim.rs
        {
          echo '{'
          sed -n '/e.adoption = ADOPTIONS.fetch_add/,/e.awaited = true;/p' ${source "worker.rs"}
          echo '}'
        } > adopt.rs
        {
          echo '{'
          sed -n '/if asked == Some(e.adoption)/,/^        }$/p' ${claims}
          echo '}'
        } > ask.rs
        sed -n 's/^ *Some(e) if \(.*\) => {$/\1/p' ${claims} > eligible.rs
        rustc --edition=2024 -Dwarnings probe.rs -o "$out"
      '';
in
pkgs.runCommand "tribuchet-reporting-comparison" { } ''
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s ${probe} \
    ${pkgs.lib.getExe interpreter} ${../../lean-tests/control/SQLiteEvidence.lean} ${pkgs.sqlite.bin}/bin/sqlite3
  touch "$out"
''
