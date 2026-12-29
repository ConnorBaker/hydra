# Reusable fault-injection, report-producer, and stub helpers for lean-tests.
{ pkgs }:
let
  mkSqliteFaultProxy =
    name: body:
    pkgs.writeShellScript name ''
      set -eu
      ${body}
    '';

  mkPsqlFaultProxy =
    name: body:
    pkgs.writeShellScript name ''
      set -eu
      ${body}
    '';

  mkPsqlDropAfterCommit =
    {
      name,
      match,
      exitCode ? 75,
      marker ? null,
    }:
    mkPsqlFaultProxy name ''
      sql=$(${pkgs.coreutils}/bin/cat)
      if [[ "$sql" == *'${match}'* ]]; then
        ${pkgs.postgresql}/bin/psql "$@" <<< "$sql" >/dev/null
        ${pkgs.lib.optionalString (marker != null) ": > \"${marker}\""}
        exit ${toString exitCode}
      fi
      exec ${pkgs.postgresql}/bin/psql "$@" <<< "$sql"
    '';

  mkGateWait =
    {
      readyFile ? null,
      resumeFile,
      testFlag ? "-e",
      sleepSeconds ? "0.02",
      iterations ? 500,
      onResume ? "exit 75",
      onTimeout ? "exit 72",
    }:
    ''
      ${pkgs.lib.optionalString (readyFile != null) ": > \"${readyFile}\""}
      for ((i=0; i<${toString iterations}; i++)); do
        if [[ ${testFlag} "${resumeFile}" ]]; then ${onResume}; fi
        ${pkgs.coreutils}/bin/sleep ${sleepSeconds}
      done
      ${onTimeout}
    '';

  mkReportProducer =
    name: body:
    pkgs.writeShellScript name body;

  earlyReportProducer = mkReportProducer "early-report-producer" ''
    printf '%s\n' '{"attrPath":["early"],"drvPath":"/nix/store/early.drv","outputs":{"out":null}}'
    for arg in "$@"; do
      case "$arg" in
        */release.nix)
          ${mkGateWait {
            resumeFile = "$arg";
            testFlag = "-f";
            sleepSeconds = "0.1";
            iterations = 600;
            onResume = "exit 0";
            onTimeout = "";
          }}
          ;;
      esac
    done
    exit 1
  '';

  prefixReportProducer = mkReportProducer "prefix-report-producer" ''
    for i in 1 2; do
      printf '%s\n' '{"attrPath":["prior"],"fatal":false,"error":"duplicate"}'
    done
    ${earlyReportProducer} "$@" || exit $?
    printf '%s\n' '{"attrPath":["early"],"drvPath":"/nix/store/conflicting.drv","outputs":{"out":null}}'
  '';

  dropPostgresReply =
    expected:
    pkgs.writeShellScript "drop-postgres-${expected}-reply" ''
      response=$(${pkgs.postgresql}/bin/psql "$@") || exit $?
      if [ "$response" = '${expected}' ] || [ "$response" = '${expected}'$'\nhydra-journal-committed' ]; then
        printf '%s\n' 'injected lost PostgreSQL ${expected} reply after commit' >&2
        exit 24
      fi
      printf '%s\n' "$response"
    '';
in
{
  inherit
    mkSqliteFaultProxy
    mkPsqlFaultProxy
    mkPsqlDropAfterCommit
    mkGateWait
    mkReportProducer
    earlyReportProducer
    prefixReportProducer
    dropPostgresReply
    ;

  # Lose only the reply to the committed ordinary grant. Keep libpq's
  # configured service, transaction input and errors unchanged.
  loseNamedGrant = mkPsqlDropAfterCommit {
    name = "lose-named-grant";
    match = "DO $grant$";
    exitCode = 75;
  };

  # Stop just the first worker's inbox INSERT before dispatch or after
  # SQLite exits successfully. Keep its caller blocked during peer recovery.
  interruptInbox = mkSqliteFaultProxy "interrupt-notification-inbox" ''
    case "$*" in
      *"INSERT INTO hydra_notifications (scope, id, destination, payload)"*)
        if [[ -e "$notificationGate.commit" ]]; then
          answer=$(${pkgs.sqlite.bin}/bin/sqlite3 "$@")
          [[ "$answer" == recorded ]] || exit 71
        fi
        ${mkGateWait {
          readyFile = "$notificationGate.ready";
          resumeFile = "$notificationGate.resume";
          sleepSeconds = "0.02";
          iterations = 500;
          onResume = "exit 75";
          onTimeout = "exit 72";
        }}
        ;;
    esac
    exec ${pkgs.sqlite.bin}/bin/sqlite3 "$@"
  '';

  openSourceProducer = mkReportProducer "open-source-producer" ''
    for ((i=0; i<10; i++)); do
      printf '{"attrPath":["x%d"],"fatal":false,"error":"fixture"}\n' "$i"
    done
  '';

  preReportBarrierProducer = mkReportProducer "pre-report-barrier-producer" ''
    for arg in "$@"; do
      case "$arg" in
        */drain-release.nix)
          ${mkGateWait {
            resumeFile = "$arg.unblock";
            testFlag = "-f";
            sleepSeconds = "0.05";
            iterations = 600;
            onResume = ''printf '%s\n' '{"attrPath":["early"],"drvPath":"/nix/store/early.drv","outputs":{"out":null}}'; exit 0'';
            onTimeout = "";
          }}
          ;;
      esac
    done
    exit 1
  '';

  failedSuccessorProducer = mkReportProducer "failed-successor-producer" ''
    ${prefixReportProducer} "$@" || exit $?
    exit 73
  '';

  pauseSuccessor = mkPsqlFaultProxy "interrupt-successor-comparison" ''
    sql=$(${pkgs.coreutils}/bin/cat)
    if [[ "$sql" == *'register_intent('* ]]; then
      ${pkgs.postgresql}/bin/psql "$@" <<< "$sql" >/dev/null
      : > "$PGSERVICEFILE.registration"
      exit 75
    fi
    if [[ ! -e "$PGSERVICEFILE.granted" && "$sql" == *'INSERT INTO hydra_resource_reserved.report_successors'* ]]; then
      ${pkgs.postgresql}/bin/psql "$@" <<< "$sql" >/dev/null
      : > "$PGSERVICEFILE.granted"
      exit 75
    fi
    if [[ -e "$PGSERVICEFILE.hide" && "$sql" == *'SELECT EXISTS (SELECT FROM hydra_resource_reserved.report_successors'* ]]; then
      [[ "$sql" == *"SELECT 'hydra-journal-committed';" ]]
      printf 'f\nhydra-journal-committed\n'
      exit 0
    fi
    if [[ "$sql" == *'SELECT concat(g.operation,'* ]]; then
      if [[ -e "$PGSERVICEFILE.first" ]]; then
        ${pkgs.postgresql}/bin/psql "$@" <<< "$sql" >/dev/null
        ${mkGateWait {
          readyFile = "$PGSERVICEFILE.paused";
          resumeFile = "$PGSERVICEFILE.resume";
          sleepSeconds = "0.05";
          iterations = 1200;
          onResume = '': > "$PGSERVICEFILE.dropped"; exit 75'';
          onTimeout = "exit 76";
        }}
      fi
      : > "$PGSERVICEFILE.first"
    fi
    exec ${pkgs.postgresql}/bin/psql "$@" <<< "$sql"
  '';

  largeDiagnostic = mkReportProducer "large-diagnostic" ''
    if [[ "$2" == "empty.nix" ]]; then exit 0; fi
    printf '%s%*s\n' '{"attrPath":["x"],"fatal":false,"error":"fixture"}' 16777216 ""
  '';

  pauseSubscriberEdit = mkSqliteFaultProxy "pause-subscriber-edit" ''
    pause() {
      ${mkGateWait {
        readyFile = "$raceDir/paused";
        resumeFile = "$raceDir/resume";
        sleepSeconds = "0.02";
        iterations = 1000;
        onResume = "return";
        onTimeout = "exit 28";
      }}
    }
    case "$*" in
      *"SELECT lower(hex(snapshot)) FROM hydra_shared_groups"*)
        reply=$(${pkgs.sqlite.bin}/bin/sqlite3 "$@")
        if [[ "$raceOrder" == sealed || "$raceOrder" == rollback ]]; then pause; fi
        printf '%s\n' "$reply"
        ;;
      *"UPDATE hydra_shared_groups SET snapshot ="*"THEN 'retry'"*)
        if [[ "$raceOrder" == withdrawn && ! -e "$raceDir/paused" ]]; then pause; fi
        reply=$(${pkgs.sqlite.bin}/bin/sqlite3 "$@")
        printf '%s\n' "$reply" >> "$raceDir/edits"
        if [[ "$raceOrder" == issued && ! -e "$raceDir/paused" ]]; then pause; fi
        printf '%s\n' "$reply"
        ;;
      *) exec ${pkgs.sqlite.bin}/bin/sqlite3 "$@" ;;
    esac
  '';

  replaceSharedPool = mkSqliteFaultProxy "replace-shared-pool" ''
    ${pkgs.sqlite.bin}/bin/sqlite3 "$@"
    case "$*" in
      *"_pool (singleton, name, capacity)"*)
        ${pkgs.coreutils}/bin/mv "$poolDir/live" "$poolDir/original"
        ${pkgs.coreutils}/bin/mv "$poolDir/replacement" "$poolDir/live"
        ;;
    esac
  '';

  boundedRegistrationReads = pkgs.writeShellScript "bounded-registration-reads" ''
    input="$(${pkgs.coreutils}/bin/cat)"
    case "$input" in
      *"FROM hydra_jobset_runs WHERE scope = "*"ORDER BY invocation;"*|\
      *"FROM hydra_realization_intents ORDER BY request_id;"*)
        printf '%s\n' 'fixture rejected an unbounded registration read' >&2
        exit 27
        ;;
    esac
    exec ${pkgs.sqlite.bin}/bin/sqlite3 "$@" <<<"$input"
  '';

  dropNativeInsertReply = mkSqliteFaultProxy "drop-native-insert-reply" ''
    for arg in "$@"; do
      if [[ "$arg" == *"INSERT INTO hydra_native_publications"* ]]; then
        reply=$(${pkgs.sqlite.bin}/bin/sqlite3 "$@")
        [[ "$reply" == 1 ]] || exit 1
        echo "lost SQLite publication reply" >&2
        exit 73
      fi
    done
    exec ${pkgs.sqlite.bin}/bin/sqlite3 "$@"
  '';

  deadlineClient = pkgs.writeShellScript "postgres-read-deadline-client" ''
    set -eu
    if [[ $1 == probe ]]; then kill -0 "$2" 2>/dev/null; exit 0; fi
    test "$1" = --dbname
    name=''${2#service=}
    echo "$$" > "$PGSERVICEFILE.$name"
    case "$name" in
      blocked) exec ${pkgs.coreutils}/bin/sleep 8 ;;
      duplex) printf '%1048576s' ' '; printf '%1048576s' ' ' >&2 ;;
    esac
    while IFS= read -r line; do :; done
    printf 'ok\n'
    case "$name" in
      delayed) exec ${pkgs.coreutils}/bin/sleep 8 ;;
      warning) echo 'uncertain output' >&2 ;;
      failed) exit 27 ;;
      invalid) printf '\377' ;;
      duplex) ;;
      *) exit 28 ;;
    esac
  '';

  dropLaunchReply = dropPostgresReply "acquired";

  managedWorkerSystemd = pkgs.writeShellScript "managed-worker-test-systemd" ''
    test -z "''${PGPASSWORD+x}" || exit 30
    while [ "$#" -gt 0 ] && [ "$1" != -- ]; do shift; done
    test "$#" -gt 1 || exit 31
    shift
    exec "$@"
  '';

  managedWorkerNix = pkgs.writeShellScript "managed-worker-test-nix" ''
    test -z "''${PGPASSWORD+x}" || exit 32
    for argument in "$@"; do
      case "$argument" in
        derivation)
          printf '%s\n' '{"version":4,"derivations":{"selected.drv":{"version":4,"system":"fixture","outputs":{"out":{"path":"expected"}},"inputs":{"drvs":{},"srcs":[]}}}}'
          exit ;;
        build)
          printf '%s\n' '[{"drvPath":"/nix/store/selected.drv","outputs":{"out":"/nix/store/expected"}}]'
          exit ;;
      esac
    done
    exit 33
  '';

  # Pause the ordinary worker's unrooted command until both charges are checked.
  issuerNix = pkgs.writeShellScript "issuer-worker-test-nix" ''
    set -eu
    work="$HYDRA_ISSUER_FIXTURE"
    for argument in "$@"; do
      case "$argument" in
        derivation)
          printf '%s\n' '{"version":4,"derivations":{"11111111111111111111111111111111-selected.drv":{"version":4,"system":"fixture","outputs":{"out":{"path":"00000000000000000000000000000000-expected"}},"inputs":{"drvs":{},"srcs":[]}}}}'
          exit ;;
        build)
          while [ "$1" != build ]; do shift; done
          test "$#" -eq 5 && test "$2" = --no-link && test "$3" = --json && test "$4" = -- && \
            test "$5" = '/nix/store/11111111111111111111111111111111-selected.drv^out' || exit 40
          printf '%s\n' "$*" >> "$work/entered"
          ${mkGateWait {
            resumeFile = "$work/finish";
            testFlag = "-f";
            sleepSeconds = "0.1";
            iterations = 1200;
            onResume = ''printf '%s\n' '[{"drvPath":"/nix/store/11111111111111111111111111111111-selected.drv","outputs":{"out":"/nix/store/00000000000000000000000000000000-expected"}}]' ; exit'';
            onTimeout = "exit 41";
          }} ;;
        path-info)
          test -f "$work/finish" || exit 42
          printf '%s\n' '{"info":{"00000000000000000000000000000000-expected":{"version":2,"storeDir":"/nix/store","narHash":"sha256-issuer-fixture","narSize":54,"references":[]}}}'
          exit ;;
        store)
          test -f "$work/finish" || exit 43
          ${pkgs.coreutils}/bin/cat > /dev/null
          exit ;;
      esac
    done
    exit 44
  '';

  cleanWorkerManager = pkgs.writeShellScript "hydra-clean-worker-manager" ''
    while [ "$#" -gt 0 ] && [ "$1" != -- ]; do shift; done
    test "$#" -gt 1 || exit 30
    shift
    if [ "$1" != "$HYDRA_TEST_EXECUTOR" ]; then
      printf 'unexpected detached executor %s\n' "$1" > "$HYDRA_TEST_LOG"
      exit 31
    fi
    output=$(${pkgs.coreutils}/bin/env -i PATH= "$@" 2>&1)
    status=$?
    printf '%s\n' "$output" > "$HYDRA_TEST_LOG.pending"
    ${pkgs.coreutils}/bin/mv "$HYDRA_TEST_LOG.pending" "$HYDRA_TEST_LOG"
    exit "$status"
  '';

  warmEntryManager = pkgs.writeShellScript "hydra-warm-entry-manager" ''
    while [ "$#" -gt 0 ] && [ "$1" != -- ]; do shift; done
    test "$#" -eq 4 || exit 30
    shift
    test "$2" = --execute-managed-warm-nix || exit 31
    printf '%s' "$3" > "$HYDRA_WARM_ENTRY_DIR/handoff"
    exit 24
  '';

  warmEntryCommand = pkgs.writeShellScript "hydra-warm-entry-command" ''
    printf '%s\n' "$*" >> "$HYDRA_WARM_ENTRY_DIR/entered"
    ${mkGateWait {
      resumeFile = "$HYDRA_WARM_ENTRY_DIR/release";
      sleepSeconds = "0.02";
      iterations = 600;
      onResume = "exit 24";
      onTimeout = "exit 32";
    }}
  '';
}
