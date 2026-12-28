{
  pkgs,
  leanRuntime,
  iets,
}:

pkgs.runCommand "hydra-iets-inventory-journal" { } ''
  export TMPDIR="$PWD/iets-inventory-tmp"
  mkdir -p "$TMPDIR"
  observations="$TMPDIR/collector"

  ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
    ${pkgs.python3}/bin/python3 ${../control/IetsInventoryProbe.py} ${pkgs.lib.getExe iets} "$observations" --collector

  check_lean() {
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
      ${pkgs.lib.getExe leanRuntime.interpreter} -DwarningAsError=true --run "$@"
  }
  check_lean ${./IetsInventory.lean} "$observations"
  check_lean ${./IetsInventoryJournal.lean} ${pkgs.sqlite.bin}/bin/sqlite3 \
    "$TMPDIR/inventory.sqlite3" "$observations"
  NIX_REMOTE="local?root=$TMPDIR/stock" IETS_OFFLINE=1 IETS_CACHE=false IETS_PROGRESS=false \
    XDG_CONFIG_HOME="$TMPDIR/no-config" NIX_CONF_DIR="$TMPDIR/no-config" \
    NIX_USER_CONF_FILES= XDG_CACHE_HOME="$TMPDIR" \
    NIX_CONFIG="restrict-eval = true
  allowed-uris =" \
    check_lean ${./IetsInventoryLive.lean} ${pkgs.lib.getExe iets} ${pkgs.sqlite.bin}/bin/sqlite3 \
      "$TMPDIR/live.sqlite3" ${pkgs.nix}/bin/nix-instantiate
  mkdir "$TMPDIR/profile"
  IETS_OFFLINE=1 IETS_CACHE=false IETS_PROGRESS=false \
    XDG_CONFIG_HOME="$TMPDIR/no-config" NIX_CONF_DIR="$TMPDIR/no-config" \
    NIX_USER_CONF_FILES= XDG_CACHE_HOME="$TMPDIR" \
    check_lean ${../control/IetsInventoryProfile.lean} ${pkgs.lib.getExe iets} ${pkgs.sqlite.bin}/bin/sqlite3 \
      "$TMPDIR/profile"
  check_lean ${../control/IetsMixedShardRun.lean} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/shard-mixed.sqlite3"
  touch "$out"
''
