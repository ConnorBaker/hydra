#!/usr/bin/env bash
# Run as an unprivileged user against a private, short TMPDIR.
set -euo pipefail
setup=${1:?pass the setup executable}
example=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:?}/setup.XXXXXXXX")
export PGHOST="$work" PGUSER=postgres PGDATABASE=postgres PGDATA="$work/db"
initdb --no-locale --encoding=UTF8 -A trust -U "$PGUSER" >"$work/init.log"
pg_ctl -l "$work/server.log" -o "-k $PGHOST -h ''" -w start
trap 'pg_ctl -m fast -w stop' EXIT
cd "$work"
for name in source ledger managed; do
  createdb "$name"
  printf '[%s]\nhost=%s\nuser=postgres\ndbname=%s\n' "$name" "$PGHOST" "$name" >>services.conf
done
printf '[alias]\nhost=%s\nuser=postgres\ndbname=managed\n' "$PGHOST" >>services.conf
jq --arg file "$work/services.conf" '(.source,.managed,.ledger).serviceFile=$file |
  .rule.authority="hydra-journal-v1:"+("a"*64)' "$example/setup.json" >plan
reject() {
  jq "$1" plan >changed
  if "$setup" changed >out 2>log; then exit 1; fi
  test ! -s out
  grep -F "$2" log
}
reject '.ledger.service="alias"' 'three distinct fresh'
for change in '.project="a/b"' '.rule.output="*"' '.rule.originStore="daemon"' \
              '.rule.placements[0].targetStore="daemon"' '.rule.storeDir="/alternative"'; do
  reject "$change" 'expected one named job'
done
"$setup" plan >pins
reject '.' 'three distinct fresh'
test "$(grep -c 'Hydra schemas present' log)" = 3
jq '.installation="b"*64' "$example/site.json" >site
jq -esf "$example/render.jq" plan pins site >roles
jq -e '.scheduler.controlledIntake and .scheduler.history == .worker.history and
  .scheduler.route == .host.route and .gateway.remote.managedWarmQueue.destination.ledger.service == "managed_ro"
  and .worker.claimant == "19"' roles
jq '.managedWarmQueue.evaluator = .managedWarmQueue.destination' pins >crossed
if jq -esf "$example/render.jq" plan crossed site; then exit 1; fi

# A later protected write fails. Earlier schemas stay visible and prevent retry.
createuser restricted
for name in second_source second_ledger second_managed; do
  createdb "$name"
  user=postgres
  if test "$name" = second_managed; then user=restricted; fi
  printf '[%s]\nhost=%s\nuser=%s\ndbname=%s\n' "$name" "$PGHOST" "$user" "$name" >>services.conf
done
partial='(.source,.ledger,.managed).service |= "second_"+.'
reject "$partial" 'Installation unconfirmed'
grep 'source "second_source": Hydra schemas present' log
grep 'ledger "second_ledger": Hydra schemas present' log
grep 'managed "second_managed": no Hydra schemas observed' log
reject "$partial" 'three distinct fresh'
