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
reject '.issue={installation:"short",holder:("d"*64)}' 'invalid initial controller identity'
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
jq '.builderService = "scheduled-builder.hydra.svc.cluster.local."' site >dns-site
jq -esf "$example/render.jq" plan pins dns-site >dns-roles
jq -e --slurpfile baseline roles --slurpfile site dns-site '
  . == ($baseline[0] | (.scheduler.route.host, .host.route.host) = $site[0].builderService)
' dns-roles
for name in 'scheduled-builder..hydra' 'hydra.0x' '127.1' 'https://builder' 'builder:20070'; do
  jq --arg name "$name" '.builderService = $name' site >invalid-site
  if jq -esf "$example/render.jq" plan pins invalid-site; then exit 1; fi
done
jq '.reserveWhileCold=true' plan >cold_plan
jq '.reserveWhileCold=true' pins >cold_pins
if jq -esf "$example/render.jq" cold_plan pins site; then exit 1; fi
if jq -esf "$example/render.jq" plan cold_pins site; then exit 1; fi
if jq -esf "$example/render.jq" cold_plan cold_pins site; then exit 1; fi
jq '.managedWarmQueue.evaluator = .managedWarmQueue.destination' pins >crossed
if jq -esf "$example/render.jq" plan crossed site; then exit 1; fi

# A different fresh set issues a term solely to the scheduler and host.
for name in leased_source leased_ledger leased_managed; do
  createdb "$name"
  printf '[%s]\nhost=%s\nuser=postgres\ndbname=%s\n' "$name" "$PGHOST" "$name" >>services.conf
done
jq '(.source,.ledger,.managed).service |= "leased_"+. | .host="retained-evaluator.hydra.svc" |
  .issue={installation:("b"*64),holder:("d"*64)}' plan >leased
"$setup" leased >issued
jq -esf "$example/render.jq" leased issued site >initial
jq -e '.reconciler.host == "retained-evaluator.hydra.svc" and
       .gateway.remote.evaluator.host == .reconciler.host and
       .host.controllerTerm == .scheduler.controllerTerm and .host.controllerTerm.number == "0"
       and ([.. | objects | .controllerTerm? // empty] | length == 2)' initial
jq '.controllerTerm + {number:"9007199254740993", holder:("e"*64)}' issued >receipt
successor() {
  jq --slurpfile receipt "$1" -esf "$example/render.jq" leased issued site
}
successor receipt >changed
jq -e '.host.controllerTerm == .scheduler.controllerTerm and .host.controllerTerm.number == "9007199254740993"
       and .host.controllerTerm.holder == ("e"*64)' changed
for change in '.installation=("e"*64)' '.claimant="20"' '.number="0"' '.number=1' '.number="1\n"' '.history=("0"*32)'; do
  jq "$change" receipt >invalid
  if successor invalid; then exit 1; fi
done
if successor /dev/null; then exit 1; fi
cat receipt receipt >twice
if successor twice; then exit 1; fi
jq '.installation="f"*64' site >wrong
if jq -esf "$example/render.jq" leased issued wrong; then exit 1; fi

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
