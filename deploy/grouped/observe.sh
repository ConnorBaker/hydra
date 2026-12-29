# Map installation phases to Hydra's public per-service reads. A successful
# local read is neither a cross-database snapshot nor a writer receipt.
set -euo pipefail
export PGOPTIONS='-c default_transaction_read_only=on -c statement_timeout=10000'
export PGCONNECT_TIMEOUT=10
export PGSYSCONFDIR=/dev/null PGPASSFILE=/dev/null

inspect() {
  local row login=hydra_control
  if [[ $1 == journal_* ]]; then login=hydra_eval_${1#journal_}; fi
  row=$(psql -XqAtw -v ON_ERROR_STOP=1 -d "service=$1" -v "fleet_database=$1" \
    -v "fleet_login=$login" -v "fleet_kind=${1%%_*}" -v "fleet_check=$2" -f "$FLEET_INSPECT") || return 1
  jq -ces 'if length == 1 and (.[0] | type == "object" and length > 0) then .[0] else error("Expected one Hydra binding") end' <<< "$row"
}
fresh() {
  for svc in "$@"; do
    inspect "$svc" fresh | jq -e '. == {fresh:true}' >/dev/null
  done
}

phase=${1:-live}
check=unused
case $phase in
  fresh) fresh managed source_a source_b ledger_a ledger_b journal_a journal_b; exit 0 ;;
  roster)
    a=$(inspect ledger_a roster)
    b=$(inspect ledger_b roster)
    # Keep the original ordered witness bytes, independent of cursor position.
    jq -cen --argjson a "$a" --argjson b "$b" '
      [{lane:"a",scope:$a.scope},{lane:"b",scope:$b.scope}] |
      select(all(.[]; .scope | test("^([0-9a-f]{2})+$")))'
    exit 0 ;;
  journal-a) fresh managed source_a source_b ledger_a ledger_b journal_b ;;
  journal-b) fresh managed source_a source_b ledger_a ledger_b ;;
  setup-a) fresh source_b ledger_b ;;
  setup-b) ;;
  live) check=binding ;;
  *) echo 'Unknown fleet observation phase' >&2; exit 2 ;;
esac

# Always observe physical journals, even when A serves both jobsets.
lanes='{}'
for lane in a b; do
  journal=$(inspect "journal_$lane" "$check")
  lanes=$(jq -c --arg k "$lane" --argjson j "$journal" '.[$k] = {journal:$j}' <<< "$lanes")
  if [[ $phase == journal-a ]]; then break; fi
done
if [[ $phase == journal-* ]]; then
  jq -cn --argjson lanes "$lanes" '{lanes:$lanes}'
  exit 0
fi
managed=$(inspect managed "$check")
for lane in a b; do
  source=$(inspect "source_$lane" "$check")
  ledger=$(inspect "ledger_$lane" "$check")
  lanes=$(jq -c --arg k "$lane" --argjson s "$source" --argjson l "$ledger" \
    '.[$k] += {source:$s, ledger:$l}' <<< "$lanes")
  if [[ $phase == setup-a ]]; then break; fi
done
jq -cn --argjson managed "$managed" --argjson lanes "$lanes" '{managed:$managed,lanes:$lanes}'
