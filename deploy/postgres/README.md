# PostgreSQL fleet observer

The `hydra.lib.fleetObserver` flake output is this directory, including its SQL files. Keep the files together for relative includes.

## Read a binding before granting an observer

`fleet-inspect.sql` is a separate **read-only** entry point for the application
login that already owns or consumes one service. It neither provisions a schema
nor needs the other databases, a running listener or a new privilege. Run it
with a fresh psql process and the **proposed** private service file, not a DBA
login or an observer fallback. Require the service section and its pinned route,
credentials and TLS policy in that file. Do not inherit ambient libpq options or
fall back to system services. Set `fleet_database` and `fleet_login` from the
expected deployment, not by querying the connection. For example:

```sh
env -i PATH="$PATH" PGCONNECT_TIMEOUT=5 PGSYSCONFDIR=/dev/null PGPASSFILE=/dev/null \
  PGSERVICEFILE=/run/hydra/controller.conf \
  psql -XqAtw -d service=ledger_a -v fleet_database=ledger_a -v fleet_login=hydra_control \
    -v fleet_kind=ledger -v fleet_check=unused -f deploy/postgres/fleet-inspect.sql
```

Require success **and** one JSON object. The script owns a primary-only,
repeatable-read, read-only transaction (do not wrap in `-1`). It rejects row
filters, wrong databases or logins and missing or ambiguous bindings. Each statement
has a ten-second timeout; bound the whole process separately. Use dedicated,
trusted Hydra databases and exclude concurrent administration. Neither this
read nor a set of such reads locks the fleet against a subsequent change.

| `fleet_check` | Required observation |
| --- | --- |
| `fresh` | No `hydra_` schema, even an empty one. Returns `{"fresh":true}`; there is no binding or database kind to verify yet. |
| `binding` | The `installation` fields for `source`, `ledger`, `managed` or `journal`, without `kind`, `db`, `oid`, `sysId` or **ledger** `scope`. Independent of roster state. |
| `unused` | Same binding, but no source runs, ledger or managed requests, or journal attempts, respectively. Ledgers and managed databases must also lack proposal enrollments and calls; managed databases must lack child bindings and shared evaluation grant history (including inactive rows). The three optional group budget tables must be all present and permanent, or all absent. Ledgers must be `unrostered`. |
| `unrostered` | Ledger binding with none of the six successor, veto and cursor tables present. |
| `roster` | Ledger binding plus current roster `scope` (not its moving cursor). Requires all six permanent tables and exactly one matching trigger cursor. |

The six tables are `report_successors`, `predecessor_retirements`,
`takeover_vetoes`, `successor_selection`, `successor_delivery` and
`trigger_cursor`. A partial restore, veto-only installation or older five-table
roster satisfies neither roster predicate. `binding` remains available. Upgrade
old rosters before checking `roster`: for pooled lanes follow the offline
`--upgrade-group-budget` procedure in the [evaluator manual](../../docs/manual/HydraDocs/Deployment/Evaluators.lean);
for unpooled successor rosters use `--install-predecessor-retirements`.
Neither step is performed by this reader. Expansion can replace the scope.

Compare results with independently retained expectations, including both
physical journals, their targets and the allowed epoch. `unused` does not
prove no operation is in flight. `roster` is not an installation receipt or
verification of every constraint. Neither authorizes replay. After provisioning,
use the restricted observer below for audits, not the application login.

## Provision the restricted observer

Provision **after** installing both grouped lanes and their successor rosters,
as the trusted schema owner in each dedicated database. Use a different,
pre-existing login for observation. Arrange CONNECT separately. For example:

```sh
psql -X -1 -v ON_ERROR_STOP=1 -d ledger_a \
  -v fleet_kind=ledger -v fleet_observer=hydra_observer \
  -f deploy/postgres/fleet-observer.sql
```

Select `source`, `ledger` or `journal` for **each** lane, `managed` for the
shared worker database. No database names are assumed. The script neither
creates roles nor reconnects. Installation is one-shot: an existing observer
schema is an error, not permission to replace a witness. The installation
must be serialized against role, schema and privilege changes. Keep the
reader free of memberships and access to private application schemas. Do
not use the installer login for observation.

For a two-lane deployment,
configure seven sections in a protected, absolute libpq service file:
`source_a`, `ledger_a`, `journal_a`, `source_b`, `ledger_b`, `journal_b`
and `managed`. Each points at its own primary database using the observer
login. Keep both journals even when both lanes use one primary evaluator.

```sh
hydra-managed-warm-setup-postgres --inspect-fleet /run/hydra/observer.conf
```

Check the exit status **before** using stdout. The result is a JSON object
keyed by those service names. Each value is the `snapshot` view: one local
statement returning `installation`, `progress`, `balances` and `delivery`.
The command rejects aliases, wrong database kinds, source/ledger lineage
mismatches and repeated journal authorities. It cannot identify the intended
site if both lanes are swapped together. Compare the result with the original
receipts, the independent expected journal targets, and a saved progress floor.
It never invokes setup, replays a trigger, retires an assignment or releases a
hold. A refusal must not select a more privileged fallback. Each operational
read uses a ten-second PostgreSQL statement timeout; callers must separately
bound the whole operation. Retained history increases response size and cost.

Read `SELECT evidence FROM hydra_fleet_observer.installation` (likewise
`progress` and `balances`) in a read-only transaction. Require exactly one
non-null JSON object per view. A missing row or a query failure is **not**
evidence of freshness or release. Use one REPEATABLE READ transaction for
a coherent local observation; these views do not produce a cross-database
snapshot.

- `installation`: flat `{kind, db, oid, sysId, ...}`. `oid` is a number and
  `sysId` is a decimal string. Source adds `evaluationOrigin`,
  `realizationOrigin`, `ledgerHistory`, `allocation`, `first`, `last`.
  Ledger adds `lineage`, `pool`, `binding`, `policy`, `scope` (exact hex
  trigger roster, not the moving cursor). Managed adds the same three
  origins/history and pool fields plus `fleetHistory`, `fleetBinding`,
  `wireHistory`, `scope`, `scalerElection`, `workers`, `claimants`, `history`,
  `activation`. Journal adds `authority`, `target`, `epoch`. Check both
  journal identities independently, even for shared evaluation routing.
- `progress`: `{facts: [digest, ...], directory: {identity: [revision, digest]}}`.
  Digests are lowercase hexadecimal SHA-256. Compare the saved set of facts
  by inclusion, not count. Every old directory identity must remain with
  either the same pair or a strictly larger revision (arbitrary precision
  decimal string); withdrawal is a new revision. Only managed has routes.
- `balances`: `{unfinished, held, unpaired}` on ledger and managed; `{}`
  elsewhere. Require all three counts to be zero, separately from checking
  progress and delivery. These are not a proof of physical quiescence.

- `delivery`: format `7`, `invalid` (number of unsuccessful or unverifiable
  rows) and `tokens`. Each token is `[invocation, enrollment, selection,
  pages, extra]`. The first four fields are SHA-256 commitments (or null when
  not applicable), not decoded IDs. Match the source and ledger invocation
  and enrollment, the ledger and managed selection, and the ledger and
  journal pages. Check multiplicities: never discard duplicates. Source
  extras bind the registered trigger; journal extras identify attempt,
  seal, frontier and prefix. Transferred ledger extras bind the trigger,
  predecessor retirement mode, retained prefix and retirement witness.
  Require the corresponding retirement fact and both journal observations.
  Use the actual winning assignment and independent recovery of the signed
  output, not a slot count or a cached result, to check publication.

Delivery checks target one selected job with one input-addressed output, local
stores, a generation-zero request, and either direct delivery or the grouped
one-page prefix followed by a one-page successor selection. The managed view
checks each assignment’s own cited profile and canonical demand. A replan can
change both, but not the selected work. Only the winner binds the native V2
result. These are narrower conditions than generic Hydra success. Cancellations,
unfinished work, unsupported shapes and incomplete facts are not successful
settlement. An empty fleet cannot prove that an expected run existed. The
observer does not make the cross-service comparisons or know your expected
trigger list. Wait for a stable recovery window and validate the whole cut
against the independent records before acting.

## Trust and retention

This contract targets PostgreSQL 18 and the grouped schema, not arbitrary
user objects. The installer must own (or inherit ownership of) the Hydra
schemas and be able to read `pg_control_system()`. If the reader cannot read
that function, the installer embeds the observed `sysId` in a private view;
it never grants function privileges. In that case the ID identifies the
**provisioning** cluster: do not copy observer DDL in a logical restore and
rely on it to detect a different cluster. Where the reader already has
function access, the ID is live. The database name and OID are always live.
Validate against independently saved pins; these observations cannot
distinguish physical clones with identical histories.

The public contract is the four named views only. Underscored views are
private implementation details. The reader receives neither writes nor
SELECT on source tables (including the proposal and report payloads).
An unexpected extra cursor, missing singleton or mismatched local pins
suppresses the entire snapshot. This does not validate the contents of
every provisioned binding; the consumer must match them against its trusted
installation. Protect that record and the latest progress floor outside the
databases. Digests bind the original named scope from enrollment and include proposal preparations and receipts independently,
so settlement cannot erase the original witness. The views witness retained
facts, not an arbitrary point-in-time rollback between checkpoints.

A focused contract test uses a disposable Unix-socket-only cluster with a
minimal schema, including broken grant pairs that foreign keys normally
exclude. From the root, with PostgreSQL 18 tools and Python on PATH:

```sh
python3 lean-tests/control/FleetObserver.py deploy/postgres/fleet-observer.sql
```
