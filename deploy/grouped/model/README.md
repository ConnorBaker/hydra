# Grouped PostgreSQL application configuration

Import the **directory** `hydra.lib.groupedPostgres`. It is a pure Nix library,
not an installer or a cloud inventory. The same input renders service JSON for
hosts and containers, including on an offline host with only this directory and
the pinned Nixpkgs `lib`. No jobs, service credentials, binaries or provider
lookups are included. The optional `exampleSpec` is a data-only two-lane policy. Use
`fleet.validCacheSelector` before persisting external staging addresses. Keep the directory intact when packaging it.

```nix
let
  model = import hydra.lib.groupedPostgres;
  physical = model.journalSlots { inherit lib spec sharedEvaluation; };
  fleet = model.mkFleet {
    inherit lib spec endpoints serviceFile sharedEvaluation elastic scalerElection;
  };
  record = fleet.installation { inherit saved live sources bindings; };
  receipts = lib.genAttrs fleet.profiles (lane: record."receipt_${lane}");
in builtins.deepSeq record (fleet.fleetConfigs {
  inherit receipts sources;
  inherit (record) authorities;
})
```

`physical` lets inventory build `endpoints.evaluators` before `mkFleet`.
`builtins.functionArgs` on each attribute-set function gives the accepted
arguments (`true` means optional). Only the names exported by
[default.nix](default.nix) are entry points. `check.nix` is a direct boolean
check: `import ./check.nix { inherit lib; }` evaluates to `true`.

## Inventory and ordered identity

- `spec` contains `project`, `selection` (attribute path `name` and `output`),
  `laneOrder = [ "a" "b" ]`, `lanes`, `evaluationPlacement`, `placementOrder`
  and `slots`. Each lane has disjoint positive inclusive `first`/`last`
  invocation bounds, its peer `successor` for paired routing, and optional
  `evaluationLimits` (default one `cpu`). Limits are `{ name, maximum }`
  records. An optional `evaluationGroupBudget` binds `pool`, `resourceLimits`
  and optional positive `maxPerLane`. Each evaluation charge must fit each
  lane and any shared budget. `evaluationPlacement` contains `worker`,
  `claimant`, `operation` and nonempty `demand` (`{ name, units }` records).
- `slots` maps each worker ID in `placementOrder` to its `claimant` and
  `operation`. Each namespace uses unique canonical positive decimal UInt64
  **strings**, including the evaluator. Order is placement preference, not
  lexical or numeric order. Each worker charges one unit of its own resource.
  Optional `reservedWorkerLimits` reserve names at capacity zero or one, not
  routes. `fleet.workerPlacements`, `claimants` and routes retain caller order;
  `realizationLimits` and lane `evaluationLimits` are sorted by resource name.
- `spec.workerSystems` is the ordered, nonempty, duplicate-free list of
  Nixpkgs system names provisioned on **every** worker. Default:
  `[ "x86_64-linux" ]`. Set e.g. `[ "aarch64-linux" ]` explicitly; this does
  not install emulators or prove the host can build those derivations. Both
  `workerBase` and `workerConfig` use this list for `builder`. Nondefault
  systems enter the installation fingerprint; an omitted or explicitly
  default list preserves the original fingerprint and service JSON.
- `endpoints` contains `planner`, `evaluators` keyed by physical journal slot,
  and `workers` keyed by worker ID. Each endpoint is exactly `{ host, port }`.
  `serviceFile` is the absolute **runtime path** to the role's libpq profile.
  `elastic` sets cold reservation. `scalerElection` defaults to `elastic`;
  fixed elected hosts can use `hostGroupConfig` with explicit drain requests
  and reopening disabled by default. `validWarm` checks membership and
  uniqueness, not platform availability.
- Paired routing (default `sharedEvaluation = false`) starts each lane on its
  own journal. `true` means `shared-v1`: both start on `a` and recover on `b`.
  `fleet.primaryJournal` maps a lane to its primary physical slot. The two
  ordered physical authorities must remain distinct. Sharing a listener does
  not merge registration origins, ledgers or allocations. Shared rendering
  can describe extra sources after `a`, `b`; **installation is two-lane only**.

## Installation and replay boundary

`bootstrapConfig { inherit sources; }` gives both journal configurations and
setup templates, not receipts. `sources` maps each lane to `source` and
optional ordered `evaluationArgs`. `evaluatorConfig` can pin a prelaunch
`authority`; executable defaults are `/bin/psql` and `/bin/iets`. Resolve
`setup` with the observed primary `authority` and `lane`; only `a` omits
`firstReceipt`. The second setup attaches to the seven group fields from the
verified first receipt. Never supply invented histories.

`firstSetup { inherit live sources bindings boot; }` is only a gate before
attachment: require **true**, not merely successful evaluation. `boot` must
contain only `authorities` and `receipt_a`, and the observation of `b` only
its journal. `installation` requires exactly one of `boot` (both receipts) or
`saved` (original version 1 record). It checks both lanes against independently
obtained [fleet observations](../../postgres/README.md), including registration-v2
policy, histories, resource and election bindings, allocations, endpoints and
ordered authorities. Pass independently pinned `sources` and `bindings`
(including cache identity, trust, deployment endpoints and input identities),
not values copied from an untrusted record. Force the result before using any
role projection. `installationFingerprint` is a compatibility check on selected
fields, **not** a signature or a substitute for full validation.

The caller owns exclusive writer access, coherent observations, protected
records and independent progress witnesses. An offline check against a trusted
snapshot cannot establish current database state. Missing evidence, a pending
writer or a mismatch is not permission to repeat setup, rebind or migrate.
A platform's outer file version and extra witnesses still apply. Preserve
`model.rosterPlan` lane and step order, flags and field omissions when invoking
the native roster writers. Config generation does not perform those writes.

## Runtime projections and trust

`fleetConfigs` renders the gateway, shared and per-lane schedules and each
reconciler. `poolConfig` selects the shared managed pool from a checked
receipt. `(fleet.postgres caPath).roleServiceConf` restricts service rows to
`control`, `worker`, `eval-a` or `eval-b`; `pgServiceConf` is the lower-level
multi-database renderer. Use role-specific logins, `verify-full`, and separate
operator evidence. Never put a populated password file or private key in a
Nix derivation, store path, public values or installation record.

Pass the same publication policy to `workerConfig` and `recoveryConfig`:

- With `cacheUrl = null` (default), `cacheBucket` and `region` select a private
  S3 cache; optional `cacheEndpoint` is a bare HTTP(S) origin, `compression`
  is a native S3 setting. Supply separate ambient writer/reader permissions.
- With e.g. `cacheUrl = "https://cache.example.org/nix"`, both use that exact
  Nix binary-cache URL. Required `cacheBucket` and `region` parameters are
  inventory metadata only in this mode; pass `null` for both if not applicable.
  Do not set `cacheEndpoint` or `compression`. Use DNS, IPv4 or bracketed IPv6,
  optional port 1–65535 and simple paths (`A-Z a-z 0-9 . _ ~ + - /`). No
  userinfo, control characters, escapes, dot segments, doubled separators,
  queries or fragments. Use HTTPS on untrusted networks. The operator must
  provision the cache, verify the endpoint and protect upload permissions.

Only the worker gets `signingKeyPath`; the receiver gets `trustedPublicKey`,
`receiver` and a recovery directory. Read-only `advertisedDerivationCaches`
are keyed by `builder` and allow the same HTTP(S) forms or absolute `file:///`
paths. Supply authentication separately. `importAdvertisedSignatures` defaults
on for nonempty staging and cannot be enabled without a cache. Keep staging
trust distinct from artifact signing. Rendering does not establish signature
acceptance, durability, retention, settlement or physical quiescence.
