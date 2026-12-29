{
  lib,
  spec,
  endpoints,
  routing,
}:
let
  inherit (spec) slots lanes;
  inherit (routing) exact;
  evaluationPlacement = spec.evaluationPlacement or null;
  workerNames = spec.placementOrder;
  profiles = spec.laneOrder;
  profileKeys = map (lane: "lane-${lane}") profiles;
  evaluatorNames = map (slot: "eval-${slot}") routing.slots;
  evaluatorServices = map (slot: "journal_${slot}") routing.slots;
  controlDatabases =
    lib.concatMap (lane: [
      "source_${lane}"
      "ledger_${lane}"
    ]) profiles
    ++ [ "managed" ];
  fleetDatabases = controlDatabases ++ evaluatorServices;
  roleDatabases = {
    control = controlDatabases;
    worker = [ "managed" ];
  }
  // builtins.listToAttrs (
    lib.zipListsWith (name: db: lib.nameValuePair name [ db ]) evaluatorNames evaluatorServices
  );
  invocationRanges = map (lane: {
    authority = "lane-${lane}";
    inherit (lanes.${lane}) first last;
  }) profiles;
  claimants = map (slot: slot.claimant) workerPlacements;
  # The pinned worker is a single claimant with one execution at a time.
  # A staged expansion may reserve the resource names before admitting
  # the corresponding worker. A reserved name is not a placement.
  future = spec.reservedWorkerLimits or [ ];
  reserved = map (entry: entry.name) future;
  validName = id: builtins.isString id && builtins.match "[a-z][a-z0-9-]{0,50}[a-z0-9]" id != null;
  sortLimits = lib.sortOn (limit: limit.name);
  realizationLimits = sortLimits (
    future
    ++ map (name: {
      inherit name;
      maximum = 1;
    }) workerNames
  );
  workerPlacements = map (id: {
    inherit id;
    worker = id;
    inherit (slots.${id}) claimant operation;
    profile = "builder";
    targetStore = "local";
    demand = [
      {
        name = id;
        units = 1;
      }
    ];
  }) workerNames;
  # Canonical positive UInt64 strings. "019" must not alias claimant "19".
  validId =
    x:
    builtins.isString x
    && builtins.match "[1-9][0-9]{0,19}" x != null
    && (builtins.stringLength x < 20 || x <= "18446744073709551615");
  validIds = ids: lib.allUnique ids && lib.all validId ids;
  positive = lib.types.ints.positive.check;
  validLane =
    lane:
    let
      l = lanes.${lane};
    in
    positive l.first
    && positive l.last
    && l.first <= l.last
    && (routing.shared || (l.successor != lane && lanes ? ${l.successor}))
    && lib.all (
      other: lane == other || l.last < lanes.${other}.first || l.first > lanes.${other}.last
    ) profiles;
  laneLimits = lib.mapAttrs (
    _: lane:
    lane.evaluationLimits or [
      {
        name = "cpu";
        maximum = 1;
      }
    ]
  ) lanes;
  # Limits and charges are exact wire records. Nix integers already have the
  # signed 64-bit bound required by the PostgreSQL adapter.
  nonblank = value: builtins.isString value && lib.strings.trim value != "";
  validResources =
    quantity: entries:
    builtins.isList entries
    && lib.all (
      entry:
      exact [ "name" quantity ] entry
      && nonblank entry.name
      && lib.types.ints.unsigned.check entry.${quantity}
    ) entries
    && lib.allUnique (map (entry: entry.name) entries);
  inherit (evaluationPlacement) demand;
  validPlacement =
    exact [ "worker" "operation" "claimant" "demand" ] evaluationPlacement
    && nonblank evaluationPlacement.worker
    && validResources "units" demand
    && demand != [ ]
    && lib.all (charge: charge.units > 0) demand;
  # One attempt must fit every lane and the empty shared pool, not necessarily
  # at the same time as another lane. Extra capacity dimensions are allowed.
  validLimits =
    limits:
    validResources "maximum" limits
    && lib.all (
      charge: lib.any (limit: charge.name == limit.name && charge.units <= limit.maximum) limits
    ) demand;
  # Retain the existing positive lane limits. A pool can additionally carry
  # zero-capacity dimensions so long as no placement charges them.
  validLaneLimits = limits: validLimits limits && lib.all (limit: limit.maximum > 0) limits;
  budget = spec.evaluationGroupBudget or null;
  validBudget =
    builtins.isAttrs budget
    && exact [ "pool" "resourceLimits" ] (removeAttrs budget [ "maxPerLane" ])
    && nonblank budget.pool
    && ((budget.maxPerLane or null) == null || positive budget.maxPerLane)
    && validLimits budget.resourceLimits;
  # Numeric final labels must be canonical IPv4 addresses, not domains.
  # Check even a standby endpoint absent from both shared setup requests.
  validHost =
    host:
    let
      labels = lib.splitString "." host;
      octet = v: builtins.match "0|[1-9][0-9]{0,2}" v != null && lib.toIntBase10 v <= 255;
    in
    if builtins.match "[0-9]+|0[xX][0-9a-fA-F]*" (lib.last labels) != null then
      lib.length labels == 4 && lib.all octet labels
    else
      builtins.stringLength host <= 253
      && lib.all (
        label: builtins.match "[a-zA-Z0-9]([a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?" label != null
      ) labels;
  validEndpoint =
    e:
    exact [ "host" "port" ] e
    && builtins.isString e.host
    && validHost e.host
    && positive e.port
    && e.port <= 65535;
  validRoutes =
    ids: routes:
    exact ids routes
    && lib.all validEndpoint (builtins.attrValues routes)
    # Each route has exactly the two checked endpoint fields.
    && lib.allUnique (builtins.attrValues routes);
  validWarm = warm: lib.allUnique warm && lib.all (id: slots ? ${id}) warm;
in
assert lib.assertMsg (lib.all validLane profiles)
  "Invalid successor or overlapping invocation ranges";
assert lib.assertMsg (
  workerNames != [ ]
  && exact workerNames slots
  && lib.allUnique (workerNames ++ reserved)
  && lib.all validName (workerNames ++ reserved)
  && lib.all (
    limit:
    exact [ "maximum" "name" ] limit
    && builtins.elem limit.maximum [
      0
      1
    ]
  ) future
) "Invalid slot IDs or placement order";
assert lib.assertMsg validPlacement "Invalid evaluation placement or demand";
assert lib.assertMsg (validIds (
  [ evaluationPlacement.claimant ] ++ claimants
)) "Invalid or duplicate claimant";
assert lib.assertMsg (validIds (
  [ evaluationPlacement.operation ] ++ map (slot: slot.operation) workerPlacements
)) "Invalid or duplicate operation";
assert lib.assertMsg (lib.all validLaneLimits (
  builtins.attrValues laneLimits
)) "Invalid evaluation limits or demand";
assert lib.assertMsg (
  !(spec ? evaluationGroupBudget) || validBudget
) "Invalid evaluation group budget or insufficient capacity";
assert lib.assertMsg (
  validRoutes routing.slots endpoints.evaluators
  && validRoutes workerNames endpoints.workers
  && validEndpoint endpoints.planner
) "Missing, duplicate or invalid fleet route";
{
  inherit
    workerNames
    profiles
    profileKeys
    evaluatorNames
    evaluatorServices
    fleetDatabases
    roleDatabases
    invocationRanges
    claimants
    realizationLimits
    workerPlacements
    validWarm
    slots
    ;
  # Native setup sorts limits before writing the binding and the receipt.
  evaluationLimits = lib.mapAttrs (_: sortLimits) laneLimits;
}
