# Common Hydra wire configuration. No platform-specific inventory or actuator.
{
  lib,
  spec,
  elastic,
  sharedEvaluation ? false,
  # Persistent hosts can still have competing lifecycle controllers.
  scalerElection ? elastic,
  endpoints,
  serviceFile,
}:
let
  routing = import ./evaluation.nix { inherit lib spec sharedEvaluation; };
  topology = import ./topology.nix {
    inherit
      lib
      spec
      endpoints
      routing
      ;
  };
  inherit (topology)
    profiles
    claimants
    realizationLimits
    workerPlacements
    ;
  inherit (spec) project selection;
  inherit (routing) validAuthorities exact;
  # Provisioned capabilities, never inferred from the evaluator's own system.
  defaultSystems = [ "x86_64-linux" ];
  workerSystems = spec.workerSystems or defaultSystems;
  # Leave the historic fingerprint preimage exactly intact for the default.
  systemsBinding = lib.optionalAttrs (workerSystems != defaultSystems) { inherit workerSystems; };
  inherit (import ./cache.nix { inherit lib; }) cachePolicy validCacheSelector;
  firstLane = builtins.head profiles;
  primaryEndpoint = lane: endpoints.evaluators.${routing.primary lane};
  pgTarget = service: { inherit service serviceFile; };
  # One ordered allocation is used at setup and checked at dispatch.
  laneTargets = lane: {
    source = pgTarget "source_${lane}";
    ledger = pgTarget "ledger_${lane}";
    invocationRange = {
      owner = "lane-${lane}";
      ranges = topology.invocationRanges;
    };
  };
  mode = {
    groupedManaged = true;
    reserveWhileCold = elastic;
  };
  # Routes describe where a slot can be reached, not authorization to add
  # slots. Even direct callers must use the ordered, provisioned placements.
  matchesRoster =
    q: q.rule.placements == workerPlacements && q.destination.resourceLimits == realizationLimits;
  group = q: { inherit (q) wireHistory scope destination; };
  # Both controllers address the same claimant at the same endpoint, in
  # placement order. Only timeouts and explicit drain requests differ.
  workerRoutes =
    timeoutMs: extra:
    map (
      slot:
      endpoints.workers.${slot.id}
      // {
        inherit (slot) claimant;
        inherit timeoutMs;
      }
      // extra slot.id
    ) workerPlacements;
  # Image defaults. Host-based callers pass their packaged executable paths.
  defaultPsql = "/bin/psql";
  defaultIets = "/bin/iets";
  evaluatorConfig =
    {
      journalService,
      sources,
      psql ? defaultPsql,
      iets ? defaultIets,
      authority ? null,
      epoch ? 0,
    }:
    assert lib.assertMsg (exact profiles sources) "Unexpected evaluator profiles";
    {
      postgresJournal = {
        service = journalService;
        inherit serviceFile epoch;
      };
      inherit psql iets;
      profiles = map (lane: sources.${lane} // { key = "lane-${lane}"; }) profiles;
    }
    // lib.optionalAttrs (authority != null) { prelaunchAuthority = authority; };

  # The operator renders the template and then resolves these seven fields
  # from the independently checked A receipt before invoking the B writer.
  groupFields = [
    "wireHistory"
    "scope"
  ];
  destinationFields = [
    "evaluationOrigin"
    "realizationOrigin"
    "ledgerHistory"
    "pool"
    "resourceLimits"
  ];
  attachPaths =
    lib.genAttrs groupFields (k: [
      "managedWarmQueue"
      k
    ])
    // lib.genAttrs destinationFields (k: [
      "managedWarmQueue"
      "destination"
      k
    ]);
  # Real setup and bootstrap templates differ only in the authority and
  # whether these seven references have been resolved against receipt A.
  setupFor =
    lane: authority: attachment:
    mode
    // laneTargets lane
    // primaryEndpoint lane
    // {
      managed = pgTarget "managed";
      inherit project scalerElection;
      jobset = lane;
      inherit (spec) evaluationPlacement;
      rule = selection // {
        inherit authority;
        profile = "lane-${lane}";
        originStore = "local";
        storeDir = "/nix/store";
        placements = workerPlacements;
      };
    }
    // lib.optionalAttrs (spec ? evaluationGroupBudget) {
      # The native receipt echoes this policy (including limit order) and
      # encodes the absent fairness cap as null.
      evaluationGroupBudget = {
        maxPerLane = null;
      }
      // spec.evaluationGroupBudget;
    }
    // lib.optionalAttrs (spec.lanes.${lane} ? evaluationLimits) {
      evaluationResourceLimits = topology.evaluationLimits.${lane};
    }
    // (
      if lane == firstLane then
        { realizationResourceLimits = realizationLimits; }
      else
        { existingManaged = attachment; }
    );
  setup =
    {
      lane,
      authority,
      firstReceipt ? null,
    }:
    let
      first = lane == firstLane;
      endpoint = primaryEndpoint lane;
    in
    assert lib.assertMsg (
      builtins.elem lane profiles && first == (firstReceipt == null)
    ) "Only lane a starts the group; other configured lanes must attach";
    # Bootstrap templates have no authority until both journals exist.
    assert lib.assertMsg (
      !sharedEvaluation
      || first
      || authority == null
      || (
        authority == firstReceipt.managedWarmQueue.rule.authority
        && endpoint == { inherit (firstReceipt) host port; }
      )
    ) "Attachment would split the shared evaluator";
    setupFor lane authority (lib.mapAttrs (_: path: lib.getAttrFromPath path firstReceipt) attachPaths);
  bootstrapConfig =
    {
      sources,
      psql ? defaultPsql,
      iets ? defaultIets,
    }:
    routing.binding
    // lib.genAttrs' routing.slots (
      slot:
      lib.nameValuePair "eval_${slot}" (evaluatorConfig {
        journalService = "journal_${slot}";
        inherit sources psql iets;
      })
    )
    // lib.genAttrs' profiles (
      lane: lib.nameValuePair "setup_${lane}" (setupFor lane null attachPaths)
    );

  fleetConfigs =
    {
      receipts,
      authorities ? null,
      sources,
      psql ? defaultPsql,
      iets ? defaultIets,
      readinessBudgetMs ? 1000,
      intervalMs ? 1000,
    }:
    let
      queue = lane: receipts.${lane}.managedWarmQueue;
      successor =
        lane:
        let
          peer = routing.successors.${lane};
        in
        endpoints.evaluators.${peer}
        // {
          # In shared mode neither jobset receipt names the fallback. Never
          # infer it from another jobset or accept the primary as its own peer.
          authority = if sharedEvaluation then builtins.elemAt authorities 1 else (queue peer).rule.authority;
          maxConcurrent = 2;
        };
      member = lane: {
        inherit project;
        jobset = lane;
      };
      gwMember =
        lane:
        mode
        // member lane
        // {
          managedSuccessor = successor lane;
          remote = {
            registry = {
              backend = "postgres";
              executable = psql;
              postgres = (laneTargets lane).source;
            };
            managedWarmQueue = queue lane;
            evaluator = primaryEndpoint lane // {
              inherit iets;
              authority = (queue lane).rule.authority;
            };
            profiles = [ (member lane // { profile = "lane-${lane}"; }) ];
          };
        };
      schedule = {
        routes = workerRoutes 30000 (_: { });
        admissionBatch = 4;
        realizationBatch = 8;
        interval = intervalMs;
      };
    in
    assert lib.assertMsg (
      lib.types.ints.u32.check intervalMs && intervalMs > 0
    ) "intervalMs must be a positive UInt32";
    assert lib.assertMsg (lib.types.ints.positive.check readinessBudgetMs)
      "readinessBudgetMs must be a positive integer";
    assert lib.assertMsg (
      exact profiles receipts && exact profiles sources
    ) "Unexpected fleet profiles";
    assert lib.assertMsg (
      if sharedEvaluation then
        let
          histories = map (lane: (queue lane).evaluator) profiles ++ [
            (queue firstLane).destination
          ];
        in
        # A shared journal does not imply a shared ledger or registration origin.
        validAuthorities authorities
        && lib.allUnique (map (h: h.ledgerHistory) histories)
        && lib.allUnique (
          lib.concatMap (h: [
            h.evaluationOrigin
            h.realizationOrigin
          ]) histories
        )
        && lib.all (
          lane:
          let
            q = queue lane;
            targets = laneTargets lane;
          in
          {
            inherit (receipts.${lane}) host port;
          } == primaryEndpoint lane
          && q.rule.authority == builtins.head authorities
          && q.rule.profile == "lane-${lane}"
          && q.evaluator.invocationRange == targets.invocationRange
          && q.evaluator.registry == targets.source
          && q.evaluator.ledger == targets.ledger
        ) profiles
      else
        lib.all (
          lane: (queue lane).rule.authority != (queue routing.successors.${lane}).rule.authority
        ) profiles
    ) "Invalid evaluator journal, profile or invocation allocation";
    assert lib.assertMsg (lib.all (
      lane:
      let
        r = receipts.${lane};
        q = queue lane;
      in
      r.project == project && r.jobset == lane && matchesRoster q && group q == group (queue firstLane)
    ) profiles) "Receipts do not match the requested placements or shared execution group";
    {
      "gateway.json" = {
        jobsets = map (lane: {
          inherit project;
          name = lane;
          inherit (sources.${lane}) source;
          evaluationArgs = sources.${lane}.evaluationArgs or [ ];
          selections = [ selection ];
        }) profiles;
        remote = {
          managedWarmQueues = map gwMember profiles;
          inherit readinessBudgetMs;
        };
      };
      "shared-schedule.json" =
        schedule
        // mode
        // {
          lanes = map (lane: member lane // { managedWarmQueue = queue lane; }) profiles;
          remotePlanner = endpoints.planner // {
            timeoutMs = 10000;
          };
        };
    }
    // lib.mergeAttrsList (
      map (lane: {
        "lane-${lane}-schedule.json" = receipts.${lane} // schedule;
        "reconcile-${lane}.json" =
          receipts.${lane}
          // primaryEndpoint lane
          // {
            managedSuccessor = successor lane;
            trustDirectSuccess = true;
            managedSuccessorPolicy = {
              repair = true;
              autoSelect = true;
              autoSettle = false;
            };
          };
      }) profiles
    );

  poolConfig =
    receipt:
    let
      q = receipt.managedWarmQueue;
    in
    assert lib.assertMsg (matchesRoster q) "Worker roster does not match the managed pool";
    {
      postgres = pgTarget "managed";
      history = q.destination.ledgerHistory;
      inherit (q) wireHistory scope;
      inherit (q.destination) pool resourceLimits;
    };
  hostGroupConfig =
    {
      receipt,
      drain ? [ ],
      # Off by default: reopening a known invocation must be a deliberate
      # release of a drain, with the same policy on every controller.
      allowReopen ? false,
      quietMs ? 2000,
    }:
    assert lib.assertMsg (
      !elastic
      && scalerElection
      && (receipt.groupedManaged or false)
      && (receipt.scalerElection or false)
      && !(receipt.reserveWhileCold or false)
    ) "Host reconciliation requires a fixed, elected fleet";
    assert lib.assertMsg (topology.validWarm drain) "Unknown or duplicate drain target";
    assert builtins.isBool allowReopen && lib.types.ints.positive.check quietMs;
    poolConfig receipt
    // {
      inherit claimants quietMs allowReopen;
      allowDrain = true;
      members = workerRoutes 3000 (id: {
        drainRequested = builtins.elem id drain;
      });
    };
  # Common runtime identity, independent of publication and staging settings.
  workerBase =
    {
      receipt,
      claimant,
      directory,
      host ? "0.0.0.0",
      port,
    }:
    assert lib.assertMsg (builtins.elem claimant claimants) "Unknown realization claimant";
    poolConfig receipt
    // {
      inherit
        claimants
        claimant
        host
        port
        directory
        ;
      launchScopes = [
        {
          key = "builder";
          systems = workerSystems;
        }
      ];
    };
  hasAdvertisedCaches = caches: caches != null && caches != { };
  workerConfig =
    args@{
      receipt,
      claimant,
      directory,
      host ? "0.0.0.0",
      port,
      cacheBucket,
      region,
      signingKeyPath,
      advertisedDerivationCaches ? null,
      # Grouped workers default to importing signatures for advertised inputs.
      importAdvertisedSignatures ? hasAdvertisedCaches advertisedDerivationCaches,
      cacheUrl ? null,
      cacheEndpoint ? null,
      compression ? null,
    }:
    let
      base = workerBase (builtins.intersectAttrs (builtins.functionArgs workerBase) args);
      policy = cachePolicy args;
      validCache =
        name: url: lib.any (scope: scope.key == name) base.launchScopes && validCacheSelector url;
    in
    assert lib.assertMsg (
      advertisedDerivationCaches == null
      || (
        builtins.isAttrs advertisedDerivationCaches
        && lib.all lib.id (lib.mapAttrsToList validCache advertisedDerivationCaches)
      )
    ) "Expected advertisedDerivationCaches keyed by launch scope with valid binary cache selectors";
    assert lib.assertMsg (builtins.isBool importAdvertisedSignatures)
      "importAdvertisedSignatures must be a boolean";
    assert lib.assertMsg (
      importAdvertisedSignatures -> hasAdvertisedCaches advertisedDerivationCaches
    ) "importAdvertisedSignatures requires at least one advertisedDerivationCaches entry";
    builtins.seq policy base
    // {
      publicationCache = policy // {
        signingKey = signingKeyPath;
      };
    }
    // lib.optionalAttrs (hasAdvertisedCaches advertisedDerivationCaches) {
      inherit advertisedDerivationCaches importAdvertisedSignatures;
    };
  recoveryConfig =
    args@{
      receipt,
      cacheBucket,
      region,
      trustedPublicKey,
      directory ? "/tmp/recovery",
      receiver,
      cacheUrl ? null,
      cacheEndpoint ? null,
      compression ? null,
    }:
    mode
    // {
      inherit (receipt) project jobset managedWarmQueue;
      inherit receiver directory;
      trustedPublicKey = lib.strings.trim trustedPublicKey;
    }
    // cachePolicy args;
  hash = value: builtins.hashString "sha256" (builtins.toJSON value);
  laneBinding =
    receipt:
    let
      q = receipt.managedWarmQueue;
    in
    {
      inherit (receipt) project jobset;
      evaluatorLedgerHistory = q.evaluator.ledgerHistory;
      invocationRange = q.evaluator.invocationRange or null;
      inherit (q) rule;
    }
    // lib.optionalAttrs (q ? evaluationGroupBudget) { inherit (q) evaluationGroupBudget; };
  # Bind the same seven fields used for attachment. In paired mode the
  # two rules already carry both authorities; shared-v1 must add recovery.
  installationFingerprint =
    {
      receiptA,
      receiptB,
      authorities ? null,
    }:
    let
      q = receiptA.managedWarmQueue;
      pair = [
        receiptA
        receiptB
      ];
      original = hash (
        systemsBinding
        // lib.getAttrs groupFields q
        // {
          destination = lib.getAttrs destinationFields q.destination;
          lanes = map laneBinding pair;
        }
      );
    in
    if !sharedEvaluation then
      original
    else
      assert lib.assertMsg (
        validAuthorities authorities
        && lib.all (r: r.managedWarmQueue.rule.authority == builtins.head authorities) pair
      ) "Expected shared primary and distinct recovery journals";
      hash (routing.binding // { inherit original authorities; });
  validate =
    firstOnly:
    import ./installation.nix {
      inherit
        firstOnly
        lib
        spec
        topology
        serviceFile
        scalerElection
        setup
        installationFingerprint
        routing
        ;
    };
in
assert builtins.isBool elastic && builtins.isBool scalerElection;
assert lib.assertMsg (
  builtins.isList workerSystems
  && workerSystems != [ ]
  && lib.all (
    system: builtins.isString system && builtins.elem system lib.systems.doubles.all
  ) workerSystems
  && lib.allUnique workerSystems
) "Expected a nonempty, duplicate-free list of Nix worker systems";
# Topology exports only validated projections. The union forces its checks
# even when the caller selects only a single renderer.
topology
// {
  inherit validCacheSelector;
  journalSlots = routing.slots;
  primaryJournal = routing.primary;
  inherit
    setup
    evaluatorConfig
    bootstrapConfig
    fleetConfigs
    poolConfig
    hostGroupConfig
    workerBase
    workerConfig
    recoveryConfig
    installationFingerprint
    ;
  installation = validate false;
  # A partial check is only an attachment precondition, never a record.
  firstSetup = validate true;
  postgres =
    pgCaPath:
    import ./postgres.nix {
      inherit lib pgCaPath;
      inherit (topology) fleetDatabases roleDatabases;
    };
}
