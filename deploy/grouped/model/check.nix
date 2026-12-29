# Pure contract checks. No database, build, demo jobs, images or provider state.
{ lib }:
let
  model = import ./.;
  endpoint = host: {
    inherit host;
    port = 3210;
  };
  spec = {
    project = "test";
    selection = {
      name = [
        "ci"
        "job"
      ];
      output = "out";
    };
    laneOrder = [
      "a"
      "b"
    ];
    lanes = {
      a = {
        first = 2;
        last = 2;
        successor = "b";
      };
      b = {
        first = 1;
        last = 1;
        successor = "a";
      };
    };
    evaluationPlacement = {
      worker = "evaluator";
      claimant = "1";
      operation = "1";
      demand = [
        {
          name = "cpu";
          units = 1;
        }
      ];
    };
    placementOrder = [
      "slot-z"
      "slot-a"
    ];
    slots = {
      slot-z = {
        claimant = "18446744073709551615";
        operation = "2";
      };
      slot-a = {
        claimant = "3";
        operation = "3";
      };
    };
  };
  mk =
    overrides:
    model.mkFleet {
      inherit lib;
      spec = spec // overrides;
      elastic = false;
      endpoints = {
        planner = endpoint "planner";
        evaluators = lib.genAttrs spec.laneOrder endpoint;
        workers = lib.genAttrs spec.placementOrder endpoint;
      };
      serviceFile = "/run/db.conf";
    };
  fleet = mk { };
  fallback =
    host:
    (model.mkFleet {
      inherit lib spec;
      elastic = true;
      sharedEvaluation = true;
      endpoints = {
        planner = endpoint "planner";
        evaluators = {
          a = endpoint "primary";
          b = endpoint host;
        };
        workers = lib.genAttrs spec.placementOrder endpoint;
      };
      serviceFile = "/run/db.conf";
    }).bootstrapConfig
      {
        sources = lib.genAttrs spec.laneOrder (lane: {
          source = "/run/${lane}.nix";
        });
      };
  # Only the fields consumed by the worker, receiver and fingerprint. This
  # projection is NOT an installation or evidence that setup has run.
  receipt = {
    project = "test";
    jobset = "a";
    managedWarmQueue = {
      wireHistory = "wire";
      scope = "group";
      evaluator.ledgerHistory = "first";
      rule.placements = fleet.workerPlacements;
      destination = {
        ledgerHistory = "pool";
        evaluationOrigin = "eval";
        realizationOrigin = "realize";
        pool = "warm";
        resourceLimits = fleet.realizationLimits;
      };
    };
  };
  fingerprint =
    f:
    f.installationFingerprint {
      receiptA = receipt;
      receiptB = lib.recursiveUpdate receipt {
        jobset = "b";
        managedWarmQueue.evaluator.ledgerHistory = "second";
      };
    };
  runtime = {
    inherit receipt;
    claimant = "3";
    directory = "/run/work";
    port = 3210;
  };
  cache = {
    inherit receipt;
    cacheBucket = "test-bucket";
    region = "test-region";
  };
  worker =
    f: args:
    f.workerConfig (
      runtime
      // cache
      // {
        signingKeyPath = "/run/key";
      }
      // args
    );
  receiver =
    args:
    fleet.recoveryConfig (
      cache
      // {
        trustedPublicKey = " public:key\n";
        receiver = "independent";
      }
      // args
    );
  checksCache =
    cacheUrl:
    let
      pub = (worker fleet { inherit cacheUrl; }).publicationCache;
      read = receiver { inherit cacheUrl; };
    in
    pub == {
      cache = cacheUrl;
      signingKey = "/run/key";
    }
    && read.cache == cacheUrl
    && read.trustedPublicKey == "public:key"
    && !(read ? signingKey || read ? privateS3Cache);
  rejected = x: !(builtins.tryEval (builtins.deepSeq x true)).success;
  rejectsCache = args: rejected (worker fleet args) && rejected (receiver args);
  systems = [
    "aarch64-linux"
    "x86_64-linux"
  ];
  multi = mk { workerSystems = systems; };
  scope = config: (builtins.head config.launchScopes).systems;
  staged = worker multi { advertisedDerivationCaches.builder = "https://staging.invalid"; };
  role =
    args:
    (fleet.postgres null).roleServiceConf (
      {
        role = "worker";
        writer = "writer";
        password = "@PASSWORD@";
      }
      // args
    );
  s3 = {
    cacheEndpoint = "http://objects:9000";
    compression = "none";
  };
in
assert
  builtins.attrNames model == [
    "exampleSpec"
    "journalSlots"
    "mkFleet"
    "rosterPlan"
  ];
assert
  model.rosterPlan.lanes == [
    "a"
    "b"
  ];
assert model.rosterPlan.lanes == fleet.journalSlots;
assert lib.all (host: rejected (fallback host)) [
  "999.1.2.3"
  "test.123"
  "test.0x12"
  "test.0XAf"
  "test.0x"
  "bad/host"
];
assert fallback "10.1.2.3" == fallback "standby.internal";
assert lib.all
  (
    sharedEvaluation:
    model.journalSlots { inherit lib spec sharedEvaluation; } == spec.laneOrder
    && rejected (
      model.journalSlots {
        inherit lib sharedEvaluation;
        spec = spec // {
          laneOrder = lib.reverseList spec.laneOrder;
        };
      }
    )
  )
  [
    false
    true
  ];
assert lib.hasPrefix "[managed]\n" (role { }) && !(lib.hasInfix "[source_a]" (role { }));
assert rejected (role {
  entries = { };
});
assert rejected (role {
  writer = "db\n[other]";
});
assert rejected (role {
  password = " leading";
});
assert map (p: p.id) fleet.workerPlacements == spec.placementOrder;
assert map (limit: limit.name) fleet.realizationLimits == lib.reverseList spec.placementOrder;
assert scope (fleet.workerBase runtime) == [ "x86_64-linux" ];
assert scope (multi.workerBase runtime) == systems && scope staged == systems;
assert staged.importAdvertisedSignatures && !(worker fleet { } ? importAdvertisedSignatures);
assert rejected (worker fleet { importAdvertisedSignatures = true; });
assert rejected (worker fleet { advertisedDerivationCaches.other = "https://staging.invalid"; });
assert rejected (
  worker fleet { advertisedDerivationCaches.builder = "https://u:p@staging.invalid"; }
);
assert
  (worker fleet { advertisedDerivationCaches.builder = "file:///var/cache/nix"; })
  .importAdvertisedSignatures;
assert rejectsCache { cacheEndpoint = "https://u:p@objects.invalid"; };
assert rejectsCache {
  cacheBucket = null;
  region = null;
};
assert
  (receiver {
    cacheUrl = "https://cache.invalid";
    cacheBucket = null;
    region = null;
  }).cache == "https://cache.invalid";
assert
  fingerprint fleet == fingerprint (mk {
    workerSystems = [ "x86_64-linux" ];
  });
assert fingerprint fleet != fingerprint multi;
assert lib.all
  (
    workerSystems:
    rejected (mk {
      inherit workerSystems;
    })
  )
  [
    [ ]
    [ "" ]
    [ 1 ]
    [ "not-a-platform" ]
    "aarch64-linux"
    (systems ++ systems)
  ];
assert (worker fleet s3).publicationCache.privateS3Cache == (receiver s3).privateS3Cache;
assert lib.all checksCache [
  "http://127.0.0.1:18082/cache"
  "https://cache.invalid"
  "https://objects.internal:65535/nix/cache-v1.2"
  "http://[::1]:8080/cache/"
];
assert lib.all (cacheUrl: rejectsCache { inherit cacheUrl; }) [
  1
  ""
  "file:///cache"
  "s3://bucket"
  "https:///cache"
  "https://:443/cache"
  "https://999.1.2.3"
  "https://cache//other"
  "https://cache:0"
  "https://cache:65536"
  "https://cache:bad"
  "https://[bad:ip]/"
  "https://user:password@cache"
  "https://user@cache"
  "https://user%40cache"
  "https://cache?trusted=1"
  "https://cache#fragment"
  "https://cache/a\nb"
  "https://cache/%0a"
  "https://cache/\t"
  "https://cache/a b"
  "https://cache/a\\b"
  "https://cache/.."
  "https://cache/./b"
  "https://cache/a/../b"
  "https://cache/%2E%2e/b"
  "https://cache/a%2F..%2Fb"
  "https://cache/%252e%252e/"
];
assert lib.all (options: rejectsCache (options // { cacheUrl = "https://cache.invalid"; })) [
  { inherit (s3) cacheEndpoint; }
  { inherit (s3) compression; }
];
true
