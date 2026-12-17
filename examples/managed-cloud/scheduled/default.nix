# One preinstalled evaluation policy and one admitted realization claimant.
{
  writer,
  evaluator,
  builder,
  source,
  inputArtifact,
  evaluation,
  destination,
  wireHistory,
  scope,
  triggers,
  psql ? "/run/current-system/sw/bin/psql",
}:
let
  hex = n: s: builtins.match "[0-9a-f]{${toString n}}" s != null;
  label = "[a-z0-9]([a-z0-9-]{0,61}[a-z0-9])?";
  octet = "(0|[1-9][0-9]?|1[0-9]{2}|2[0-4][0-9]|25[0-5])";
  endpoint =
    e:
    builtins.match "(10[.]${octet}|172[.](1[6-9]|2[0-9]|3[01])|192[.]168)[.]${octet}[.]${octet}" e.host
    != null
    && builtins.isInt e.port
    && e.port > 0
    && e.port < 65536;
  history =
    h:
    hex 32 h.ledgerHistory
    && hex 64 h.evaluationOrigin
    && hex 64 h.realizationOrigin
    && h.evaluationOrigin != h.realizationOrigin;
  # The independently supplied name must not cause Nix to install the
  # source in a role's closure. Match InputStaging.Artifact.validate.
  plain = value: builtins.isString value && !builtins.hasContext value;
  root = "/nix/store/[0123456789abcdfghijklmnpqrsvwxyz]{32}-";
  # A cache endpoint is a DNS name with an optional path. Credentials
  # and Nix store options stay out of the URL.
  cacheURL = "https://(${label}[.])+[a-z][a-z0-9-]*[a-z0-9](/[a-zA-Z0-9._~/-]*)?";
  # ManagedIets.Provider.argv appends --eval-store daemon.
  evaluationArgs = [
    "--impure"
    "--workers"
    "1"
    "--force-recurse"
  ];
  project = "demo";
  jobset = "scheduled";
  selection = {
    name = [ "greeting" ];
    output = "out";
  };
  resourceLimits = [
    {
      name = "cpu";
      maximum = 1;
    }
  ];
  demand = [
    {
      name = "cpu";
      units = 1;
    }
  ];
  # UInt64 identifiers use Lean's decimal string codec. Charges are Nat.
  placement = {
    inherit demand;
    id = "greeting";
    operation = "81";
    claimant = "19";
    worker = "builder";
    profile = "ci";
    targetStore = "local";
  };
  rule = selection // {
    inherit (evaluator) authority;
    profile = "source";
    originStore = "local";
    storeDir = "/nix/store";
    placements = [ placement ];
  };
  target = actor: service: {
    inherit service;
    serviceFile = "/etc/hydra-scheduled/${actor}.conf";
  };
  queue =
    actor:
    let
      access = target actor;
      suffix = if actor == "gateway" then "ro" else "rw";
    in
    {
      inherit wireHistory scope rule;
      evaluationPlacement = {
        inherit demand;
        worker = "eval";
        claimant = "4";
        operation = "3";
      };
      evaluator = {
        inherit (evaluation) ledgerHistory evaluationOrigin realizationOrigin;
        inherit resourceLimits;
        pool = "evaluation";
        registry = access "source_ro";
        ledger = access "ledger_${suffix}";
      };
      destination = {
        inherit (destination) ledgerHistory evaluationOrigin realizationOrigin;
        inherit resourceLimits;
        pool = "warm";
        registry = access "managed_${suffix}";
        ledger = access "managed_${suffix}";
      };
    };
  service =
    actor: name:
    let
      parts = builtins.match "(source|ledger|managed)_(ro|rw)" name;
    in
    ''
      [${name}]
      host=${writer}
      port=5432
      dbname=${builtins.head parts}
      user=hydra_${actor}_${name}
      passfile=/run/hydra-scheduled/${actor}.pgpass
      sslmode=verify-full
      sslrootcert=/etc/hydra-scheduled/ca.pem
      target_session_attrs=${if builtins.elemAt parts 1 == "rw" then "read-write" else "primary"}
      connect_timeout=5
    '';
in
assert
  builtins.stringLength writer <= 253 && builtins.match "${label}([.]${label})+" writer != null;
assert endpoint evaluator && endpoint builder;
assert
  plain source
  && builtins.match "${root}[a-zA-Z0-9+._?=-]{1,211}" source != null
  && builtins.match "${root}[.][.]?(-.*)?" source == null;
assert
  builtins.isAttrs inputArtifact
  &&
    builtins.attrNames inputArtifact == [
      "narHash"
      "narSize"
    ]
  && plain inputArtifact.narHash
  && builtins.match "sha256-[A-Za-z0-9+/]{42}[AEIMQUYcgkosw048]=" inputArtifact.narHash != null
  && builtins.isInt inputArtifact.narSize
  && inputArtifact.narSize > 0;
assert
  plain (evaluator.inputCache or null)
  && builtins.match cacheURL evaluator.inputCache != null
  && builtins.match "https://.*[.]localhost(/.*)?" evaluator.inputCache == null;
assert builtins.match "hydra-journal-v1:[0-9a-f]{64}" evaluator.authority != null;
assert builtins.all (s: builtins.match "/.+" s != null) [
  evaluator.iets
  psql
];
assert
  history evaluation && history destination && evaluation.ledgerHistory != destination.ledgerHistory;
assert hex 64 wireHistory && hex 64 scope;
assert
  triggers == null
  || triggers != [ ] && builtins.all (t: builtins.match "[a-zA-Z0-9_-]{1,100}" t != null) triggers;
assert
  triggers == null
  ||
    builtins.length triggers == builtins.length (builtins.attrNames (builtins.groupBy (t: t) triggers));
{
  inherit triggers;
  services =
    builtins.mapAttrs (actor: names: builtins.concatStringsSep "" (map (service actor) names))
      {
        gateway = [
          "source_rw"
          "source_ro"
          "ledger_ro"
          "managed_ro"
        ];
        reconciler = [
          "source_ro"
          "ledger_rw"
          "managed_rw"
        ];
        scheduler = [
          "managed_ro"
          "managed_rw"
        ];
      };
  # Merge only on the evaluator. The cache route is outside the binding.
  evaluatorInput = {
    inherit (evaluator) iets;
    profiles = [
      {
        inherit source evaluationArgs;
        key = rule.profile;
        bindingDescriptor = {
          managedExecution = "systemd-cgroup-v2";
          inherit inputArtifact;
        };
      }
    ];
    inputStaging = [
      {
        inherit (rule) profile;
        cache = evaluator.inputCache;
        nix = "/run/current-system/sw/bin/nix";
        nixStore = "/run/current-system/sw/bin/nix-store";
      }
    ];
  };
  gateway = {
    jobsets = [
      {
        inherit project source;
        name = jobset;
        inherit evaluationArgs;
        selections = [ selection ];
      }
    ];
    remote = {
      managedWarmQueue = queue "gateway";
      registry = {
        backend = "postgres";
        executable = psql;
        postgres = target "gateway" "source_rw";
      };
      evaluator = {
        inherit (evaluator)
          host
          port
          authority
          iets
          ;
      };
      profiles = [
        {
          inherit project jobset;
          inherit (rule) profile;
          managedExecution = true;
          inherit inputArtifact;
        }
      ];
    };
  };
  reconciler = {
    inherit project jobset;
    inherit (evaluator) host port;
    managedWarmQueue = queue "reconciler";
    trustDirectSuccess = false;
  };
  scheduler = {
    inherit wireHistory scope;
    inherit (placement) profile worker;
    inherit ((queue "gateway").destination)
      pool
      resourceLimits
      evaluationOrigin
      realizationOrigin
      ;
    history = destination.ledgerHistory;
    postgres = target "scheduler" "managed_rw";
    registry = target "scheduler" "managed_ro";
    claimants = [ placement.claimant ];
    route = {
      inherit (builder) host port;
      inherit (placement) claimant;
    };
    admissionBatch = 1;
    realizationBatch = 2;
    interval = 1000;
  };
}
