# Import the same coordinator module on each controller and the same
# evaluator module on each listener. Provisioning is a separate operation.
{
  hydra,
  receipt,
  routes,
  credentials,
  source,
  evaluationArgs,
  journalEpoch,
  trustDirectSuccess,
}:
let
  inherit (hydra.inputs.nixpkgs) lib;
  q = receipt.managedWarmQueue;
  inherit (q.rule) placements;
  name = role: "hydra-group-${role}";
  service = role: service: {
    inherit service;
    serviceFile = "/run/credentials/${name role}.service/pg_service.conf";
  };
  # Keep installed identities, replace only the operator's service references.
  queue = role: {
    inherit (receipt)
      groupedManaged
      project
      jobset
      host
      port
      ;
    managedWarmQueue = q // {
      evaluator = q.evaluator // {
        registry = service role "source_ro";
        ledger = service role (if role == "scheduler" then "ledger_ro" else "ledger_rw");
      };
      destination = q.destination // {
        registry = service role "managed_rw";
        ledger = service role "managed_rw";
      };
    };
  };
  role =
    key: program: flag: settings: extra:
    {
      config,
      pkgs,
      utils,
      ...
    }:
    let
      user = name key;
      packages = hydra.packages.${pkgs.stdenv.hostPlatform.system};
      evaluator = key == "evaluator";
      file = "hydra-group/${key}.json";
    in
    {
      environment.etc.${file}.text = builtins.toJSON settings;
      systemd.services.${user} = {
        wantedBy = [ "multi-user.target" ];
        restartTriggers = [ config.environment.etc.${file}.source ];
        wants = [ "network-online.target" ];
        after = [ "network-online.target" ] ++ lib.optional evaluator "nix-daemon.socket";
        environment = {
          HOME = "/tmp";
          TMPDIR = "/tmp";
        }
        // lib.optionalAttrs evaluator {
          IETS_CACHE = "false";
        };
        serviceConfig = {
          Type = "exec";
          DynamicUser = true;
          PrivateTmp = true;
          UMask = "0077";
          LoadCredential = "pg_service.conf:${credentials.${key}}";
          ExecStart = utils.escapeSystemdExecArgs (
            [
              (lib.getExe packages.${program})
              flag
              "/etc/${file}"
            ]
            ++ extra
          );
          Restart = "on-failure";
          RestartSec = "5s";
        };
      };
    };
  unique = xs: builtins.length xs == builtins.length (lib.unique xs);
  credential =
    path:
    builtins.isString path
    && !builtins.hasContext path
    && builtins.match "(/[a-zA-Z0-9._+-]+)+" path != null
    && builtins.match ".*/[.][.]?(/.*)?" path == null
    && builtins.match "/nix/store(/.*)?" path == null;
  sources = builtins.attrValues credentials;
  hex = n: v: builtins.match "[0-9a-f]{${toString n}}" v != null;
  endpoint =
    r:
    builtins.isString r.host
    && builtins.stringLength r.host <= 253
    && lib.all (part: builtins.match "[A-Za-z0-9]([A-Za-z0-9-]{0,61}[A-Za-z0-9])?" part != null) (
      lib.splitString "." r.host
    )
    && builtins.isInt r.port
    && r.port > 0
    && r.port < 65536;
  history =
    h:
    hex 32 h.ledgerHistory
    && hex 64 h.evaluationOrigin
    && hex 64 h.realizationOrigin
    && h.evaluationOrigin != h.realizationOrigin;
in
assert receipt.groupedManaged && endpoint receipt && receipt.project != "" && receipt.jobset != "";
assert
  builtins.removeAttrs receipt [
    "groupedManaged"
    "scalerElection"
    "project"
    "jobset"
    "host"
    "port"
    "managedWarmQueue"
  ] == { };
assert
  q.destination.registry == q.destination.ledger
  && unique [
    q.evaluator.registry
    q.evaluator.ledger
    q.destination.ledger
  ];
assert
  history q.evaluator
  && history q.destination
  && q.evaluator.ledgerHistory != q.destination.ledgerHistory;
assert hex 64 q.wireHistory && hex 64 q.scope;
assert builtins.match "hydra-journal-v1:[0-9a-f]{64}" q.rule.authority != null;
assert builtins.isInt journalEpoch && journalEpoch >= 0 && builtins.isBool trustDirectSuccess;
assert
  builtins.attrNames credentials == [
    "evaluator"
    "reconciler"
    "scheduler"
  ]
  && unique sources
  && lib.all credential sources;
assert
  builtins.isString source
  && builtins.hasContext source
  &&
    builtins.match "/nix/store/[0123456789abcdfghijklmnpqrsvwxyz]{32}-[a-zA-Z0-9._+?-]+(/[a-zA-Z0-9._+?-]+)*" source
    != null
  && builtins.match ".*/[.][.]?(/.*)?" source == null;
assert builtins.isList evaluationArgs && lib.all builtins.isString evaluationArgs;
assert
  builtins.length placements >= 1 && map (p: p.claimant) placements == map (r: r.claimant) routes;
assert lib.all (key: unique (map (p: p.${key}) placements)) [
  "id"
  "worker"
  "claimant"
  "operation"
];
assert
  lib.all endpoint routes
  && unique (
    map (r: [
      (lib.toLower r.host)
      r.port
    ]) routes
  );
{
  coordinator.imports = [
    (role "scheduler" "hydra-scheduler-postgres" "schedule-managed-warm-group" (
      (queue "scheduler")
      // {
        inherit routes;
        admissionBatch = 8;
        realizationBatch = 8;
      }
    ) [ ])
    (role "reconciler" "hydra-evaluation-reconciler-postgres" "--poll-roster" (
      (queue "reconciler") // { inherit trustDirectSuccess; }
    ) [ ])
  ];
  evaluator = role "evaluator" "hydra-evaluator-worker" "--serve-postgres" {
    postgresJournal = service "evaluator" "journal" // {
      epoch = journalEpoch;
    };
    prelaunchAuthority = q.rule.authority;
    profiles = [
      {
        key = q.rule.profile;
        inherit source evaluationArgs;
      }
    ];
  } [ "0.0.0.0:${toString receipt.port}" ];
}
