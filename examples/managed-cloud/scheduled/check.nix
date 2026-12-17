# Offline structural checks. All history pins and endpoints here are illustrative.
{
  hydra,
  discover ? true,
  system ? "x86_64-linux",
}:
let
  inherit (hydra.inputs.nixpkgs) lib;
  pin = c: lib.concatStrings (lib.replicate 64 c);
  settings = {
    writer = "writer.example.org";
    source = "/nix/store/00000000000000000000000000000000-jobs.nix";
    inputArtifact = {
      narHash = "sha256-AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=";
      narSize = 128;
    };
    evaluator = {
      host = "10.0.1.2";
      port = 20060;
      authority = "hydra-journal-v1:${pin "a"}";
      iets = "/run/current-system/sw/bin/iets";
      inputCache = "https://inputs.example.org/jobs";
    };
    builder = {
      host = "10.0.1.2";
      port = 20061;
    };
    evaluation = {
      ledgerHistory = lib.substring 0 32 (pin "1");
      evaluationOrigin = pin "2";
      realizationOrigin = pin "3";
    };
    destination = {
      ledgerHistory = lib.substring 0 32 (pin "4");
      evaluationOrigin = pin "5";
      realizationOrigin = pin "6";
    };
    wireHistory = pin "b";
    scope = pin "c";
    triggers =
      if discover then
        null
      else
        [
          "ci-1"
          "ci-2"
        ];
  };
  roles = import ./roles.nix { inherit hydra settings; };
  host = lib.nixosSystem {
    inherit system;
    modules = builtins.attrValues roles ++ [ { system.stateVersion = "25.11"; } ];
  };
  inherit (host.config.systemd) services timers;
  unit = name: services."hydra-scheduled-${name}".serviceConfig;
  check =
    name: program: args:
    let
      cmd = (unit name).ExecStart;
    in
    assert
      cmd == lib.concatMapStringsSep " " (arg: builtins.toJSON arg) (
        [ (lib.getExe hydra.packages.${system}.${program}) ] ++ args
      );
    cmd;
  json =
    actor:
    builtins.fromJSON (
      builtins.unsafeDiscardStringContext host.config.environment.etc."hydra-scheduled/${actor}.json".text
    );
  gateway = json "gateway";
  inherit (gateway) remote;
  rendered = import ./. settings;
  inherit (rendered) evaluatorInput;
  alternate = import ./. (
    settings
    // {
      evaluator = settings.evaluator // {
        inputCache = "https://backup.example.org";
      };
    }
  );
  g = remote.managedWarmQueue;
  r = (json "reconciler").managedWarmQueue;
  s = json "scheduler";
  rejectsArtifact = changes: rejects { inputArtifact = settings.inputArtifact // changes; };
  rejectsCache =
    inputCache:
    rejects {
      evaluator = settings.evaluator // {
        inherit inputCache;
      };
    };
  rejects = changes: !(builtins.tryEval (import ./. (settings // changes))).success;
in
assert rejects { source = "/srv/hydra/jobs.nix"; };
assert rejects { source = "${settings.source}/default.nix"; };
assert rejects { source = "/nix/store/00000000000000000000000000000000-..-jobs"; };
assert rejects { source = builtins.toFile "jobs.nix" "{}"; };
assert rejects { inputArtifact = null; };
assert rejectsArtifact { narSize = 0; };
assert rejectsArtifact { narHash = "sha256-${pin "0"}"; };
assert rejectsArtifact { narHash = "sha256-AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB="; };
assert rejectsArtifact { cache = settings.evaluator.inputCache; };
assert rejects { evaluator = builtins.removeAttrs settings.evaluator [ "inputCache" ]; };
assert lib.all rejectsCache [
  ""
  "daemon"
  "https://127.0.0.1/jobs"
  "https://inputs.localhost/jobs"
  "https://user@inputs.example.org/jobs"
  "https://inputs.example.org?trusted=1"
];
assert
  evaluatorInput.profiles == [
    {
      inherit (settings) source;
      inherit (builtins.head gateway.jobsets) evaluationArgs;
      key = g.rule.profile;
      bindingDescriptor = {
        managedExecution = "systemd-cgroup-v2";
        inherit (settings) inputArtifact;
      };
    }
  ];
assert (builtins.head gateway.jobsets).source == settings.source;
assert
  remote.profiles == [
    {
      project = "demo";
      jobset = "scheduled";
      inherit (g.rule) profile;
      inherit (settings) inputArtifact;
      managedExecution = true;
    }
  ];
assert evaluatorInput.iets == remote.evaluator.iets;
assert
  evaluatorInput.inputStaging == [
    {
      inherit (g.rule) profile;
      cache = settings.evaluator.inputCache;
      nix = "/run/current-system/sw/bin/nix";
      nixStore = "/run/current-system/sw/bin/nix-store";
    }
  ];
assert alternate.evaluatorInput.inputStaging != evaluatorInput.inputStaging;
assert alternate.evaluatorInput.profiles == evaluatorInput.profiles;
assert alternate.gateway == rendered.gateway;
assert rejects { scope = "unscoped"; };
assert rejects { writer = "db\nuser=foreign"; };
assert rejects {
  builder = settings.builder // {
    port = 0;
  };
};
assert rejects {
  evaluator = settings.evaluator // {
    host = "10.1.1.256";
  };
};
assert rejects { destination = settings.evaluation; };
assert rejects {
  triggers = [
    "ci-1"
    "ci-1"
  ];
};
assert rejects { triggers = [ "" ]; };
assert rejects { triggers = [ ]; };
assert
  remote.registry.postgres.service == "source_rw" && g.evaluator.registry.service == "source_ro";
assert
  g.evaluator.ledger.service == "ledger_ro"
  && g.destination.registry.service == "managed_ro"
  && g.destination.registry == g.destination.ledger;
assert r.evaluator.registry.service == "source_ro" && r.evaluator.ledger.service == "ledger_rw";
assert
  r.destination.registry.service == "managed_rw" && r.destination.registry == r.destination.ledger;
assert s.registry.service == "managed_ro" && s.postgres.service == "managed_rw";
assert (builtins.head remote.profiles).managedExecution && !(json "reconciler").trustDirectSuccess;
assert g.rule == r.rule && g.evaluationPlacement == r.evaluationPlacement;
assert
  s.route.claimant == (builtins.head g.rule.placements).claimant
  && s.claimants == [ s.route.claimant ];
assert
  s.history == r.destination.ledgerHistory && s.wireHistory == g.wireHistory && s.scope == r.scope;
assert lib.all (
  actor:
  let
    name = if actor == "reconciler" && !discover then "reconciler-ci-1" else actor;
  in
  (unit name).User == "hydra-scheduled-${actor}"
  &&
    lib.hasInfix "passfile=/run/hydra-scheduled/${actor}.pgpass"
      host.config.environment.etc."hydra-scheduled/${actor}.conf".text
) (builtins.attrNames roles);
{
  gateway = check "gateway" "hydra-web" [
    "/etc/hydra-scheduled/gateway.json"
    "3000"
    "8089"
  ];
  scheduler = check "scheduler" "hydra-scheduler-postgres" [
    "schedule-managed-warm"
    "/etc/hydra-scheduled/scheduler.json"
  ];
  visits =
    if discover then
      assert (unit "reconciler").Type == "oneshot";
      assert timers.hydra-scheduled-reconciler.timerConfig.OnUnitInactiveSec == "2s";
      assert !(services ? hydra-scheduled-reconciler-ci-1);
      [
        (check "reconciler" "hydra-evaluation-reconciler-postgres" [
          "--visit-roster"
          "/etc/hydra-scheduled/reconciler.json"
        ])
      ]
    else
      assert !(services ? hydra-scheduled-reconciler);
      map (
        token:
        let
          name = "reconciler-${token}";
        in
        assert (unit name).Type == "oneshot";
        assert timers."hydra-scheduled-${name}".timerConfig.OnUnitInactiveSec == "2s";
        check name "hydra-evaluation-reconciler-postgres" [
          "/etc/hydra-scheduled/reconciler.json"
          token
        ]
      ) settings.triggers;
}
