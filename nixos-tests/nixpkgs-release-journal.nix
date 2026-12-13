{
  system,
  nixpkgs,
  iets,
  nix-eval-jobs,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  pins = import ./nixpkgs-release-inputs.nix { inherit pkgs; };
  verifier = pkgs.lib.getExe leanPrograms.hydra-check-nixpkgs-release-journal;
  server = pkgs.lib.getExe leanPrograms.hydra-check-evaluator-journal;
  sqlite = "${pkgs.sqlite}/bin/sqlite3";
  port = 50055;
  stateDirectory = "hydra-nixpkgs-release-journal";
  database = "/var/lib/${stateDirectory}/reports.sqlite";
  runtime = "/run/${stateDirectory}";
  selection = "jobs: { inherit (jobs) hello coreutils tarball; }";
  selectedJobs = [
    [
      "hello"
      system
    ]
    [
      "coreutils"
      system
    ]
    [ "tarball" ]
  ];
  evaluation = invocation: pin: {
    inherit invocation;
    roots = "${runtime}/roots-${invocation}";
    source = {
      inherit (pin) rev shortRev;
      inherit system selection;
      jobs = selectedJobs;
      nixpkgs = toString pin.source;
      release = "${pin.source}/pkgs/top-level/release.nix";
      # The fixture count is held fixed while the actual Git revision changes.
      revCount = 1;
    };
    args = [
      "--impure"
      "--workers"
      "1"
      "--force-recurse"
      "--eval-store"
      "daemon"
      "--option"
      "allow-import-from-derivation"
      "false"
      "--argstr"
      "system"
      system
      "--arg"
      "supportedSystems"
      (builtins.toJSON [ system ])
      "--arg"
      "nixpkgs"
      ''{ outPath = builtins.storePath "${pin.source}"; revCount = 1; shortRev = "${pin.shortRev}"; rev = "${pin.rev}"; revision = "${pin.rev}"; }''
      "--select"
      selection
      "${pin.source}/pkgs/top-level/release.nix"
    ];
  };
  evaluations = [
    (evaluation "1" pins.earlier)
    (evaluation "2" pins.later)
  ];
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-nixpkgs-release-journal";

  nodes.evaluator = {
    virtualisation.memorySize = 4096;
    virtualisation.additionalPaths = [
      pins.earlier.source
      pins.later.source
      iets
      nix-eval-jobs
      leanPrograms.hydra-check-nixpkgs-release-journal
    ];
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    networking.firewall.allowedTCPPorts = [ port ];
    nix.settings = {
      experimental-features = [ "nix-command" ];
      substitute = false;
    };
    environment.etc."${stateDirectory}/nix.conf".text = ''
      experimental-features = nix-command
      allow-import-from-derivation = false
      substitute = false
    '';
    systemd.services.hydra-release-journal.serviceConfig = {
      ExecStart = "${server} serve 0.0.0.0:${toString port} ${sqlite} ${database}";
      StateDirectory = stateDirectory;
      Type = "exec";
    };
  };

  nodes.controller = {
    virtualisation.memorySize = 1024;
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    virtualisation.additionalPaths = [
      leanPrograms.hydra-check-nixpkgs-release-journal
    ];
  };

  testScript = { nodes, ... }: ''
    import json
    import shlex
    from datetime import timedelta

    start_all()
    endpoint = "${nodes.evaluator.networking.primaryIPAddress}:${toString port}"
    verifier = "${verifier}"
    iets = "${pkgs.lib.getExe iets}"
    nix_eval_jobs = "${nix-eval-jobs}/bin/nix-eval-jobs"
    rpc = "hydra-release-journal.service"
    rpc_timeout = timedelta(seconds=40)
    timeout = timedelta(seconds=120)
    probe_timeout = ["${pkgs.coreutils}/bin/timeout", "--kill-after=1s", "5s"]
    evaluation_env = [
        "${pkgs.coreutils}/bin/env", "NIX_CONF_DIR=/etc/${stateDirectory}", "NIX_USER_CONF_FILES=",
        "NIX_CONFIG=", "IETS_NIX_FALLBACK=never", "IETS_CACHE=false",
    ]
    earlier, later = ${builtins.toJSON evaluations}
    earlier_invocation = earlier["invocation"]
    later_invocation = later["invocation"]
    assert isinstance(earlier_invocation, str)
    assert isinstance(later_invocation, str)
    evaluator.wait_for_unit("nix-daemon.socket", timeout=rpc_timeout)
    evaluator.wait_until_succeeds(shlex.join([
        *probe_timeout, "${pkgs.nix}/bin/nix-store", "--store", "daemon", "--check-validity", "--", "${pins.earlier.source}",
    ]), timeout=rpc_timeout)

    def wait_for_journal():
        evaluator.wait_for_open_port(${toString port}, timeout=rpc_timeout)
        controller.wait_until_succeeds(shlex.join([
            *probe_timeout, verifier, "ready", endpoint,
        ]), timeout=rpc_timeout)

    def source_for(run):
        return json.dumps(run["source"], sort_keys=True, separators=(",", ":"))

    def observe(run):
        output = controller.succeed(shlex.join([
            verifier, "verify", endpoint, run["invocation"], source_for(run),
        ]), timeout=rpc_timeout)
        receipt = json.loads(output)
        assert receipt["invocation"] == run["invocation"], receipt
        assert receipt["source"] == run["source"], receipt
        return receipt

    def invalid_derivations(paths):
        return set(evaluator.succeed(shlex.join([
            "${pkgs.nix}/bin/nix-store", "--store", "daemon", "--check-validity", "--print-invalid", "--", *paths,
        ]), timeout=timeout).splitlines())

    def selected_reports(run, raw):
        jobs = {}
        for line in raw.splitlines():
            report = json.loads(line)
            assert "error" not in report and "fatal" not in report, report
            assert report["attrPath"] in run["source"]["jobs"], report
            name = tuple(report["attrPath"])
            assert name not in jobs and report["system"] == run["source"]["system"], report
            drv, outputs = report["drvPath"], report["outputs"]
            assert drv.startswith("/nix/store/") and drv.endswith(".drv"), report
            assert "out" in outputs and all(key and path.startswith("/nix/store/")
                                           for key, path in outputs.items()), report
            jobs[name] = (drv, outputs)
        assert set(jobs) == {tuple(name) for name in run["source"]["jobs"]}, jobs
        return jobs

    def evaluate(run, expect_package_reuse=False):
        def preview(*command):
            raw = evaluator.succeed(shlex.join([
                *evaluation_env, *command, "--no-instantiate", *run["args"],
            ]), timeout=timeout)
            return selected_reports(run, raw)

        expected = preview(iets, "eval-jobs")
        alternate = preview(nix_eval_jobs)
        assert alternate == expected, (alternate, expected)
        tarball = expected[("tarball",)][0]
        assert tarball.endswith("." + run["source"]["shortRev"] + ".drv"), tarball
        paths = [drv for drv, _ in expected.values()]
        absent = invalid_derivations(paths)
        assert tarball in absent, absent
        if expect_package_reuse:
            assert absent == {tarball}, absent
        print(f"{run['invocation']}: absent before journal capture: {sorted(absent)}")

        evaluator.succeed(shlex.join([
            "${pkgs.coreutils}/bin/mkdir", "-p", run["roots"],
        ]), timeout=timeout)
        evaluator.succeed(shlex.join([
            *evaluation_env, verifier, "capture", "${sqlite}", "${database}", iets,
            run["invocation"], source_for(run), "--", "--gc-roots-dir", run["roots"], *run["args"],
        ]), timeout=timeout)
        receipt = observe(run)
        observed = {tuple(job["name"]): (job["drvPath"], job["outputs"]) for job in receipt["jobs"]}
        assert observed == expected, (observed, expected)
        # The remote receipt projects names, derivations and outputs. Also
        # check the system field on the original instantiating Iets rows.
        rows = evaluator.succeed(shlex.join([
            "${sqlite}", "-readonly", "${database}",
            "SELECT json(CAST(report AS TEXT)) FROM hydra_eval_reports "
            f"WHERE invocation='{run['invocation']}' AND number='0'",
        ]), timeout=rpc_timeout)
        assert selected_reports(run, rows) == expected
        assert invalid_derivations(paths) == set(), paths
        return receipt

    evaluator.succeed(f"systemctl start {rpc}", timeout=rpc_timeout)
    wait_for_journal()

    with subtest("Capture real Linux package and tarball jobs from the first-parent revision"):
        first = evaluate(earlier)

    with subtest("Capture the next pinned revision through the same evaluator service"):
        second = evaluate(later, expect_package_reuse=True)
        assert first["source"]["rev"] != second["source"]["rev"]
        before, after = [
            {tuple(job["name"]): job["drvPath"] for job in receipt["jobs"]}
            for receipt in (first, second)
        ]
        assert before[("tarball",)] != after[("tarball",)], (before, after)
        assert before[("hello", "${system}")] == after[("hello", "${system}")], (before, after)
        assert before[("coreutils", "${system}")] == after[("coreutils", "${system}")], (before, after)
        controller.succeed(shlex.join([
            verifier, "reject-source", endpoint, earlier_invocation, source_for(later),
        ]), timeout=rpc_timeout)

    with subtest("A fresh remote reader recovers both original bindings after service restart"):
        evaluator.succeed(f"systemctl restart {rpc}", timeout=rpc_timeout)
        wait_for_journal()
        assert observe(earlier) == first
        assert observe(later) == second

    with subtest("Later-first observation coalesces rechecks and preserves exact revision demand"):
        controller.succeed(shlex.join([
            verifier, "verify-standing", endpoint, earlier_invocation, source_for(earlier),
            later_invocation, source_for(later),
        ]), timeout=rpc_timeout)
  '';
}
