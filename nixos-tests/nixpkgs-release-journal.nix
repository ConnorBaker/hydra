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
  server = pkgs.lib.getExe leanPrograms.hydra-lean-evaluator;
  sqlite = "${pkgs.sqlite}/bin/sqlite3";
  port = 50055;
  cachePort = 50056;
  workerPort = 50057;
  cache = "/var/lib/hydra-release-cache";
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
  sourcePin = pin: {
    inherit (pin) rev;
    root = toString pin.source;
  };
  sourcePolicy = builtins.toJSON {
    version = 1;
    inherit system;
    executable = pkgs.lib.getExe iets;
    instantiate = "${pkgs.nix}/bin/nix-instantiate";
    earlier = sourcePin pins.earlier;
    later = sourcePin pins.later;
  };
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
    environment.etc."${stateDirectory}/source-policy.json".text = sourcePolicy;
    virtualisation.memorySize = 4096;
    virtualisation.writableStore = true;
    virtualisation.additionalPaths = [
      # Seed hello inputs and the coreutils output shared by the two pins.
      pkgs.coreutils
      pkgs.stdenv
      pkgs.bashNonInteractive
      pkgs.versionCheckHook
      pkgs.hello.src
      pins.earlier.source
      pins.later.source
      iets
      nix-eval-jobs
      leanPrograms.hydra-check-nixpkgs-release-journal
    ];
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    networking.firewall.allowedTCPPorts = [
      port
      cachePort
    ];
    systemd.services.hydra-release-worker.serviceConfig = {
      EnvironmentFile = "${runtime}/worker.env";
      Type = "exec";
      ExecStart = "${pkgs.lib.getExe leanPrograms.hydra-worker} ${runtime}/worker.json 127.0.0.1:${toString workerPort}";
    };
    systemd.services.hydra-release-cache.serviceConfig = {
      Type = "exec";
      ExecStart = "${pkgs.python3}/bin/python3 -m http.server --directory ${cache} ${toString cachePort}";
    };
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      substitute = false;
      allow-import-from-derivation = false;
      sandbox = true;
      sandbox-build-dir = "/build";
    };
    environment.etc."${stateDirectory}/nix.conf".text = ''
      experimental-features = nix-command
      allow-import-from-derivation = false
      substitute = false
    '';
    systemd.services.hydra-release-journal.serviceConfig = {
      ExecStart = "${server} ${runtime}/active.json 0.0.0.0:${toString port}";
      StateDirectory = stateDirectory;
      Type = "exec";
    };
  };

  nodes.controller = {
    environment.etc."${stateDirectory}/source-policy.json".text = sourcePolicy;
    virtualisation.memorySize = 1024;
    nix.settings.experimental-features = [ "nix-command" ];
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

    evaluator.succeed("mkdir -p /var/lib/${stateDirectory} ${runtime}")
    nix = "${pkgs.nix}/bin/nix"
    with subtest("Trust the preseeded worker closure independently of signed transfers"):
        # VM registration drops signatures. Sign only this explicit seed and
        # its references before capture. The receiving guests never use this key.
        seed = "${pkgs.coreutils}"
        seed_key = "${runtime}/seed.key"
        evaluator.succeed(f"umask 077; {nix} key generate-secret --key-name release-seed > {seed_key}")
        seed_public = evaluator.succeed(f"{nix} key convert-secret-to-public < {seed_key}").strip()
        evaluator.succeed(f"{nix} --store daemon store sign --recursive --key-file {seed_key} -- {seed}")
        evaluator.succeed(f"unlink {seed_key}")
        env_file = "${runtime}/worker.env"
        env_line = f'NIX_CONFIG="extra-trusted-public-keys = {seed_public}"'
        evaluator.succeed(shlex.join(["printf", "%s", env_line]) + " > " + env_file)
        paths = "${runtime}/seed.paths"
        evaluator.succeed(f"{nix} --store daemon path-info --recursive -- {seed} > {paths}")
        verify_seed = f"{nix} --store daemon store verify --stdin < {paths}"
        status, reason = evaluator.execute(verify_seed + " 2>&1", timeout=timeout)
        assert status == 2 and "is untrusted" in reason, reason
        evaluator.succeed(f"set -a; source {env_file}; {verify_seed}", timeout=timeout)

    config = {"sqlite": "${sqlite}", "journal": "${database}", "iets": iets, "profiles": []}

    def write_config(name, data):
        path = "${runtime}/" + name
        evaluator.succeed(shlex.join(["printf", "%s", json.dumps(data)]) + " > " + path)
        return path

    authority = evaluator.succeed(shlex.join([
        "${server}", "--provision-journal", write_config("new.json", config),
    ]), timeout=rpc_timeout).strip()
    write_config("active.json", dict(config, prelaunchAuthority=authority))
    verifier = ["${verifier}", authority]

    def wait_for_journal():
        evaluator.wait_for_open_port(${toString port}, timeout=rpc_timeout)
        controller.wait_until_succeeds(shlex.join([
            *probe_timeout, *verifier, "ready", endpoint,
        ]), timeout=rpc_timeout)

    def source_for(run):
        return json.dumps(run["source"], sort_keys=True, separators=(",", ":"))

    def capture_args(run):
        return ["--gc-roots-dir", run["roots"], *run["args"]]

    def binding_for(run):
        return json.dumps({
            "invocation": run["invocation"], "source": source_for(run),
            "executable": iets, "args": capture_args(run),
        }, sort_keys=True, separators=(",", ":"))

    # Select before either preview. The caller supplies preference
    # ranks and identifies each receiver's first observation.
    plans = {
        run["invocation"]: {
            "producer": endpoint, "rank": rank, "epoch": 1,
            "receiver": "local?root=/var/lib/receiver-" + str(run["invocation"]),
            "name": ["hello", "${system}"], "output": "out",
        }
        for rank, run in enumerate((earlier, later), start=1)
    }

    # Freeze the two revision preferences and the joint receiver before capture.
    family_store = "local?root=/var/lib/receiver-family"
    route = {
        "tools": {"iets": iets, "nix": "${pkgs.nix}/bin/nix", "nixStore": "${pkgs.nix}/bin/nix-store",
                  "store": "daemon", "storeDir": "/nix/store"},
        "system": "${system}", "port": ${toString workerPort},
    }
    worker = json.loads(evaluator.succeed(shlex.join([
        *verifier, "provision", "${sqlite}", "${database}", json.dumps(route),
    ]), timeout=rpc_timeout))
    ledger = "${database}.runs"
    write_config("worker.json", {
        "nix": route["tools"]["nix"], "nixStore": route["tools"]["nixStore"],
        "ledger": {"database": ledger, "executable": "${sqlite}", "pool": "release", "slots": 4,
                   "durableLaunches": True, "evidencedResults": True},
        "launchScopes": [{"key": "release", "originStore": "daemon", "targetStore": "daemon",
                          "storeDir": "/nix/store", "systems": [route["system"]]}],
    })
    policy = {
        "route": route, "worker": worker,
        "producer": endpoint, "system": "${system}", "receiver": family_store,
        "pins": [
            {"invocation": run["invocation"], "binding": binding_for(run),
             "rank": plans[run["invocation"]]["rank"]}
            for run in (earlier, later)
        ],
    }
    offers = {}

    def offer_for(run):
        return json.dumps(offers[run["invocation"]], separators=(",", ":"))

    def observe(run):
        output = controller.succeed(shlex.join([
            *verifier, "verify", endpoint, run["invocation"], binding_for(run), offer_for(run),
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

    unused = "/var/lib/${stateDirectory}/unbound.sqlite"

    def refuse_capture(run, binding, executable, jobs, reason):
        status, message = evaluator.execute(shlex.join([
            *evaluation_env, *verifier, "capture", "${sqlite}", unused, executable,
            run["invocation"], binding, json.dumps(jobs), "--", *capture_args(run),
        ]) + " 2>&1", timeout=timeout)
        assert status != 0 and reason in message, message
        for path in (unused, unused + ".runs", run["roots"]):
            evaluator.fail(shlex.join(["test", "-e", path]))

    def preview_release(run):
        def preview(*command):
            raw = evaluator.succeed(shlex.join([
                *evaluation_env, *command, "--no-instantiate", *run["args"],
            ]), timeout=timeout)
            return selected_reports(run, raw)

        expected = preview(iets, "eval-jobs")
        alternate = preview(nix_eval_jobs)
        assert alternate == expected, (alternate, expected)
        # Freeze the other evaluator's preview before opening the capture journal.
        offers[run["invocation"]] = {
            "binding": binding_for(run),
            "jobs": [
                {"attrPath": list(name), "system": run["source"]["system"], "drvPath": drv, "outputs": outputs}
                for name, (drv, outputs) in alternate.items()
            ],
        }
        return expected

    def evaluate(run, expected, expect_package_reuse=False):
        tarball = expected[("tarball",)][0]
        assert tarball.endswith("." + run["source"]["shortRev"] + ".drv"), tarball
        paths = [drv for drv, _ in expected.values()]
        absent = invalid_derivations(paths)
        assert tarball in absent, absent
        if not expect_package_reuse:
            assert expected[("hello", "${system}")][0] in absent, absent
        if expect_package_reuse:
            assert absent == {tarball}, absent
            (old,) = [row for row in offers[earlier_invocation]["jobs"] if row["attrPath"] == ["tarball"]]
            assert old["drvPath"] != tarball
            crossed = [old if row["attrPath"] == ["tarball"] else row for row in offers[run["invocation"]]["jobs"]]
            refuse_capture(run, binding_for(run), iets, crossed, "stock release inventory mismatch")
            assert invalid_derivations(paths) == absent
        print(f"{run['invocation']}: absent before journal capture: {sorted(absent)}")

        evaluator.succeed(shlex.join([
            "${pkgs.coreutils}/bin/mkdir", "-p", run["roots"],
        ]), timeout=timeout)
        evaluator.succeed(shlex.join([
            *evaluation_env, *verifier, "capture", "${sqlite}", "${database}", iets,
            run["invocation"], binding_for(run), json.dumps(offers[run["invocation"]]["jobs"]), "--", *capture_args(run),
        ]), timeout=timeout)
        # Retain the original positions separately from the independent preview.
        rows = evaluator.succeed(shlex.join([
            "${sqlite}", "-readonly", "${database}",
            "SELECT json_array(ordinal, json(CAST(report AS TEXT))) FROM hydra_eval_reports "
            f"WHERE invocation='{run['invocation']}' AND number='0' ORDER BY length(ordinal), ordinal",
        ]), timeout=rpc_timeout)
        recorded = [json.loads(line) for line in rows.splitlines()]
        assert [i for i, _ in recorded] == [str(i) for i in range(len(expected))], recorded
        assert selected_reports(run, "\n".join(json.dumps(row) for _, row in recorded)) == expected
        offers[run["invocation"]]["order"] = [row["attrPath"] for _, row in recorded]
        receipt = observe(run)
        observed = {tuple(job["name"]): (job["drvPath"], job["outputs"]) for job in receipt["jobs"]}
        assert observed == expected, (observed, expected)
        assert invalid_derivations(paths) == set(), paths
        return receipt

    evaluator.succeed(f"systemctl start {rpc}", timeout=rpc_timeout)
    wait_for_journal()

    with subtest("Reject crossed capture inputs before opening a journal"):
        refuse_capture(later, binding_for(earlier), iets, [], "release invocation mismatch")
        refuse_capture(earlier, binding_for(earlier), nix_eval_jobs, [], "release command mismatch")
        refuse_capture(dict(earlier, args=later["args"]), binding_for(earlier), iets, [], "release command mismatch")
        # Even a self-consistent command and binding must match the installed pin.
        for changed in [
            dict(later, invocation=earlier_invocation, roots=earlier["roots"]),
            dict(earlier, source=later["source"]),
            dict(earlier, roots=later["roots"]),
        ]:
            refuse_capture(changed, binding_for(changed), iets, [], "release input differs from installed pin")

    def histories():
        return [evaluator.succeed(shlex.join(["${sqlite}", "-readonly", path, ".dump"]), timeout=rpc_timeout)
                for path in ("${database}", ledger)]

    with subtest("Wrong authority and out-of-order capture preserve both provisioned histories"):
        earlier_jobs = preview_release(earlier)
        later_jobs = preview_release(later)
        initial = histories()
        wrong = authority[:-1] + ("1" if authority[-1] == "0" else "0")
        for run, identity, reason in [
            (later, authority, "missing first release trigger"),
            (earlier, wrong, "journal_authority_mismatch"),
        ]:
            assert isinstance(run["invocation"], str) and isinstance(run["roots"], str)
            status, message = evaluator.execute(shlex.join([
                *evaluation_env, verifier[0], identity, "capture", "${sqlite}", "${database}", iets,
                run["invocation"], binding_for(run), json.dumps(offers[run["invocation"]]["jobs"]),
                "--", *capture_args(run),
            ]) + " 2>&1", timeout=timeout)
            assert status != 0 and reason in message, message
            assert histories() == initial
            evaluator.fail(shlex.join(["test", "-e", run["roots"]]))

    with subtest("Capture real Linux package and tarball jobs from the first-parent revision"):
        first = evaluate(earlier, earlier_jobs)

    with subtest("Capture the next pinned revision through the same evaluator service"):
        second = evaluate(later, later_jobs, expect_package_reuse=True)
        assert first["source"]["rev"] != second["source"]["rev"]
        before, after = [
            {tuple(job["name"]): job["drvPath"] for job in receipt["jobs"]}
            for receipt in (first, second)
        ]
        assert before[("tarball",)] != after[("tarball",)], (before, after)
        assert before[("hello", "${system}")] == after[("hello", "${system}")], (before, after)
        assert before[("coreutils", "${system}")] == after[("coreutils", "${system}")], (before, after)
        for crossed in [
            later,
            dict(earlier, source=later["source"]),
            dict(earlier, roots=later["roots"]),
        ]:
            controller.succeed(shlex.join([
                *verifier, "reject-source", endpoint, earlier_invocation, binding_for(crossed),
            ]), timeout=rpc_timeout)

    with subtest("A fresh remote reader recovers both original bindings after service restart"):
        evaluator.succeed(f"systemctl restart {rpc}", timeout=rpc_timeout)
        wait_for_journal()
        status, reason = controller.execute(shlex.join([verifier[0], wrong, "ready", endpoint]) + " 2>&1",
                                             timeout=rpc_timeout)
        assert status != 0 and "wrong evaluator authority" in reason, reason
        assert observe(earlier) == first
        assert observe(later) == second

    with subtest("Replay requires the independent preview even when the selected names agree"):
        offer = offers[earlier_invocation]
        jobs = offer["jobs"]
        command = [*verifier, "verify", endpoint, earlier_invocation, binding_for(earlier)]
        reversed_offer = dict(offer, jobs=jobs[::-1])
        replay = controller.succeed(shlex.join([*command, json.dumps(reversed_offer)]), timeout=rpc_timeout)
        assert json.loads(replay) == first
        order = offer["order"]
        moved = dict(offer, order=[order[1], order[0], *order[2:]])
        status, message = controller.execute(shlex.join([
            *command, json.dumps(moved),
        ]) + " 2>&1", timeout=rpc_timeout)
        assert status != 0 and "release citation mismatch" in message, message
        for changed in [
            dict(offer, binding=binding_for(later)),
            dict(offer, jobs=jobs[:-1]),
            dict(offer, jobs=[jobs[1], *jobs[1:]]),
            dict(offer, jobs=[dict(jobs[0], attrPath=["unexpected"]), *jobs[1:]]),
            dict(offer, jobs=[dict(jobs[0], drvPath=jobs[1]["drvPath"]), *jobs[1:]]),
            dict(offer, jobs=[dict(jobs[0], outputs=jobs[1]["outputs"]), *jobs[1:]]),
        ]:
            status, message = controller.execute(shlex.join([
                *command, json.dumps(changed),
            ]) + " 2>&1", timeout=rpc_timeout)
            assert status != 0 and "release inventory mismatch" in message, message

    with subtest("Later-first observation coalesces rechecks and preserves exact revision demand"):
        standing = [
            *verifier, "verify-standing", endpoint, earlier_invocation, binding_for(earlier), offer_for(earlier),
            later_invocation, binding_for(later),
        ]
        stale = dict(offers[earlier_invocation], binding=binding_for(later))
        status, message = controller.execute(shlex.join([
            *standing, json.dumps(stale),
        ]) + " 2>&1", timeout=rpc_timeout)
        assert status != 0 and "release inventory mismatch" in message, message
        controller.succeed(shlex.join([*standing, offer_for(later)]), timeout=rpc_timeout)

    source = "http://${nodes.evaluator.networking.primaryIPAddress}:${toString cachePort}"
    cache = "${cache}"
    key = "${runtime}/release.key"

    def closure(machine, store, output, *trust, extra=()):
        local = [nix, "--store", store, "--offline", *trust]
        info = [*local, "path-info", "--recursive", "--json", "--json-format", "1", "--", output, *extra]
        paths = json.loads(machine.succeed(shlex.join(info), timeout=timeout))
        assert output in paths and all(path in paths for path in extra) and len(paths) > 1
        policy = ["--sigs-needed", "1"] if trust else ["--no-trust"]
        verify = [*local, "store", "verify", "--recursive", *policy, "--", output, *extra]
        machine.succeed(shlex.join(verify), timeout=timeout)
        return {path: (item["narHash"], item["narSize"], sorted(item["references"]))
                for path, item in paths.items()}

    def objects(table):
        return [
            {"path": path, "narHash": digest, "narSize": size, "references": refs}
            for path, (digest, size, refs) in table.items()
        ]

    def verify_copy(run, evidence, *, reject=False):
        command = shlex.join([
            *verifier, "verify-copy", endpoint, run["invocation"], binding_for(run), offer_for(run),
            json.dumps(plans[run["invocation"]]), json.dumps(evidence),
        ])
        if reject:
            status, reason = controller.execute(command + " 2>&1", timeout=rpc_timeout)
            assert status != 0 and "release copy mismatch" in reason, reason
        else:
            controller.succeed(command, timeout=rpc_timeout)

    def family_command(action, database="${database}", *, last=None):
        return [*verifier, action, "${sqlite}", database, json.dumps(policy),
                json.dumps([offers[earlier_invocation], offers[later_invocation] if last is None else last])]

    with subtest("Keep discovery-only tarball evidence in the family replay"):
        previous = offers[earlier_invocation]
        current = offers[later_invocation]
        tar = ["tarball"]
        (old_tar,) = [row for row in previous["jobs"] if row["attrPath"] == tar]
        (new_tar,) = [row for row in current["jobs"] if row["attrPath"] == tar]
        assert old_tar["drvPath"] != new_tar["drvPath"]
        for crossed_preview in [
            dict(current, jobs=[old_tar if row == new_tar else row for row in current["jobs"]]),
            dict(current, order=[["unknown"] if name == tar else name for name in current["order"]]),
        ]:
            command = shlex.join(family_command("enroll", last=crossed_preview))
            status, reason = evaluator.execute(command + " 2>&1", timeout=timeout)
            assert status != 0 and "missing protected release seal or inventory mismatch" in reason, reason

    with subtest("Current preview and journal cannot replace the original release request"):
        # Vary only the accepted request in a separate, non-serving copy.
        # The supplied preview and all three physical reports still agree.
        read_request = "SELECT CAST(submission AS TEXT) FROM hydra_jobset_runs WHERE invocation=2"
        saved = json.loads(evaluator.succeed(shlex.join(["${sqlite}", "-readonly", ledger, read_request])))
        assert saved == {
            "version": 2, "binding": binding_for(later), "jobs": current["jobs"],
            "selection": [[[name, "${system}"], "out"] for name in ("hello", "coreutils")],
        }
        changed_jobs = [old_tar if row == new_tar else row for row in saved["jobs"]]
        legacy = source_for(later)
        for label, submission in [
            ("tarball", json.dumps(dict(saved, jobs=changed_jobs))),
            ("selection", json.dumps(dict(saved, selection=saved["selection"][:1]))),
            ("unchecked", json.dumps(dict(saved, version=1))),
            ("legacy", legacy),
        ]:
            isolated = "${runtime}/" + label + ".sqlite"
            evaluator.succeed(shlex.join(["${sqlite}", ledger, ".backup " + isolated + ".runs"]))
            update = f"UPDATE hydra_jobset_runs SET submission=X'{submission.encode().hex()}' WHERE invocation=2"
            evaluator.succeed(shlex.join(["${sqlite}", isolated + ".runs", update]))
            command = shlex.join(family_command("enroll", isolated))
            status, reason = evaluator.execute(command + " 2>&1", timeout=timeout)
            assert status != 0 and "missing protected release seal or inventory mismatch" in reason, reason

    with subtest("Register four selected intents against the reopened triggers and protected journal"):
        # Enroll requires an empty registry. Reversing only the preview rows
        # must leave every later dispatch and release descriptor unchanged.
        enrollment = family_command("enroll", last=dict(current, jobs=current["jobs"][::-1]))
        assignments = json.loads(evaluator.succeed(shlex.join(enrollment), timeout=timeout))
        assert [(a["name"], a["request"], a["generation"]) for a in assignments] == [
            ([name, "${system}"], i + 1, 0)
            for i, name in enumerate(["hello", "coreutils", "hello", "coreutils"])
        ]

    evaluator.succeed("systemctl start hydra-release-worker", timeout=rpc_timeout)
    evaluator.wait_for_open_port(${toString workerPort}, timeout=rpc_timeout)
    successes = {}

    def realize(run, rebuild, package="hello"):
        receipt = observe(run)
        name = [package, "${system}"]
        (assigned,) = [a for a in assignments if a["name"] == name
                       and a["built"]["binding"] == binding_for(run)]
        ((ordinal, job),) = [(i, row) for i, row in enumerate(receipt["jobs"]) if row["name"] == name]
        drv = job["drvPath"]
        output = job["outputs"]["out"]
        assert assigned["built"] == {"binding": binding_for(run), "retry": 0, "ordinal": ordinal,
                                     "drvPath": drv, "artifact": output}
        # Capture checked this complete preview against the installed stock Nix oracle.
        (preview,) = [row for row in offers[run["invocation"]]["jobs"] if row["attrPath"] == name]
        assert (preview["drvPath"], preview["outputs"]["out"]) == (drv, output)
        if package == "hello":
            assert invalid_derivations([output]) == (set() if rebuild else {output})
        request = assigned["request"]
        status, reply = evaluator.execute(shlex.join([
            *family_command("dispatch"), str(request),
        ]), timeout=timeout)
        if status != 0:
            # Inspect the failed attempt without driving it again. Keep the
            # descriptors, release inputs and receipt payloads out of the log.
            query = """
                SELECT r.request_id, r.generation, g.operation, g.assignment, g.slot_held,
                       l.state AS launch, r.state AS outcome, r.winning_operation,
                       length(r.success_reference) AS receipt_bytes
                  FROM hydra_reserved_evidenced_requests r
                  LEFT JOIN hydra_reserved_evidenced_grants g USING (request_id, generation)
                  LEFT JOIN hydra_evidenced_worker_launches l USING (request_id, generation, assignment)
                 ORDER BY r.request_id, r.generation, g.operation
            """
            for command in [
                shlex.join(["${sqlite}", "-readonly", "-header", ledger, query]),
                "journalctl -u hydra-release-worker -n 20 --no-pager -o cat | cut -c1-240",
                f"set -a; source {env_file}; {nix} --store daemon store verify --recursive -- {shlex.quote(output)}",
            ]:
                code, detail = evaluator.execute(command + " 2>&1", timeout=rpc_timeout)
                print(f"Dispatch {request} diagnostics ({code}): {detail}", flush=True)
            raise AssertionError(f"Release dispatch {request} failed with exit code {status}")
        dispatched = json.loads(reply)
        assert dispatched == assigned
        successes[assigned["request"]] = dispatched
        if rebuild:
            # The later worker may reuse the result. Independently force
            # Nix to rebuild it and compare with the existing output.
            command = [nix, "--store", "daemon", "--offline", "build", "--no-link", "--json",
                       "--no-substitute", "--rebuild", "--", drv + "^out"]
            (built,) = json.loads(evaluator.succeed(shlex.join(command), timeout=timeout))
            assert built["drvPath"] == drv and built["outputs"] == {"out": output}, built
        return output, closure(evaluator, "daemon", output), dispatched["built"]

    def transfer(run, output, expected, proof):
        invocation = run["invocation"]
        directory = f"{cache}/{invocation}"
        origin = f"{source}/{invocation}"
        root = f"/var/lib/receiver-{invocation}"
        store = f"local?root={root}"
        evaluator.succeed(shlex.join([nix, "copy", "--from", "daemon", "--to",
                                      f"file://{directory}?secret-key={key}", "--", output]), timeout=timeout)
        evaluator.succeed("systemctl start hydra-release-cache")
        controller.wait_until_succeeds(shlex.join([
            "${pkgs.curl}/bin/curl", "-fsS", "--max-time", "5", origin + "/nix-cache-info",
        ]), timeout=rpc_timeout)
        status, reason = controller.execute(shlex.join([
            nix, "--store", origin, "--option", "trusted-public-keys", "",
            "store", "verify", "--no-contents", "--sigs-needed", "1", output,
        ]) + " 2>&1", timeout=timeout)
        assert status != 0 and "is untrusted" in reason, reason
        assert not controller.succeed(shlex.join([nix, "--store", store, "path-info", "--all"])).strip()
        trust = ["--option", "trusted-public-keys", public]
        controller.succeed(shlex.join([nix, *trust, "copy", "--from", origin, "--to", store, "--", output]),
                           timeout=timeout)
        evaluator.succeed("systemctl stop hydra-release-cache")
        actual = closure(controller, store, output, *trust)
        assert actual == expected
        plan = {**plans[invocation], "receiver": store}
        evidence = {"plan": plan, "built": proof, "origin": objects(expected), "received": objects(actual)}
        verify_copy(run, evidence)
        greeting = controller.succeed(shlex.join(["chroot", root, output + "/bin/hello"]))
        assert greeting == "Hello, world!\n", greeting
        print(f"{run['source']['rev']} verified {len(expected)} paths for {output} in {store}", flush=True)

        return evidence

    with subtest("Rebuild the journaled hello and verify two independent signed transfers"):
        evaluator.succeed(f"umask 077; {nix} key generate-secret --key-name release > {key}")
        public = evaluator.succeed(f"{nix} key convert-secret-to-public < {key}").strip()
        original = realize(earlier, False)
        first_copy = transfer(earlier, *original)
        repeated = realize(later, True)
        assert repeated[:2] == original[:2]
        second_copy = transfer(later, *repeated)
        # Both pins export the same drv, output and closure. Change just
        # the protected source binding of the otherwise valid later copy.
        assert first_copy["built"]["binding"] != second_copy["built"]["binding"]
        crossed = {**second_copy["built"], "binding": first_copy["built"]["binding"]}
        verify_copy(later, {**second_copy, "built": crossed}, reject=True)
        for field in ("epoch", "rank"):
            changed = {**second_copy["plan"], field: second_copy["plan"][field] + 1}
            verify_copy(later, {**second_copy, "plan": changed}, reject=True)
        received = second_copy["received"]
        altered = [{**received[0], "narSize": received[0]["narSize"] + 1}, *received[1:]]
        verify_copy(later, {**second_copy, "received": altered}, reject=True)
        # Equality alone misses an omitted dependency in both tables.
        root = second_copy["built"]["artifact"]
        missing = next(ref for row in received if row["path"] == root
                       for ref in row["references"] if ref != root)
        short = [row for row in received if row["path"] != missing]
        verify_copy(later, {**second_copy, "origin": short, "received": short}, reject=True)

    with subtest("Rank the two families at a single signed receiver after cache shutdown"):
        tools = realize(earlier, False, "coreutils")
        assert realize(later, False, "coreutils")[:2] == tools[:2]
        evaluator.succeed("systemctl stop hydra-release-worker", timeout=rpc_timeout)
        charged = evaluator.succeed(shlex.join([
            "${sqlite}", "-readonly", ledger,
            "SELECT request_id, generation, assignment, slot_held, state "
            "FROM hydra_reserved_evidenced_grants JOIN hydra_evidenced_worker_launches "
            "USING (request_id, generation, assignment) ORDER BY request_id",
        ]), timeout=rpc_timeout).splitlines()
        assert len(charged) == 4
        for request, row in enumerate(charged, 1):
            fields = row.split("|")
            assert fields[:4] == [str(request), "0", "0", "1"], charged
            assert fields[4] in ("claimed", "retired-claimed"), charged
        roots = [original[0], tools[0]]
        assert roots[0] != roots[1]
        expected = closure(evaluator, "daemon", roots[0], extra=roots[1:])
        assert expected == {**original[1], **tools[1]}
        origin = source + "/family"
        evaluator.succeed(shlex.join([nix, "copy", "--from", "daemon", "--to",
                                      f"file://{cache}/family?secret-key={key}", "--", *roots]), timeout=timeout)
        evaluator.succeed("systemctl start hydra-release-cache")
        controller.wait_until_succeeds(shlex.join([
            "${pkgs.curl}/bin/curl", "-fsS", "--max-time", "5", origin + "/nix-cache-info",
        ]), timeout=rpc_timeout)
        assert not controller.succeed(shlex.join([nix, "--store", family_store, "path-info", "--all"])).strip()
        trust = ["--option", "trusted-public-keys", public]
        controller.succeed(shlex.join([nix, *trust, "copy", "--from", origin, "--to", family_store, "--", *roots]),
                           timeout=timeout)
        evaluator.succeed("systemctl stop hydra-release-cache")
        # The driver excludes other writers and GC. Check that the directory
        # and database still identify the same files across observation and use.
        def identity():
            return controller.succeed("stat -Lc '%d:%i' /var/lib/receiver-family{,/nix/var/nix/db/db.sqlite}")

        before_read = identity()
        actual = closure(controller, family_store, roots[0], *trust, extra=roots[1:])
        assert actual == expected
        builds = [successes[i] for i in range(1, 5)]
        evidence = {"builds": builds, "receiver": family_store, "epoch": 1,
                    "origin": objects(expected), "received": objects(actual)}

        def release(data, database="${database}"):
            return shlex.join([*family_command("release", database), json.dumps(data, separators=(",", ":"))])

        winning = json.loads(evaluator.succeed(release(evidence), timeout=timeout))
        assert winning == builds[2:], winning
        print("Winning release", [(a["name"], a["request"], a["built"]["ordinal"]) for a in winning])

        def altered_root(table):
            return [dict(row, narSize=row["narSize"] + 1) if row["path"] == roots[0] else row
                    for row in table]

        # Keep both roots, all edges and every worker receipt. The assembly
        # sees only paths and references, so the copy check must catch this.
        dependencies = sorted({
            ref for row in evidence["received"] if row["path"] in roots
            for ref in row["references"] if ref not in roots
        })
        assert dependencies, actual
        changed_dependency = [
            dict(row, narSize=row["narSize"] + 1) if row["path"] == dependencies[0] else row
            for row in evidence["received"]
        ]
        for changed, reason in [
            (dict(evidence, received=changed_dependency), "joint closure mismatch"),
            (dict(evidence, origin=altered_root(evidence["origin"]), received=altered_root(evidence["received"])),
             "worker and receiver artifacts disagree"),
            (dict(evidence, builds=builds[:3] + [builds[1]]), "build is not the original assigned result"),
            (dict(evidence, received=second_copy["received"]), "joint closure mismatch"),
        ]:
            status, message = evaluator.execute(release(changed) + " 2>&1", timeout=timeout)
            assert status != 0 and reason in message, message

        # Swap only the worker reference in an isolated, non-serving
        # snapshot. Both jobs cite the same derivation and output.
        crossed = "${runtime}/crossed.sqlite"
        evaluator.succeed(shlex.join(["${sqlite}", ledger, ".backup " + crossed + ".runs"]))
        evaluator.succeed(shlex.join([
            "${sqlite}", crossed + ".runs",
            "UPDATE hydra_reserved_evidenced_requests SET success_reference = "
            "(SELECT success_reference FROM hydra_reserved_evidenced_requests WHERE request_id='1') "
            "WHERE request_id='3'",
        ]))
        status, message = evaluator.execute(release(evidence, crossed) + " 2>&1", timeout=timeout)
        assert status != 0 and "missing exact release worker receipt" in message, message
        assert identity() == before_read
  '';
}
