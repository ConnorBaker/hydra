{
  system,
  nixpkgs,
  web,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  project = "lean-fixture";
  runtimeDirectory = "hydra-jobset-gateway-test";
  stateDirectory = "/run/${runtimeDirectory}";
  releaseGate = "${stateDirectory}/release.nix";
  webPort = 3000;
  gatewayPort = 8089;

  jobs = pkgs.writeText "gateway-jobs.nix" ''
    { system, builder, artifact, gate ? null }:
    {
      ci = {
        job = derivation {
          name = "hydra-gateway-" + artifact;
          inherit system builder artifact;
          allowSubstitutes = false;
          args = [ "-c" "echo \"building $artifact\" >&2; printf '%s\\n' \"$artifact\" > \"$out\"" ];
        };
      } // (if gate == null then { } else {
        waitForVerification = assert import gate == "release"; { };
      });
    }
  '';

  jobset = name: artifact: gated: {
    inherit project name;
    enabled = true;
    source = toString jobs;
    selections = [
      {
        name = [
          "ci"
          "job"
        ];
        output = "out";
      }
    ];
    evaluationArgs = [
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
      "builder"
      ''builtins.storePath "${pkgs.bash}" + "/bin/bash"''
      "--argstr"
      "artifact"
      artifact
    ]
    ++ pkgs.lib.optionals gated [
      "--argstr"
      "gate"
      releaseGate
    ];
  };

  config = pkgs.writeText "jobset-gateway-test.json" (
    builtins.toJSON {
      localBuildLogs = true;
      jobsets = [
        (jobset "gated" "first-artifact" true)
        (jobset "other" "second-artifact" false)
      ];
    }
  );
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-jobset-gateway";

  nodes.server = {
    virtualisation = {
      memorySize = 3072;
      writableStore = true;
      additionalPaths = [ pkgs.bash ];
    };
    # Iets reserves a demand-paged evaluator stack.
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      substitute = false;
      keep-build-log = true;
    };

    systemd.services.hydra-jobset-gateway-test = {
      wantedBy = [ "multi-user.target" ];
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      environment = {
        HYDRA_WEB_STATE_DIR = stateDirectory;
        TMPDIR = stateDirectory;
        IETS_CACHE = "false";
      };
      serviceConfig = {
        Type = "exec";
        ExecStart = "${web}/bin/hydra-web ${config} ${toString webPort} ${toString gatewayPort}";
        RuntimeDirectory = runtimeDirectory;
      };
    };
  };

  testScript = ''
    import json
    import re
    import shlex
    from datetime import timedelta
    from html import unescape
    from urllib.parse import urljoin

    timeout = timedelta(seconds=60)
    web_url = "http://127.0.0.1:${toString webPort}"
    project = "${project}"
    gate = "${releaseGate}"
    curl = "${pkgs.curl}/bin/curl"
    jq = "${pkgs.jq}/bin/jq"

    def path(name):
        return f"/jobset/{project}/{name}"

    def request_command(route, *args, accept="application/json"):
        return shlex.join([
            curl, "--fail-with-body", "--silent", "--show-error", "--max-time", "15",
            "--header", f"Accept: {accept}", *args, f"{web_url}{route}",
        ])

    def request(route, *args, accept="application/json"):
        return server.succeed(request_command(route, *args, accept=accept), timeout=timeout)

    def links(page, route):
        return {urljoin(web_url + route, href) for href in re.findall(r'<a\b[^>]*\shref="([^"]+)"', page)}

    def detail(name):
        row = json.loads(request(path(name)))
        assert (row["project"], row["name"]) == (project, name), row
        return row

    def trigger(name):
        page = request(path(name), accept="text/html")
        field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', page)
        assert field is not None, page
        redirect = request(
            path(name), "--header", f"Origin: {web_url}",
            "--referer", f"{web_url}{path(name)}", "--data-urlencode", f"triggerId={field[1]}",
            "--output", "/dev/null", "--write-out", "%{http_code} %{redirect_url}",
            accept="text/html",
        ).strip()
        assert redirect == f"303 {web_url}{path(name)}", redirect

    def verify_build(run, expected_contents):
        (build,) = run["builds"]
        assert build["selection"] == {"name": ["ci", "job"], "output": "out"}, build
        assert build["status"] == "succeeded", build
        artifact = build["outputPath"]
        assert artifact.startswith("/nix/store/"), build
        server.succeed(shlex.join([
            "${pkgs.nix}/bin/nix-store", "--check-validity", "--", artifact,
        ]), timeout=timeout)
        contents = server.succeed(shlex.join(["${pkgs.coreutils}/bin/cat", artifact]), timeout=timeout)
        assert contents == expected_contents + "\n", build

    def wait_for_run(name, condition):
        check = shlex.join([jq, "-e", condition])
        server.wait_until_succeeds(f"{request_command(path(name))} | {check}", timeout=timeout)
        return detail(name)["latest"]

    def check_timing(sample, *, complete):
        assert type(sample["startedAtMs"]) is int, sample
        if complete:
            # Wall time can move backwards. Only the monotonic interval measures duration.
            assert type(sample["finishedAtMs"]) is int, sample
            assert type(sample["elapsedMs"]) is int and sample["elapsedMs"] >= 0, sample
        else:
            assert sample["finishedAtMs"] is None and sample["elapsedMs"] is None, sample

    def successful_run(name, expected_contents, *, after=None):
        condition = '.latest.status == "succeeded"'
        if after is not None:
            condition += f" and .latest.id > {after}"
        run = wait_for_run(name, condition)
        assert run["evaluation"]["status"] == "succeeded", run
        verify_build(run, expected_contents)
        for sample in (run["timing"], run["evaluationTiming"], run["builds"][0]["timing"]):
            check_timing(sample, complete=True)
        html = request(path(name), accept="text/html")
        assert "Latest evaluation run" in html and f"Run {run['id']}" in html, html
        assert "ci.job" in html and "succeeded" in html.lower(), html
        # Follow the links rendered by the Perl UI. The selection token is opaque.
        handle = f"{detail(name)['epoch']}/{run['id']}"
        run_path = f"{path(name)}/run/{handle}"
        build_prefix = f"{path(name)}/build/{handle}/"
        assert web_url + run_path in links(html, path(name)), html
        (build_url,) = [url for url in links(html, path(name)) if url.startswith(web_url + build_prefix)]
        run_page = request(run_path, accept="text/html")
        assert build_url in links(run_page, run_path), run_page
        assert "Observed run time" in run_page and "Observed evaluation time" in run_page, run_page
        build_path = build_url.removeprefix(web_url)
        build_page = request(build_path, accept="text/html")
        assert "Build steps" in build_page and "ci.job" in build_page, build_page
        assert "Observed build time" in build_page and "Finished " in build_page, build_page
        assert build_url + "#tabs-steps" in links(build_page, build_path), build_page
        (build,) = run["builds"]
        assert build["outputPath"] in build_page, build_page
        steps = re.findall(
            r'<a\s+href="([^"]+)">#([0-9]+)</a>\s*<span>([^<]*)</span>\s*</td>\s*'
            r'<td\b[^>]*><code>([^<]*)</code>', build_page,
        )
        expected = [(f"{build_url}/step/{n}", str(n), row["kind"], row["subject"])
                    for n, row in enumerate(build.get("activities") or [], start=1)]
        assert [(urljoin(build_url, url), n, kind, unescape(subject))
                for url, n, kind, subject in steps] == expected, build_page
        assert json.loads(request(run_path)) == run
        assert json.loads(request(build_path)) == build
        return run["id"], run_path, build_path

    server.start()
    server.wait_for_unit("nix-daemon.socket", timeout=timeout)
    server.wait_for_unit("hydra-jobset-gateway-test.service", timeout=timeout)
    server.wait_for_open_port(${toString gatewayPort}, addr="127.0.0.1", timeout=timeout)
    server.wait_for_open_port(${toString webPort}, addr="127.0.0.1", timeout=timeout)
    server.succeed(shlex.join(["${pkgs.coreutils}/bin/mkfifo", gate]), timeout=timeout)

    with subtest("The Perl UI lists two configured Lean jobsets"):
        listing = json.loads(request("/"))["jobsets"]
        assert {(row["project"], row["name"]) for row in listing} == {
            (project, "gated"), (project, "other"),
        } and len(listing) == 2, listing
        index = request("/", accept="text/html")
        assert "Projects" in index and "Reported builds" in index, index
        assert all(web_url + path(name) in links(index, "/") for name in ("gated", "other")), index
        project_path = f"/project/{project}"
        assert web_url + project_path in links(index, "/"), index
        project_page = request(project_path, accept="text/html")
        for name in ("gated", "other"):
            assert web_url + path(name) in links(project_page, project_path), project_page
            assert detail(name).get("latest") is None
            assert "Evaluate jobset" in request(path(name), accept="text/html")
        # Follow the configured job before any evaluation has produced a build.
        other = path("other")
        configured = links(request(other, accept="text/html"), other)
        (job_url,) = [url for url in configured if url.startswith(web_url + "/job/")]
        job_path = job_url.removeprefix(web_url)
        cold = json.loads(request(job_path))
        assert cold["job"] == ["ci", "job"] and cold["configured"] == ["out"], cold
        assert (cold["history"]["project"], cold["history"]["name"]) == (project, "other"), cold
        assert cold["rows"] == [], cold
        server.succeed(
            "! systemctl is-active --quiet postgresql.service && "
            "! systemctl is-active --quiet hydra-evaluator.service",
            timeout=timeout,
        )

    with subtest("The browser trigger preserves the run identity through evaluation and build"):
        trigger("gated")
        running = wait_for_run("gated",
            '.latest.status == "running" and .latest.evaluation.status == "running" '
            'and .latest.builds[0].status == "succeeded"'
        )
        verify_build(running, "first-artifact")
        # The gate holds evaluation open after this build has completed.
        check_timing(running["timing"], complete=False)
        check_timing(running["evaluationTiming"], complete=False)
        check_timing(running["builds"][0]["timing"], complete=True)
        queue = json.loads(request("/status?view=queue"))
        (evaluation,) = queue["rows"]
        assert evaluation["name"] == "gated" and evaluation["runId"] == running["id"], queue
        assert evaluation["status"] == "running" and "selection" not in evaluation, queue
        assert not json.loads(request("/status?view=running"))["rows"]
        assert detail("other").get("latest") is None
        release = shlex.quote('"release"')
        server.succeed(f"printf '%s\\n' {release} > {shlex.quote(gate)}", timeout=timeout)
        gated_id, _, _ = successful_run("gated", "first-artifact")
        assert gated_id == running["id"], (gated_id, running)

    with subtest("The other jobset keeps its own work and artifact"):
        trigger("other")
        first, old_run, old_build = successful_run("other", "second-artifact")
        assert detail("gated")["latest"]["id"] == gated_id

    with subtest("A fresh local realization reports a closed build activity"):
        (artifact,) = json.loads(request(old_run))["builds"]
        assert any(
            row["kind"] == "build" and row["subject"] == artifact["derivationPath"]
            and row["closed"] and row.get("status") is None
            for row in artifact["activities"]
        ), artifact

    with subtest("The local store supplies the configured build and step logs"):
        index = next(i for i, row in enumerate(artifact["activities"])
                     if row["kind"] == "build" and row["subject"] == artifact["derivationPath"])
        step_path = f"{old_build}/step/{index + 1}"
        observed = json.loads(request(step_path))
        assert observed == artifact["activities"][index] and observed["closed"], observed
        assert type(observed["observedElapsedMs"]) is int and observed["observedElapsedMs"] >= 0, observed
        for route, step in (
            (old_build, None),
            (step_path, {"ordinal": index, "subject": artifact["derivationPath"]}),
        ):
            page = request(route, accept="text/html")
            (log_url,) = [url for url in links(page, route) if url.startswith(web_url + route + "/log")]
            log_path = log_url.removeprefix(web_url)
            log = json.loads(request(log_path))
            assert log["key"] == {
                "project": project, "name": "other", "epoch": old_run.split("/")[-2],
                "id": first, "selection": artifact["selection"], "step": step,
            }, log
            assert log["derivationPath"] == artifact["derivationPath"]
            assert log["source"] == "local-store" and log["truncated"] is False
            assert "building second-artifact" in log["text"]
            assert "building second-artifact" in request(log_path, accept="text/html")

    with subtest("Evaluation history keeps the original run and build after a later trigger"):
        previous = json.loads(request(old_run))
        trigger("other")
        second, new_run, new_build = successful_run("other", "second-artifact", after=first)
        route = path("other")
        history = route + "/runs"
        assert web_url + history in links(request(route, accept="text/html"), route)
        page = json.loads(request(history))
        handles = page["runs"]
        assert page["after"] == 0 and page["next"] is None and page["through"] == handles[-1], page
        assert [row["id"] for row in handles] == [first, second], handles
        entries = links(request(history, accept="text/html"), history)
        assert {web_url + old_run, web_url + new_run} <= entries, entries
        assert web_url + old_build in links(request(old_run, accept="text/html"), old_run)
        assert json.loads(request(old_run)) == previous
        assert json.loads(request(old_build)) == previous["builds"][0]
        status = f"/status?view=builds&project={project}&jobset=other"
        latest = links(request(status, accept="text/html"), status)
        assert web_url + new_build in latest and web_url + old_build not in latest, latest

    with subtest("Build history includes the previous run while latest builds omit it"):
        across = status + "&history=1"
        catalog = json.loads(request(across))
        assert catalog["source"] == "direct" and catalog["next"] is None, catalog
        assert [(row["runId"], row["epoch"]) for row in catalog["rows"]] == [
            (handle["id"], handle["epoch"]) for handle in reversed(handles)
        ], catalog
        entries = links(request(across, accept="text/html"), across)
        for run, build in ((new_run, new_build), (old_run, old_build)):
            assert {web_url + run, web_url + build, web_url + build + "#tabs-steps"} <= entries, entries

    with subtest("Compare the two retained evaluations in the chosen order"):
        base, target = [f"{row['epoch']}-{row['id']}" for row in reversed(handles)]
        route = f"{history}?base={base}&target={target}"
        comparison = json.loads(request(route))
        assert (comparison["base"]["id"], comparison["target"]["id"]) == (second, first), comparison
        (row,) = comparison["rows"]
        assert row["selection"] == artifact["selection"] and row["derivationComparison"] == "same", row
        destinations = links(request(route, accept="text/html"), route)
        for destination in (old_run, new_run, old_build, new_build):
            assert web_url + destination in destinations, destinations

    with subtest("Project status and job history link to the observed runs"):
        project_page = request(project_path, accept="text/html")
        assert web_url + new_run in links(project_page, project_path), project_page
        assert project_page.count("1 succeeded") == 2, project_page
        assert job_url in destinations, destinations
        job = json.loads(request(job_path))
        assert job["job"] == cold["job"] and job["configured"] == cold["configured"], job
        assert [row["handle"] for row in job["rows"]] == handles, job
        job_links = links(request(job_path, accept="text/html"), job_path)
        for destination in (old_run, new_run, old_build, new_build):
            assert web_url + destination in job_links, job_links
        queue = request("/queue-summary", accept="text/html")
        assert web_url + new_run in links(queue, "/queue-summary"), queue

    with subtest("Search and latest steps link to the current build"):
        search = "/search?query=CI.JOB"
        results = links(request(search, accept="text/html"), search)
        assert web_url + new_build in results and web_url + old_build not in results, results
        steps = links(request("/steps", accept="text/html"), "/steps")
        assert web_url + new_build + "#tabs-steps" in steps, steps
        assert web_url + old_build + "#tabs-steps" not in steps, steps

    with subtest("Machine and runner pages describe the local jobset service"):
        machines = json.loads(request("/machines"))
        runner = json.loads(request("/queue-runner-status"))
        assert machines["mode"] == runner["mode"] == "local", (machines, runner)
        assert runner["configured"] == runner["observed"] == 2, runner
        topology = {"evaluation": "tool", "realization": "store", "placement": "direct"}
        assert machines["topology"] == runner["topology"] == topology, (machines, runner)
        assert machines["machines"] == [], machines
        inventory = request("/machines", accept="text/html")
        assert "No external Hydra executors are configured" in inventory and "<table" not in inventory, inventory
        assert "Iets on demand" in inventory and "Nix store" in inventory, inventory
        overview = request("/queue-runner-status", accept="text/html")
        assert "Shared slot limits" not in overview and "<h2>Latest runs</h2>" in overview, overview
        assert runner["unavailable"] == runner["withoutRun"] == 0, runner

    with subtest("The plain launcher reaps its gated evaluator on TERM"):
        server.succeed(shlex.join([
            "${pkgs.coreutils}/bin/env", "TMPDIR=${stateDirectory}", "${pkgs.python3}/bin/python3",
            "${./jobset-gateway-shutdown.py}", "${web}/bin/hydra-web",
        ]), timeout=timeout)
  '';
}
