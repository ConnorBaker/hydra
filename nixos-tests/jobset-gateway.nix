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
          args = [ "-c" "printf '%s\\n' \"$artifact\" > \"$out\"" ];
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

    def successful_run(name, expected_contents):
        run = wait_for_run(name, '.latest.status == "succeeded"')
        assert run["evaluation"]["status"] == "succeeded", run
        verify_build(run, expected_contents)
        html = request(path(name), accept="text/html")
        assert "Latest evaluation run" in html and f"Run {run['id']}" in html, html
        assert "ci.job" in html and "succeeded" in html.lower(), html
        return run["id"]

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
        assert "Jobsets" in index and all(path(name) in index for name in ("gated", "other")), index
        for name in ("gated", "other"):
            assert detail(name).get("latest") is None
            assert "Evaluate jobset" in request(path(name), accept="text/html")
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
        assert detail("other").get("latest") is None
        release = shlex.quote('"release"')
        server.succeed(f"printf '%s\\n' {release} > {shlex.quote(gate)}", timeout=timeout)
        gated_id = successful_run("gated", "first-artifact")
        assert gated_id == running["id"], (gated_id, running)

    with subtest("The other jobset keeps its own work and artifact"):
        trigger("other")
        successful_run("other", "second-artifact")
        assert detail("gated")["latest"]["id"] == gated_id

    with subtest("The plain launcher reaps its gated evaluator on TERM"):
        server.succeed(shlex.join([
            "${pkgs.coreutils}/bin/env", "TMPDIR=${stateDirectory}", "${pkgs.python3}/bin/python3",
            "${./jobset-gateway-shutdown.py}", "${web}/bin/hydra-web",
        ]), timeout=timeout)
  '';
}
