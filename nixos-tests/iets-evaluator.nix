{
  system,
  nixpkgs,
  iets,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  jobset = ./iets-jobs.nix;
  generatedDerivationJob = ./generated-derivation.nix;
  experimentalFeatures = [
    "nix-command"
    "ca-derivations"
    "dynamic-derivations"
  ];
  streamProbe = pkgs.writeShellScript "hydra-iets-stream-probe" ''
    set -eu
    test "$1" = eval-jobs
    exec 3<> "$3"
    printf '%s\n' "$$" > "$4"
    case "$2" in
      late-failure)
        ${pkgs.coreutils}/bin/timeout --foreground --kill-after=1s 5s \
          ${pkgs.coreutils}/bin/head -c 262144 /dev/zero >&2
        printf '%s\n' '{"attrPath":["ready"],"drvPath":"ready.drv","outputs":{"out":null}}'
        ;;
      invalid-report)
        printf '%s\n' '{invalid JSON'
        ;;
      callback-failure)
        printf '%s\n' '{"attrPath":["ready"],"drvPath":"ready.drv","outputs":{"out":null}}'
        ;;
      *) exit 2 ;;
    esac
    IFS= read -r -t 20 receipt <&3
    test "$2" = late-failure
    test "$receipt" = received
    printf '%s\n' 'intentional late failure' >&2
    exit 7
  '';
  evalArgs = [
    "--option"
    "allow-import-from-derivation"
    "false"
    "--argstr"
    "system"
    system
    "--arg"
    "builder"
    ''builtins.storePath "${pkgs.bash}" + "/bin/bash"''
  ];
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-iets-evaluator";

  nodes.machine = {
    virtualisation.memorySize = 2048;
    # Iets reserves a 4 GiB demand-paged virtual stack for each evaluator.
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.settings.experimental-features = experimentalFeatures;
    virtualisation.additionalPaths = [
      iets
      jobset
      generatedDerivationJob
      leanPrograms.hydra-check-iets-reports
      leanPrograms.hydra-run
      pkgs.bash
      streamProbe
    ];
    environment.etc."iets-evaluator/nix.conf".text = ''
      experimental-features = ${builtins.concatStringsSep " " experimentalFeatures}
    '';
  };

  testScript = ''
    import json
    import os
    import shlex
    from datetime import timedelta
    from pathlib import Path

    timeout = timedelta(seconds=90)
    machine.wait_for_unit("nix-daemon.socket", timeout=timeout)
    report_dir = "/run/hydra-iets"
    machine.succeed(f"mkdir -p {report_dir}")
    args = shlex.join(${builtins.toJSON evalArgs})
    evaluator_env = (
        "NIX_CONF_DIR=/etc/iets-evaluator NIX_USER_CONF_FILES= "
        "IETS_NIX_FALLBACK=never IETS_CACHE=false "
    )
    env = f"{evaluator_env}NIX_CONFIG= "
    iets = "${pkgs.lib.getExe iets}"
    nix = "${pkgs.nix}/bin/nix"
    nix_store = "${pkgs.nix}/bin/nix-store"
    machine.wait_until_succeeds(
        f"{env}{nix_store} --store daemon --check-validity ${pkgs.bash}", timeout=timeout,
    )
    # The VM store can contain locally built, unsigned Bash dependencies.
    signing_key = f"{report_dir}/builder-signing-key"
    machine.succeed(
        f"umask 077; {env}{nix} key generate-secret --key-name hydra-builder-fixture > {signing_key}"
    )
    public_key = machine.succeed(f"{env}{nix} key convert-secret-to-public < {signing_key}").strip()
    machine.succeed(
        f"{env}{nix} --store daemon store sign --recursive --key-file {signing_key} ${pkgs.bash}"
    )
    machine.succeed(f"${pkgs.coreutils}/bin/rm {signing_key}")
    builder_config = shlex.quote(f"substitute = false\nbuilders =\nextra-trusted-public-keys = {public_key}")
    eval_options = "--impure --workers 1 --meta --constituents --force-recurse --show-input-drvs --eval-store daemon"
    build_options = "--store daemon --extra-experimental-features nix-command build --no-link --json --option substitute false"
    derivations_path = f"{report_dir}/derivations.json"

    with subtest("Deliver a report before exit and clean up aborted streams"):
        machine.succeed(f"${pkgs.coreutils}/bin/mkfifo {report_dir}/report-ack")
        machine.succeed(
            f"${pkgs.coreutils}/bin/timeout --kill-after=1s 15s "
            f"${pkgs.lib.getExe leanPrograms.hydra-check-iets-reports} --stream-probe ${streamProbe} {report_dir}"
        )
        for mode in ("invalid-report", "callback-failure"):
            machine.succeed(
                f'pid=$(cat {report_dir}/{mode}.pid) && test -n "$pid" && ! kill -0 "$pid"'
            )

    with subtest("Stage an admitted derivation and build in a separate store before evaluation finishes"):
        handoff_dir = f"{report_dir}/handoff"
        machine.succeed(f"mkdir -p {handoff_dir}")
        machine.succeed(f"${pkgs.coreutils}/bin/mkfifo {handoff_dir}/release.nix")
        machine.succeed(
            "${pkgs.systemd}/bin/systemd-run --unit=hydra-iets-handoff --wait --pipe --collect "
            "--property=RuntimeMaxSec=60s --property=TimeoutStopSec=2s "
            f"${pkgs.coreutils}/bin/env {evaluator_env}NIX_CONFIG={builder_config} "
            f"${pkgs.lib.getExe leanPrograms.hydra-check-iets-reports} --store-handoff {handoff_dir} {iets} "
            f"{nix_store} {nix} {eval_options} --gc-roots-dir {handoff_dir}/roots {args} ${jobset}"
        )

    with subtest("Observe a fresh named output and its closure before Iets finishes discovery"):
        machine.succeed(
            f"{env}{iets} nix --store daemon derivation show --recursive --file ${jobset} {args} ci.job "
            f"> {derivations_path}",
            timeout=timeout,
        )
        early_dir = f"{report_dir}/early"
        machine.succeed(f"mkdir -p {early_dir}")
        machine.succeed(f"${pkgs.coreutils}/bin/mkfifo {early_dir}/release.nix")
        isolated_store = f"local?root={early_dir}/isolated"
        known_path = machine.succeed(
            f"{env}{nix_store} --store {shlex.quote(isolated_store)} --add ${jobset}"
        ).strip()
        machine.succeed(
            "${pkgs.systemd}/bin/systemd-run --unit=hydra-iets-early --wait --pipe --collect "
            "--property=RuntimeMaxSec=30s --property=TimeoutStopSec=2s "
            f"${pkgs.coreutils}/bin/env {env}"
            f"${pkgs.lib.getExe leanPrograms.hydra-check-iets-reports} --early-realization {early_dir} {iets} "
            f"{nix_store} {nix} {derivations_path} {shlex.quote(isolated_store)} {shlex.quote(known_path)} "
            f"{eval_options} "
            f"--gc-roots-dir {early_dir}/roots {args} ${jobset}"
        )

    with subtest("Run Iets discovery through Lean and distinguish job and command errors"):
        machine.succeed(
            f"{env}${pkgs.lib.getExe leanPrograms.hydra-check-iets-reports} {report_dir}/discovery.jsonl {iets} "
            f"{eval_options} --gc-roots-dir {report_dir}/roots "
            f"{args} ${jobset}",
            timeout=timeout,
        )
        discovery = machine.succeed(f"cat {report_dir}/discovery.jsonl")
        lines = [json.loads(line) for line in discovery.splitlines()]
        records = {tuple(line["attrPath"]): line for line in lines}
        assert len(lines) == 2 and set(records) == {("ci", "job"), ("ci", "rejected")}, records
        rejected = records[("ci", "rejected")]
        assert rejected["fatal"] is False and "Intentional Hydra evaluator fixture error" in rejected["error"]
        assert "drvPath" not in rejected, rejected
        job = records[("ci", "job")]
        assert job["system"] == "${system}" and job["storeDir"] == "/nix/store", job
        assert job["meta"]["description"] == "Hydra evaluator JSON fixture", job
        assert set(job["outputs"]) == {"out", "debug"}, job
        assert len(job["inputDrvs"]) == 1, job
        (dep_path, requested_outputs), = job["inputDrvs"].items()
        assert requested_outputs == ["dev"], job
        drv_path = job["drvPath"]
        machine.succeed(
            f"{nix_store} --store daemon --check-validity " + shlex.join([drv_path, dep_path]),
            timeout=timeout,
        )
        drv_name, dep_name = (Path(path).name for path in (drv_path, dep_path))
        machine.succeed(f'test "$(readlink {report_dir}/roots/{drv_name})" = {shlex.quote(drv_path)}')

    with subtest("Read native recursive derivation JSON"):
        machine.succeed(
            f"${pkgs.lib.getExe leanPrograms.hydra-check-iets-reports} --check-derivation-json "
            f"{report_dir}/discovery.jsonl {derivations_path} ${system} {shlex.quote(dep_name)}"
        )
        derivations_json = machine.succeed(f"cat {derivations_path}")
        document = json.loads(derivations_json)
        assert document["version"] == 4, document
        drvs = document["derivations"]
        assert set(drvs) == {drv_name, dep_name}, drvs
        drv, dependency = drvs[drv_name], drvs[dep_name]
        assert drv["system"] == job["system"], drv
        assert {
            name: f"/nix/store/{output['path']}" for name, output in drv["outputs"].items()
        } == job["outputs"], drv
        assert drv["inputs"]["drvs"] == {dep_name: {"dynamicOutputs": {}, "outputs": ["dev"]}}, drv
        assert Path("${pkgs.bash}").name in drv["inputs"]["srcs"], drv
        assert dependency["inputs"]["drvs"] == {} and set(dependency["outputs"]) == {"out", "dev"}, dependency

    with subtest("Compare the packaged Lean controller with a direct named-output request"):
        direct_json = machine.succeed(
            f"{env}{nix} {build_options} --file ${jobset} {args} 'ci.job^out'",
            timeout=timeout,
        )
        (direct,) = json.loads(direct_json)
        assert direct["drvPath"] == drv_path, direct
        assert direct["outputs"] == {"out": job["outputs"]["out"]}, direct
        selection = {"name": ["ci", "job"], "output": "out"}
        source = {
            "id": "iets-controller-fixture",
            "effectiveInputs": {"jobset": "${jobset}", "system": "${system}", "builder": "${pkgs.bash}"},
            "provenance": {"executable": iets, "store": "daemon"},
        }
        request = shlex.quote(json.dumps({"source": source, "selection": selection}))
        response = json.loads(machine.succeed(
            f"printf '%s\\n' {request} | {env}${pkgs.lib.getExe leanPrograms.hydra-run} controller "
            f"{iets} {nix} {nix_store} daemon /nix/store -- {eval_options} "
            f"--gc-roots-dir {report_dir}/controller-roots {args} ${jobset}",
            timeout=timeout,
        ))
        assert response["evaluation"] == {"status": "finished"}, response
        work = response["work"]
        assert work["admission"]["source"] == source and work["admission"]["selection"] == selection, work
        assert work["realization"] == {
            "status": "realized",
            "drvPath": direct["drvPath"],
            "outputs": direct["outputs"],
            "store": "daemon",
            "storeDir": "/nix/store",
        }, work

    with subtest("Admit an Iets job and copy its generated output's closure before discovery finishes"):
        generated_dir = f"{report_dir}/generated"
        machine.succeed(f"mkdir -p {generated_dir}")
        machine.succeed(f"${pkgs.coreutils}/bin/mkfifo {generated_dir}/release.nix")
        destination = f"local?root={generated_dir}/destination"
        known_path = machine.succeed(
            f"{env}{nix_store} --store {shlex.quote(destination)} --add ${generatedDerivationJob}"
        ).strip()
        machine.succeed(
            "${pkgs.systemd}/bin/systemd-run --unit=hydra-iets-generated --wait --pipe --collect "
            "--property=RuntimeMaxSec=60s --property=TimeoutStopSec=2s "
            f"${pkgs.coreutils}/bin/env {evaluator_env}NIX_CONFIG={builder_config} "
            f"${pkgs.lib.getExe leanPrograms.hydra-check-iets-reports} --generated-derivation {generated_dir} "
            f"{iets} {nix_store} {nix} {shlex.quote(known_path)} {eval_options} "
            f"--gc-roots-dir {generated_dir}/roots {args} ${generatedDerivationJob}"
        )

    output = Path(os.environ["out"])
    output.mkdir(exist_ok=True)
    (output / "discovery.jsonl").write_text(discovery)
    (output / "derivations.json").write_text(derivations_json)
  '';
}
