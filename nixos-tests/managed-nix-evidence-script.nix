{
  pkgs,
  system,
  name,
  state,
  port,
  workerBin,
  nix,
  sqlite,
  systemdRun,
  scopedNix,
  job,
  locateBuilder,
  gatedInventorySqlite,
  leanPrograms,
}:

let
  jointJob = pkgs.writeText "managed-nix-joint-job.nix" ''
    derivation {
      name = "managed-joint";
      system = "${system}";
      outputs = [ "out" "dev" "extra" ];
      builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
      coreutils = builtins.storePath "${pkgs.coreutils}";
      allowSubstitutes = false;
      args = [ "-ec" ${builtins.toJSON ''
        "$coreutils/bin/head" -c 64 /dev/urandom > "$dev"
        printf 'selected\n' > "$out"
        printf 'unselected\n' > "$extra"
      ''} ];
    }
  '';
in
''
  import json
  import shlex
  import time
  from datetime import timedelta
  from pathlib import PurePosixPath

  machine.start()
  timeout = timedelta(seconds=70)
  name = "${name}"
  state = "${state}"
  port = ${toString port}
  database = f"{state}/pool.sqlite"
  boundary = f"{state}/boundary"
  receipt_path = f"{state}/native-receipt.json"
  machine.succeed(f"install -d -m 0700 {state}")
  machine.succeed(f"${workerBin} --init-managed-nix {boundary}")
  machine.succeed(f"mkfifo -m 0600 {state}/descendant-release")

  drv = machine.succeed("${pkgs.nix}/bin/nix-instantiate --store local ${job}").strip()
  graph = json.loads(machine.succeed(shlex.join([
      "${nix}", "--store", "local", "derivation", "show", "--", drv,
  ])))
  declaration = graph["derivations"][PurePosixPath(drv).name]["outputs"]["out"]
  assert declaration.get("path") is None, declaration

  config = {
      "nix": "${scopedNix}", "nixStore": "${pkgs.nix}/bin/nix-store",
      "ledger": {"executable": "${gatedInventorySqlite}", "database": database,
                 "pool": name, "slots": 1, "durableLaunches": True, "evidencedResults": True},
      "managedNix": {"directory": boundary, "systemdRun": "${systemdRun}"},
      "launchScopes": [{"key": "dynamic-managed", "originStore": "local",
                        "targetStore": "local", "systems": ["${system}"]}],
  }
  machine.succeed(f"printf '%s\n' {shlex.quote(json.dumps(config))} > {state}/worker.json")
  scope = "-".join(str(byte) for byte in json.loads(machine.succeed(f"cat {boundary}/boundary.json")))
  build_unit = f"hydra-build-{scope}-11-0-0.service"
  executor_unit = f"hydra-executor-{scope}-11-0-0.service"

  def control(mode, output=""):
      machine.succeed(shlex.join([
          "${pkgs.lib.getExe leanPrograms.hydra-check-suite}", "managed-nix-evidence", mode, str(port),
          "${sqlite}", database, name, drv, output, receipt_path, "${system}",
          "${nix}", "${pkgs.nix}/bin/nix-store",
      ]), timeout=timeout)

  def start_worker():
      machine.succeed(f"systemctl start {name}.service", timeout=timeout)
      machine.wait_for_open_port(port, addr="127.0.0.1", timeout=timeout)
      return machine.succeed(f"systemctl show --property=MainPID --value {name}.service").strip()

  def replace_worker(previous):
      machine.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {name}.service", timeout=timeout)
      machine.wait_until_succeeds(f"systemctl is-failed --quiet {name}.service", timeout=timeout)
      fresh = start_worker()
      assert fresh != previous and fresh != "0", fresh
      return fresh

  control("seed")
  original = start_worker()
  control("start")
  machine.wait_until_succeeds(f"${locateBuilder} {build_unit}", timeout=timeout)
  builder = machine.succeed(f"${locateBuilder} {build_unit}").strip()
  machine.succeed(f"printf 'release\n' > /proc/{builder}/root/build/release", timeout=timeout)
  machine.wait_until_succeeds(
      f'test "$(systemctl show --property=MainPID --value {build_unit})" = 0 && '
      f'test -s {state}/descendant-started && test -s {state}/nix-report.json', timeout=timeout,
  )
  report, = json.loads(machine.succeed(f"cat {state}/nix-report.json"))
  assert report["drvPath"] == drv, report
  output = report["outputs"]["out"]
  quoted = shlex.quote(output)
  assert machine.succeed(f"cat {quoted}") == "completed by the original managed Nix executor\n"

  with subtest("A learned output is visible but cannot complete while the build cgroup is live"):
      machine.succeed(f"systemctl is-active --quiet {executor_unit} && systemctl is-active --quiet {build_unit}")
      machine.fail(f"test -e {boundary}/11-0-0.quiescence")
      replacement = replace_worker(original)
      machine.succeed(f"systemctl is-active --quiet {executor_unit} && systemctl is-active --quiet {build_unit}")
      control("active", output)

  with subtest("The exact evidenced decision survives losing the committing supervisor"):
      # Keep capacity release independent of the committing process. Explicit
      # settlement will recover the whole-attempt evidence after restart.
      machine.succeed(f"touch {state}/inventory-unavailable")
      machine.wait_until_succeeds(f"test -s {state}/inventory-attempts", timeout=timeout)
      machine.succeed(f"printf 'release\n' > {state}/descendant-release", timeout=timeout)
      machine.wait_until_succeeds(f"test -e {boundary}/11-0-0.quiescence", timeout=timeout)
      machine.succeed(f"test -s {state}/descendant-joined")
      machine.fail(f"systemctl is-active --quiet {build_unit}")
      control("complete", output)
      historical = json.loads(machine.succeed(f"cat {receipt_path}"))
      current = json.loads(machine.succeed(shlex.join([
          "${nix}", "--store", "local", "path-info", "--json", "--", output,
      ])))[output]
      assert historical["result"]["path"] == output, historical
      assert historical["result"]["narHash"] == current["narHash"], historical
      assert historical["result"]["narSize"] == current["narSize"], historical
      machine.succeed(shlex.join(["${nix}", "--store", "local", "store", "delete", "--", output]))
      machine.fail(f"test -e {quoted}")
      replace_worker(replacement)
      control("replay", output)
      assert len(machine.succeed(f"cat {state}/build-invocations").splitlines()) == 1

  def joint(stage, action):
      root = f"{state}/joint-{stage}"
      machine.succeed(f"install -d -m 0700 {root}")
      result = machine.succeed(shlex.join([
          "${pkgs.lib.getExe leanPrograms.hydra-check-suite}", "managed-nix-evidence", "--joint",
          action, "${sqlite}", root, joint_drv, "${nix}", "${pkgs.nix}/bin/nix-store",
          "${systemdRun}", "${workerBin}",
      ]), timeout=timeout)
      if action != "changed":
          return json.loads(result)

  with subtest("One admitted output set retains its exact joint result across restart"):
      joint_drv = machine.succeed("${pkgs.nix}/bin/nix-instantiate --store local ${jointJob}").strip()
      original = joint("success", "build")
      assert [row["name"] for row in original["rows"]] == ["dev", "out"]
      report, = json.loads(original["report"])
      assert report["drvPath"] == joint_drv
      assert report["outputs"] == {row["name"]: row["path"] for row in original["rows"]}
      assert joint("success", "complete") == original
      assert joint("success", "replay") == original

  with subtest("Identical input-addressed paths cannot substitute a later NAR for the protected result"):
      before = joint("changed", "build")
      assert before["rows"] == original["rows"]
      # Simulate a violation of the assumed continuity across commands.
      # Only remove this fixture's own indirect roots, then rebuild the same inputs.
      for stage in ("success", "changed"):
          links = f"{state}/joint-{stage}/boundary/output-11-0-0/result"
          machine.succeed(f"unlink {links} && unlink {links}-dev")
      outputs = machine.succeed(shlex.join([
          "${pkgs.nix}/bin/nix-store", "--store", "local", "--query", "--outputs", joint_drv,
      ])).splitlines()
      machine.succeed(shlex.join(["${nix}", "--store", "local", "store", "delete", "--", *outputs]))
      rebuilt, = json.loads(machine.succeed(shlex.join([
          "${nix}", "--store", "local", "build", "--no-link", "--json", "--", joint_drv + "^dev,out",
      ])))
      assert rebuilt["outputs"] == report["outputs"]
      dev = before["rows"][0]
      after = json.loads(machine.succeed(shlex.join([
          "${nix}", "--store", "local", "path-info", "--json", "--", dev["path"],
      ])))[dev["path"]]
      assert after["narSize"] == dev["narSize"] and after["narHash"] != dev["narHash"]
      joint("changed", "changed")
      assert joint("success", "replay") == original

  joint_port = port + 10

  def joint_rpc(mode):
      machine.succeed(shlex.join([
          "${pkgs.lib.getExe leanPrograms.hydra-check-suite}", "managed-nix-evidence", "--joint-rpc",
          mode, str(joint_port), "${sqlite}", rpc, joint_drv, "${system}",
          "${nix}", "${pkgs.nix}/bin/nix-store",
      ]), timeout=timeout)

  def serve_joint(stage):
      unit = f"joint-{case}-{stage}.service"
      machine.succeed(shlex.join([
          "${systemdRun}", "--unit=" + unit, "${workerBin}", "--serve-joint",
          rpc + "/joint.json", f"127.0.0.1:{joint_port}",
      ]), timeout=timeout)
      machine.wait_for_open_port(joint_port, addr="127.0.0.1", timeout=timeout)
      return unit

  for case in ("normal", "interrupted", "missing"):
      with subtest(f"Static joint grant over the dedicated worker listener ({case})"):
          rpc = f"{state}/rpc-{case}"
          machine.succeed(f"install -d -m 0700 {rpc}")
          joint_rpc("seed")
          unit = serve_joint("launch")
          joint_rpc("advance")
          machine.succeed(f"systemctl stop {unit}")
          unit = serve_joint("commit")
          joint_rpc("commit")
          links = f"{rpc}/boundary/output-11-0-0/result"
          if case == "missing":
              machine.succeed(f"unlink {links}-dev")
              joint_rpc("missing")
              machine.succeed(f"test -L {links}")
              machine.succeed(f"systemctl stop {unit}")
              continue
          if case == "interrupted":
              machine.succeed(f"systemctl stop {unit}")
              joint_rpc("interrupt")
              machine.succeed(f"test -L {links} && test ! -L {links}-dev")
              unit = serve_joint("recover")
          joint_rpc("retain")
          machine.succeed(f"test ! -L {links} && test ! -L {links}-dev")
          joint_rpc("settle")
          machine.succeed(f"systemctl stop {unit}")
          joint_rpc("release")
          machine.succeed(shlex.join(["${nix}", "--store", "local", "store", "delete", "--", *outputs]))
          unit = serve_joint("history")
          joint_rpc("read")
          machine.succeed(f"systemctl stop {unit}")

  with subtest("One registered output family reaches the activated worker via scheduler admission"):
      case = "scheduled"
      rpc = f"{state}/rpc-{case}"
      machine.succeed(f"install -d -m 0700 {rpc}")
      joint_rpc("schedule")

      def visit(action):
          return machine.succeed(shlex.join([
              "${pkgs.lib.getExe leanPrograms.hydra-scheduler}", action, rpc + "/scheduler.json",
              "--joint", "--once",
          ]), timeout=timeout).strip()

      def evidence(query):
          return machine.succeed(shlex.join([
              "${sqlite}", "-batch", "-bail", "-readonly", rpc + "/ledger.sqlite", query,
          ])).strip()

      grants = "SELECT operation, assignment, slot_held FROM hydra_reserved_evidenced_grants"
      assert evidence(grants) == ""
      visit("reconcile")
      assert evidence(grants) == "7|0|1"
      unit = serve_joint("launch")
      assert visit("execute-realizations") == "waiting"
      for _ in range(100):
          status = visit("execute-realizations")
          if status != "waiting":
              break
          time.sleep(0.1)
      assert status == "settled", status
      assert evidence(grants) == "7|0|0"
      receipt = (
          "SELECT CAST(reference AS TEXT) FROM hydra_joint_children "
          "JOIN hydra_reserved_evidenced_requests USING(request_id,generation) "
          "WHERE state='succeeded' AND reference=success_reference AND length(successor)>0"
      )
      original = evidence(receipt)
      successor_query = "SELECT CAST(successor AS TEXT) FROM hydra_joint_children"
      successor = evidence(successor_query)
      owner, rows = json.loads(original)
      assert owner["operation"] == "7" and owner["assignment"] == 0
      expected_key = "joint-{}-{}-0".format(owner["ledger"][1], owner["request"])
      assert json.loads(successor)["key"] == expected_key
      assert [row["name"] for row in rows] == ["dev", "out"]
      assert {row["name"]: row["path"] for row in rows} == report["outputs"]
      for row in rows:
          info = json.loads(machine.succeed(shlex.join([
              "${nix}", "--store", "local", "path-info", "--json", "--", row["path"],
          ])))[row["path"]]
          assert (row["narHash"], row["narSize"]) == (info["narHash"], info["narSize"])
      machine.succeed(f"systemctl stop {unit}")
      unit = serve_joint("history")
      visit("reconcile")
      assert visit("execute-realizations") == "historical"
      assert evidence(receipt) == original and evidence(grants) == "7|0|0"
      assert evidence(successor_query) == successor
      machine.succeed(f"systemctl stop {unit}")
''
