{
  hydra,
  system ? "x86_64-linux",
}:
let
  pkgs = hydra.inputs.nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
in
pkgs.testers.runNixOSTest (
  { nodes, ... }:
  let
    inherit (nodes.controller.networking) primaryIPAddress;
    fleet = import ./. {
      inherit hydra;
      controllerAddress = primaryIPAddress;
      workerAddress = nodes.worker.networking.primaryIPAddress;
      controllerInterface = "eth1";
      workerInterface = "eth1";
    };
    node = role: {
      imports = [ fleet.${role} ];
      virtualisation.memorySize = 2304;
    };
  in
  {
    name = "hydra-nixos-fleet";
    nodes = {
      controller = node "controller";
      worker = node "worker" // {
        # Let iets reserve a larger virtual address range than this guest's RAM.
        boot.kernel.sysctl."vm.overcommit_memory" = 1;
      };
    };
    testScript = ''
      import json
      import re
      import shlex
      from datetime import timedelta

      origin = "http://127.0.0.1:3003"
      state = "/var/lib/hydra-fleet/data"
      controller_ip = "${primaryIPAddress}"
      worker_ip = "${fleet.worker.services.hydra-fleet.bindAddress}"
      tools = {"curl": "${lib.getExe pkgs.curl}"}

      def initialize(machine, role, *args):
          return machine.succeed(shlex.join([
              "runuser", "--user", "hydra-fleet", "--", "hydra-init-two-hosts", role, state, *args,
          ])).strip()

      def start(machine, name):
          machine.succeed(f"systemctl start hydra-fleet-{name}.service")
          machine.wait_for_unit(f"hydra-fleet-{name}.service")

      ${builtins.readFile ../../nixos-tests/scheduled-jobset-submit.py}

      def completed():
          jobset = json.loads(controller.succeed(detail))
          latest = jobset["latest"]
          assert latest["status"] == "succeeded", latest
          assert latest["evaluation"]["status"] == "succeeded", latest
          build, = latest["builds"]
          assert build["status"] == "succeeded", build
          assert build["selection"] == {"name": ["greeting"], "output": "out"}, build
          return latest, build

      def wait_for_result(after=0):
          query = f'.latest.id > {after} and .latest.status == "succeeded" and .latest.builds[0].worker != null'
          controller.wait_until_succeeds(
              detail + " | ${lib.getExe pkgs.jq} -e " + shlex.quote(query), timeout=timedelta(minutes=2),
          )
          run, build = completed()
          assert build["worker"] == "claimant 19", build
          assert build["outputPath"] and build["outputPath"] == build["reportedPath"], build
          return run, build

      start_all()
      for machine, role in ((controller, "control"), (worker, "evaluator")):
          machine.wait_for_unit("multi-user.target")
          machine.fail(f"systemctl is-active --quiet hydra-fleet-{role}.service")
          machine.succeed("test ! -e /var/lib/hydra-fleet/data")
          machine.succeed("test \"$(stat -c '%a %U' /var/lib/hydra-fleet)\" = '700 hydra-fleet'")

      with subtest("Provision persistent state and launch separate fleet units"):
          journal = initialize(worker, "evaluator")
          start(worker, "evaluator")
          controller.wait_for_open_port(18060, addr=worker_ip)
          initialize(controller, "controller", worker_ip, journal)
          start(controller, "control")
          detail = curl("hello", "-H", "Accept: application/json")
          controller.wait_until_succeeds(detail)
          history, scope = initialize(controller, "authority").split()
          start(controller, "authority")
          worker.wait_for_open_port(18075, addr=controller_ip)
          initialize(worker, "worker", controller_ip, history, scope)
          start(worker, "worker")
          controller.wait_for_open_port(18070, addr=worker_ip)

      with subtest("The browser sends evaluation and realization to the worker daemon"):
          token = submit("hello")
          before, build = wait_for_result()
          path = shlex.quote(build["outputPath"])
          worker.succeed(f"nix-store --store daemon --verify-path {path}")
          controller.fail(f"nix-store --store daemon --verify-path {path}")
          assert worker.succeed(f"cat {path}/greeting.txt") == "Hello from Hydra!\n"

      with subtest("Restart the services without reprovisioning the journal or ledger"):
          worker.succeed("systemctl stop hydra-fleet-worker.service hydra-fleet-evaluator.service")
          controller.succeed("systemctl stop hydra-fleet-control.service hydra-fleet-authority.service")
          controller.fail("systemctl is-failed --quiet hydra-fleet-control.service")
          start(worker, "evaluator")
          controller.wait_for_open_port(18060, addr=worker_ip)
          start(controller, "control")
          controller.wait_until_succeeds(detail)
          start(controller, "authority")
          worker.wait_for_open_port(18075, addr=controller_ip)
          start(worker, "worker")
          controller.wait_for_open_port(18070, addr=worker_ip)
          submit("hello", token)
          replayed, replayed_build = completed()
          assert replayed["id"] == before["id"], replayed
          assert replayed_build["derivationPath"] == build["derivationPath"], replayed_build
          assert replayed_build["reportedPath"] == build["reportedPath"], replayed_build
          worker.succeed(f"nix-store --store daemon --verify-path {path}")
          submit("hello")
          after, _ = wait_for_result(before["id"])
          assert before["id"] != after["id"], after
    '';
  }
)
