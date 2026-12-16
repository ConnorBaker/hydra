{
  hydra,
  executionRecovery ? false,
  openEvaluation ? false,
  system ? "x86_64-linux",
}:
assert !(executionRecovery && openEvaluation);
let
  pkgs = hydra.inputs.nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  retainDisk = executionRecovery || openEvaluation;
  gatedIets = pkgs.writeShellScript "browser-gated-iets" ''
    set -eu
    state=/var/lib/hydra-fleet/data
    echo "$$" >> "$state/launches"
    ${lib.getExe hydra.inputs.iets.packages.${system}.default} "$@"
    if [[ ! -e "$state/opened" ]]; then
      echo "$$" > "$state/opened"
      exec ${pkgs.coreutils}/bin/sleep infinity
    fi
  '';
  virtualIP = "192.168.1.200";
in
pkgs.testers.runNixOSTest (
  { nodes, ... }:
  let
    address = name: nodes.${name}.networking.primaryIPAddress;
    fleet = import ./. (
      {
        inherit hydra virtualIP;
        interface = "eth1";
        controller = address "controller";
        worker = address "worker";
        first = address "first";
        second = address "second";
        caller = address "caller";
      }
      // lib.optionalAttrs retainDisk {
        # Detail reads can depend on a live evaluator. Probe local HTTP instead.
        probePath = "/static/css/hydra.css";
      }
    );
    host = role: memorySize: {
      imports = [ fleet.${role} ];
      virtualisation = { inherit memorySize; };
    };
  in
  {
    name =
      if openEvaluation then
        "hydra-nixos-ha-browser-open-evaluation"
      else if executionRecovery then
        "hydra-nixos-ha-browser-execution"
      else
        "hydra-nixos-ha-browser";
    nodes = {
      controller = host "controller" 2304;
      worker = {
        imports = [ (host "worker" 2304) ];
        virtualisation.writableStoreUseTmpfs = lib.mkIf retainDisk false;
        boot.kernel.sysctl."vm.overcommit_memory" = 1;
      };
      first = host "first" 1024 // {
        # Only the preferred edge replaces a committed redirect with a proxy error.
        services.haproxy.config = lib.mkAfter ''
          http-response return status 502 content-type text/plain string withheld-redirect if { status 303 }
        '';
      };
      second = host "second" 1024;
      caller = { };
    };
    testScript = ''
      import json
      import re
      import shlex
      from datetime import timedelta
      from html import unescape
      from urllib.parse import urljoin

      execution_recovery = ${if executionRecovery then "True" else "False"}
      curl = "${lib.getExe pkgs.curl}"
      sqlite = "${pkgs.sqlite.bin}/bin/sqlite3"
      jq = "${lib.getExe pkgs.jq}"
      origin = "http://${virtualIP}:3003"
      owns = "ip -4 addr show dev eth1 | grep -F 'inet ${virtualIP}/32 '"
      controller_ip = "${address "controller"}"
      worker_ip = "${address "worker"}"

      first_probe = "${nodes.first.services.keepalived.vrrpScripts.web.script}"
      second_probe = "${nodes.second.services.keepalived.vrrpScripts.web.script}"
      ${builtins.readFile ./wait_for_frontend.py}
      gated_iets = ${builtins.toJSON (if openEvaluation then toString gatedIets else "")}
      ${builtins.readFile ./prepare.py}
      ${
        if openEvaluation then
          ''
            gate_sleep = "${pkgs.coreutils}/bin/sleep"
            ${builtins.readFile ./open_evaluation.py}
          ''
        else
          builtins.readFile ./browser.py
      }
    '';
  }
)
