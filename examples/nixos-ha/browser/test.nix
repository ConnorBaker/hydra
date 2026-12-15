{
  hydra,
  system ? "x86_64-linux",
}:
let
  pkgs = hydra.inputs.nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  virtualIP = "192.168.1.200";
in
pkgs.testers.runNixOSTest (
  { nodes, ... }:
  let
    address = name: nodes.${name}.networking.primaryIPAddress;
    fleet = import ./. {
      inherit hydra virtualIP;
      interface = "eth1";
      controller = address "controller";
      worker = address "worker";
      first = address "first";
      second = address "second";
      caller = address "caller";
    };
    host = role: memorySize: {
      imports = [ fleet.${role} ];
      virtualisation = { inherit memorySize; };
    };
  in
  {
    name = "hydra-nixos-ha-browser";
    nodes = {
      controller = host "controller" 2304;
      worker = host "worker" 2304 // {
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
      ${builtins.readFile ./browser.py}
    '';
  }
)
