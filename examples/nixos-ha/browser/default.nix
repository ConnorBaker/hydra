{
  hydra,
  controller,
  worker,
  first,
  second,
  virtualIP,
  caller,
  interface,
  routerId ? 64,
}:
let
  inherit (hydra.inputs.nixpkgs) lib;
  fleet = import ../../nixos-fleet {
    inherit hydra;
    controllerAddress = controller;
    workerAddress = worker;
    controllerInterface = interface;
    workerInterface = interface;
  };
  addresses = [
    controller
    worker
    first
    second
    virtualIP
    caller
  ];
  octet = "(0|[1-9][0-9]?|1[0-9]{2}|2[0-4][0-9]|25[0-5])";
  private = "(10[.]${octet}|172[.](1[6-9]|2[0-9]|3[01])|192[.]168)[.]${octet}[.]${octet}";
  proxy = routes: {
    enable = true;
    config = ''
      defaults
        mode http
        timeout connect 2s
        timeout client 30s
        timeout server 30s
        retries 0
      ${routes}
    '';
  };
  edge =
    local: peer: priority:
    { pkgs, ... }:
    let
      server = hydra.packages.${pkgs.stdenv.hostPlatform.system}.hydra-gateway-server;
    in
    {
      systemd.services.hydra-browser = {
        after = [ "network-online.target" ];
        wants = [ "network-online.target" ];
        wantedBy = [ "multi-user.target" ];
        environment = {
          HYDRA_WEB_PUBLIC_ORIGIN = "http://${virtualIP}:3003";
          HYDRA_DATA = "/run/hydra-browser";
          HYDRA_JOBSET_GATEWAY_ENDPOINT = "http://${controller}:18093";
        };
        preStart = "mkdir -p /run/hydra-browser/www";
        serviceConfig = {
          ExecStart = "${server}/bin/hydra-server --host 127.0.0.1 --port 3004";
          DynamicUser = true;
          RuntimeDirectory = "hydra-browser";
          RuntimeDirectoryMode = "0700";
          Restart = "on-failure";
        };
      };
      networking.firewall.interfaces.${interface}.allowedTCPPorts = [ 3003 ];
      services.haproxy = proxy ''
        frontend browser
          bind :3003
          http-request deny unless { src ${caller} }
          default_backend perl
        backend perl
          server local 127.0.0.1:3004 check inter 200ms
      '';
      users.groups.hydra-vrrp = { };
      users.users.hydra-vrrp = {
        isSystemUser = true;
        group = "hydra-vrrp";
      };
      services.keepalived = {
        enable = true;
        openFirewall = true;
        enableScriptSecurity = true;
        vrrpScripts.web = {
          user = "hydra-vrrp";
          script = toString (
            pkgs.writeShellScript "hydra-browser-active" ''
              ${pkgs.systemd}/bin/systemctl is-active --quiet haproxy.service &&
                ${pkgs.curl}/bin/curl -fsS --max-time 3 -o /dev/null \
                  -H "Host: ${virtualIP}:3003" http://127.0.0.1:3004/jobset/demo/hello
            ''
          );
          interval = 2;
          rise = 2;
          fall = 2;
        };
        vrrpInstances.browser = {
          inherit priority interface;
          virtualRouterId = routerId;
          unicastSrcIp = local;
          unicastPeers = [ peer ];
          virtualIps = [ { addr = "${virtualIP}/32"; } ];
          trackScripts = [ "web" ];
        };
      };
    };
in
{
  inherit (fleet) worker;
  controller = {
    imports = [ fleet.controller ];
    assertions = [
      {
        assertion = lib.allUnique addresses && lib.all (a: builtins.match private a != null) addresses;
        message = "Hydra's browser example needs six distinct private IPv4 addresses.";
      }
    ];
    networking.firewall.interfaces.${interface}.allowedTCPPorts = [ 18093 ];
    services.haproxy = proxy ''
      frontend remote_gateway
        bind :18093
        http-request deny unless { src ${first} ${second} }
        default_backend lean
      backend lean
        server local 127.0.0.1:8093 check inter 200ms
    '';
  };
  first = edge first second 150;
  second = edge second first 100;
}
