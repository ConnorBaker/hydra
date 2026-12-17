{
  lib,
  pkgs,
  server,
  gateway,
  caller,
  interface,
  virtualIP,
  election ? null,
  probePath ? null,
  probeGateway ? false,
  logRequests ? false,
}:
assert probeGateway -> builtins.match "http://127[.]0[.]0[.]1:[0-9]+" gateway != null;
{
  systemd.services.hydra-browser = {
    after = [ "network-online.target" ];
    wants = [ "network-online.target" ];
    wantedBy = [ "multi-user.target" ];
    environment = {
      HYDRA_WEB_PUBLIC_ORIGIN = "http://${virtualIP}:3003";
      HYDRA_DATA = "/run/hydra-browser";
      HYDRA_JOBSET_GATEWAY_ENDPOINT = gateway;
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
  services.haproxy = {
    enable = true;
    config = ''
      ${lib.optionalString logRequests "global\n  log stdout format raw local0"}
      defaults
        mode http
        timeout connect 2s
        timeout client 30s
        timeout server 30s
        retries 0
        ${lib.optionalString logRequests "log global"}

      frontend browser
        bind :3003
        ${lib.optionalString logRequests ''log-format "status=%ST method=%HM path=%HP"''}
        http-request deny unless { src ${caller} }
        default_backend perl
      backend perl
        server local 127.0.0.1:3004 check inter 200ms
    '';
  };
  imports = lib.optional (election != null) (
    let
      localCurl = "${pkgs.curl}/bin/curl" + lib.optionalString probeGateway " -q --noproxy '*'";
      inherit (election)
        local
        peer
        priority
        routerId
        ;
    in
    {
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
              ${lib.optionalString probeGateway ''
                # This capability is answered by the local Lean handler. Unlike
                # /api/v1/ready it does not read the shared registration history.
                reply=$(${localCurl} -fsS --max-time 1 --max-filesize 64 \
                  -w '%{http_code}' ${lib.escapeShellArg "${gateway}/api/v2/jobsets/attempt-logs"}) || exit 1
                case "$reply" in
                  '{"enabled":true}200'|'{"enabled":false}200') ;;
                  *) exit 1 ;;
                esac
              ''}
              ${pkgs.systemd}/bin/systemctl is-active --quiet haproxy.service &&
                ${
                  if probePath != null then
                    ''
                      ${localCurl} -fsS --max-time 3 -o /dev/null \
                        -H "Host: ${virtualIP}:3003" http://127.0.0.1:3004${lib.escapeShellArg probePath}
                    ''
                  else
                    "${pkgs.systemd}/bin/systemctl is-active --quiet hydra-browser.service"
                }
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
    }
  );
}
