{
  browserServer,
  address,
  gateway,
}:
{
  networking.firewall.interfaces.eth1.allowedTCPPorts = [ 3003 ];
  systemd.services.hydra-browser = {
    wantedBy = [ "multi-user.target" ];
    after = [ "network-online.target" ];
    wants = [ "network-online.target" ];
    environment = {
      HYDRA_WEB_PUBLIC_ORIGIN = "http://${address}:3003";
      HYDRA_DATA = "/run/hydra-browser";
      HYDRA_JOBSET_GATEWAY_ENDPOINT = "http://${gateway}:18094";
    };
    preStart = "mkdir -p /run/hydra-browser/www";
    serviceConfig = {
      ExecStart = "${browserServer}/bin/hydra-server --host 127.0.0.1 --port 3004";
      DynamicUser = true;
      RuntimeDirectory = "hydra-browser";
      RuntimeDirectoryMode = "0700";
      Restart = "on-failure";
    };
  };
  services.haproxy = {
    enable = true;
    config = ''
      defaults
        mode http
        timeout connect 2s
        timeout client 30s
        timeout server 30s
        retries 0
      frontend browser
        bind :3003
        http-request deny unless { src ${gateway} }
        default_backend perl
      backend perl
        server local 127.0.0.1:3004 check inter 200ms
    '';
  };
}
