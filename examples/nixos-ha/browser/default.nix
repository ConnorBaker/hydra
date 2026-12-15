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
  probePath ? "/jobset/demo/hello",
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
    import ./frontend.nix {
      inherit
        pkgs
        lib
        virtualIP
        interface
        caller
        ;
      server = hydra.packages.${pkgs.stdenv.hostPlatform.system}.hydra-gateway-server;
      gateway = "http://${controller}:18093";
      election = {
        inherit
          local
          peer
          priority
          routerId
          ;
      };
      inherit probePath;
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
