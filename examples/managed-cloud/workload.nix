{ system, hydra }:
let
  inherit (hydra.inputs) nixpkgs;
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  settings = {
    writer = "writer.example.invalid";
    executor = "192.168.1.201";
    builder = "192.168.1.202";
    # NixOS closureInfo follows every .drv to its outputs. Keep the
    # greeting cold by instantiating the pinned source inside the builder.
    retainDerivation = false;
  };
  roles = import ./roles.nix (settings // { inherit hydra; });
  profile = import ./. settings;
  target = builtins.head profile.worker.profiles;

  # Only the disposable VM network trusts these clients. Keep the installed
  # registry and service name, substitute the local PostgreSQL connection.
  common = {
    environment.etc."hydra-cloud/pg_service.conf".source = lib.mkForce (
      pkgs.writeText "pg_service.conf" ''
        [hydra_writer]
        host=frontend
        dbname=hydra
        user=hydra
        target_session_attrs=read-write
        connect_timeout=5
      ''
    );
    virtualisation = {
      writableStore = true;
      memorySize = 2048;
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      sandbox = true;
      substitute = false;
    };
  };
  execution = role: address: port: {
    imports = [
      common
      role
    ];
    networking.interfaces.eth1.ipv4.addresses = [
      {
        inherit address;
        prefixLength = 24;
      }
    ];
    networking.firewall.interfaces.eth1.allowedTCPPorts = [ port ];
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-managed-cloud-workload";
  nodes = {
    frontend = {
      imports = [
        common
        roles.frontend
      ];
      networking.firewall.interfaces.eth1.allowedTCPPorts = [
        5432
        8080
      ];
      services.postgresql = {
        enable = true;
        enableTCPIP = true;
        package = pkgs.postgresql_17;
        ensureDatabases = [ "hydra" ];
        ensureUsers = [
          {
            name = "hydra";
            ensureDBOwnership = true;
          }
        ];
        authentication = lib.mkForce ''
          local all all peer
          host hydra hydra samenet trust
        '';
      };
      systemd.services.hydra-cloud-web.after = [ "postgresql-setup.service" ];
      systemd.services.hydra-cloud-controller = {
        wantedBy = lib.mkForce [ ];
        serviceConfig.Restart = lib.mkForce "no";
      };
    };
    evaluator = execution roles.evaluator settings.executor 20060;
    builder = {
      imports = [ (execution roles.builder settings.builder 20070) ];
      # Hold the cold output's store lock across controller loss. Neither
      # Iets nor the managed Nix command needs a fixture wrapper.
      systemd.services.hold-output = {
        path = [ pkgs.util-linux ];
        serviceConfig.PrivateMounts = true;
        script = ''
          mount -o remount,rw,bind /nix/store /nix/store
          exec 9>"${target.outputPath}.lock"
          flock -x 9
          flock --fcntl -x 9
          touch /run/holding-output
          while [ ! -e /run/release-output ]; do sleep 0.1; done
        '';
      };
    };
  };
  testScript = ''
    target = ${builtins.toJSON target}
    jobs = "${(builtins.head profile.evaluator.profiles).source}"
    evaluator_ip = "${profile.gateway.remote.evaluator.host}"
    builder_ip = "${profile.gateway.remote.realizationWorker.host}"
    ${builtins.readFile ./workload.py}
  '';
}
