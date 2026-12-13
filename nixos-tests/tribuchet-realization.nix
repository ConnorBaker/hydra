{
  system,
  nixpkgs,
  leanPrograms,
  tribuchet,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  nix = "${pkgs.nix}/bin";
  package = tribuchet.packages.${system}.default;
  hubPort = 7437;
  fixture = pkgs.writeText "hydra-tribuchet-fixture.nix" ''
    { payload }:
    derivation {
      name = "hydra-tribuchet-fixture";
      system = "${system}";
      builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
      input = builtins.storePath payload;
      outputs = [ "out" "debug" ];
      allowSubstitutes = false;
      args = [
        "-euc"
        "printf '%s\\n' normal > \"$out\"; printf 'debug %s\\n' \"$(<\"$input\")\" > \"$debug\""
      ];
    }
  '';

  machine =
    { lib, ... }:
    {
      imports = [ tribuchet.nixosModules.default ];
      documentation.enable = false;
      virtualisation = {
        memorySize = 2048;
        writableStore = true;
      };
      nix.distributedBuilds = false;
      nix.settings = {
        experimental-features = [ "nix-command" ];
        substituters = lib.mkForce [ ];
      };
    };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-tribuchet-realization";

  nodes.hub =
    { lib, ... }:
    {
      imports = [ machine ];
      environment.systemPackages = [
        package
        pkgs.sqlite
      ];
      virtualisation.additionalPaths = [
        pkgs.bash
        leanPrograms.hydra-run
      ];
      services.tribuchet-hub = {
        inherit package;
        enable = true;
        port = hubPort;
        openFirewall = true;
        externalBuilders = {
          enable = true;
          nixPackage = pkgs.nix;
          patchNix = false;
        };
      };
      systemd.sockets.tribuchet-hub.wantedBy = lib.mkForce [ ];
      systemd.services.tribuchet-hub.wantedBy = lib.mkForce [ ];
    };

  nodes.worker =
    { lib, ... }:
    {
      imports = [ machine ];
      nix.package = pkgs.nix;
      services.tribuchet-worker = {
        inherit package;
        enable = true;
        agents = 2;
        keyFile = "/etc/tribuchet/tls/worker.key";
        settings = {
          hub = "https://hub:${toString hubPort}";
          cert = "/etc/tribuchet/tls/worker.crt";
          ca-cert = "/etc/tribuchet/tls/ca.crt";
          max-jobs = 1;
        };
      };
      systemd.services.tribuchet-worker.wantedBy = lib.mkForce [ ];
    };

  testScript = ''
    import json
    import shlex

    start_all()
    hub.wait_for_unit("multi-user.target")
    worker.wait_for_unit("multi-user.target")

    with subtest("register a Tribuchet worker over gRPC"):
        hub.succeed("tribuchet ca init --dir /run/tribuchet-test-ca")
        hub.succeed("tribuchet ca issue hub --dir /run/tribuchet-test-ca")
        hub.succeed("tribuchet ca issue worker --dir /run/tribuchet-test-ca")
        hub.succeed("install -d /etc/tribuchet/ca")
        hub.succeed("install -m 600 /run/tribuchet-test-ca/{hub.crt,hub.key,ca.crt} /etc/tribuchet/ca/")
        worker.succeed("install -d /etc/tribuchet/tls")
        for name in ("worker.crt", "worker.key", "ca.crt"):
            pem = hub.succeed(f"cat /run/tribuchet-test-ca/{name}")
            worker.succeed(f"umask 077; printf %s {shlex.quote(pem)} > /etc/tribuchet/tls/{name}")
        worker.succeed("chmod 644 /etc/tribuchet/tls/{ca.crt,worker.crt}")
        hub.succeed("systemctl start tribuchet-hub")
        worker.succeed("systemctl start tribuchet-worker")
        hub.wait_until_succeeds("journalctl -u tribuchet-hub | grep -q 'worker registered'", timeout=45)

    with subtest("Lean observes the selected output through an unchanged Nix daemon interface"):
        hub.succeed("printf 'cold input\n' > /run/hydra-tribuchet-payload")
        payload = hub.succeed("${nix}/nix-store --store daemon --add /run/hydra-tribuchet-payload").strip()
        worker.fail(f"test -e {shlex.quote(payload)}")
        drv = hub.succeed(
            f"${nix}/nix-instantiate --store daemon ${fixture} --argstr payload {shlex.quote(payload)}"
        ).strip()
        drv_json = json.loads(hub.succeed(f"${nix}/nix --store daemon derivation show {shlex.quote(drv)}"))
        declared = drv_json["derivations"][drv.rsplit("/", 1)[1]]["outputs"]
        outputs = {name: "/nix/store/" + output["path"] for name, output in declared.items()}
        hub.fail(f"test -e {shlex.quote(outputs['debug'])}")
        request = {
            "source": {"id": "tribuchet-fixture", "effectiveInputs": {"payload": payload}, "provenance": {}},
            "selection": {"name": ["test"], "output": "debug"},
            "reports": [{"attrPath": ["test"], "drvPath": drv, "outputs": outputs}],
        }
        run = "${pkgs.lib.getExe leanPrograms.hydra-run}"
        scheduled = hub.succeed(f"printf %s {shlex.quote(json.dumps(request))} | {run} schedule")
        report = json.loads(hub.succeed(
            f"printf %s {shlex.quote(scheduled)} | {run} agent ${nix}/nix ${nix}/nix-store daemon /nix/store"
        ))
        built = report["work"]["realization"]
        assert built["status"] == "realized" and built["store"] == "daemon", built
        assert built["drvPath"] == drv and built["outputs"] == {"debug": outputs["debug"]}, built
        assert hub.succeed(f"cat {shlex.quote(outputs['debug'])}") == "debug cold input\n"
        assert worker.succeed(f"cat {shlex.quote(payload)}") == "cold input\n"
        hub.wait_until_succeeds(
            "sqlite3 /var/lib/tribuchet/record.sqlite 'SELECT worker, exit_code FROM result' | grep -Fx 'worker|0'",
            timeout=30,
        )
  '';
}
