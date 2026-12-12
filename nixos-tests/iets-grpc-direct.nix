{
  system,
  nixpkgs,
  iets,
  nixGrpcDaemon,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  port = 50051;

  # The submitting guest instantiates this expression after boot. Bash is
  # already present on the worker. The nonce file must travel with the drv.
  job = pkgs.writeText "external-job.nix" ''
    { nonce }:
    derivation {
      name = "external-job";
      system = "${system}";
      builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
      input = builtins.toFile "external-input" (nonce + "\n");
      outputs = [ "out" "dev" ];
      allowSubstitutes = false;
      args = [ "-c" ${builtins.toJSON ''
        set -eu
        IFS= read -r value < "$input"
        printf 'building %s\n' "$value" >&2
        printf 'ordinary\n' > "$out"
        printf 'selected %s\n%s\n' "$value" "$input" > "$dev"
      ''} ];
    }
  '';

  common = {
    virtualisation = {
      memorySize = 2048;
      writableStore = true;
      additionalPaths = [ pkgs.bash ];
    };
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      substitute = false;
      substituters = pkgs.lib.mkForce [ ];
      require-sigs = true;
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "iets-grpc-direct";
  nodes.client = {
    imports = [ common ];
    nix.settings.max-jobs = 0;
    # Iets reserves a 4 GiB thread stack, as in the existing evaluator fixtures.
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    virtualisation.additionalPaths = [
      iets
      job
    ];
  };
  nodes.worker = { config, ... }: {
    imports = [ common ];
    networking.firewall.allowedTCPPorts = [ port ];
    users.groups.grpc-fixture = { };
    users.users.grpc-fixture = {
      isSystemUser = true;
      group = "grpc-fixture";
    };
    systemd.services.grpc-fixture = {
      after = [ "nix-daemon.socket" ];
      requires = [ "nix-daemon.socket" ];
      environment.TMPDIR = "/var/cache/grpc-fixture";
      serviceConfig = {
        Type = "exec";
        User = "grpc-fixture";
        Group = "grpc-fixture";
        CacheDirectory = "grpc-fixture";
        ExecStart = "${pkgs.lib.getExe nixGrpcDaemon} --listen 0.0.0.0:${toString port} --advertise ${config.networking.hostName}:${toString port} --max-jobs 1 --log-level debug";
      };
    };
  };
  testScript = ''
    import json
    import shlex
    from datetime import timedelta

    start_all()
    timeout = timedelta(seconds=90)
    store = "${pkgs.nix}/bin/nix-store --store daemon"
    for guest in (client, worker):
        guest.wait_for_unit("nix-daemon.socket", timeout=timeout)
        guest.succeed(f"{store} --check-validity ${pkgs.bash}")

    def absent(guest, *paths):
        invalid = guest.succeed(f"{store} --check-validity --print-invalid -- " + shlex.join(paths))
        assert set(invalid.splitlines()) == set(paths), invalid
        for path in paths:
            guest.succeed(f"test ! -e {path} && test ! -L {path}")

    with subtest("Instantiate outside Iets and verify cold stores"):
        nonce = client.succeed("cat /proc/sys/kernel/random/uuid").strip()
        client.succeed(f"${pkgs.nix}/bin/nix-instantiate ${job} --argstr nonce {nonce} --add-root /run/job.drv")
        drv = client.succeed("readlink -f /run/job.drv").strip()
        assert drv.startswith("/nix/store/") and drv.endswith(".drv"), drv
        refs = client.succeed(f"{store} -q --references {drv}").splitlines()
        (source,) = [p for p in refs if p.endswith("-external-input")]
        assert client.succeed(f"cat {source}") == nonce + "\n"
        paths = client.succeed(f"{store} -q --outputs {drv}").splitlines()
        (dev,) = [p for p in paths if p.endswith("-external-job-dev")]
        assert len(paths) == 2, paths
        absent(client, *paths)
        absent(worker, drv, source, *paths)

    # Plaintext is confined to this VM network. No wrapped Nix, executable
    # fallback, plugin configuration or local daemon route for Iets.
    submit = shlex.join([
        "env", "-i", "HOME=/root", "PATH=/nonexistent", "IETS_NIX_FALLBACK=never",
        "NIX_REMOTE=unix:///run/absent.sock", "${pkgs.lib.getExe iets}",
        "plumbing", "build", "--builder",
        "grpc://worker:${toString port}?insecure=1&connect-timeout=3",
        "--out", "dev", drv,
    ])

    def build(extra=""):
        raw = client.succeed(submit + extra + " 2>/run/iets.log || { cat /run/iets.log; exit 1; }", timeout=timeout)
        (row,) = json.loads(raw)["outcomes"]
        assert row["success"] is True and row["drv"] == drv and row["outputs"] == {"dev": dev}, row
        print(row)

    def worker_log():
        return worker.succeed("journalctl --sync && journalctl -u grpc-fixture.service --no-pager -o cat")

    with subtest("Build on the single remote endpoint"):
        client.fail(submit, timeout=timeout)
        absent(client, *paths)
        worker.succeed("systemctl start grpc-fixture.service")
        worker.wait_for_open_port(${toString port}, timeout=timeout)
        build()
        worker.succeed(f"{store} --check-validity {drv} {source} {dev}")
        assert worker.succeed(f"sha256sum {drv} {source}") == client.succeed(f"sha256sum {drv} {source}")
        assert "building " + nonce in worker.succeed(f"{store} -l {drv}")
        expected = f"selected {nonce}\n{source}\n"
        assert worker.succeed(f"cat {dev}") == expected
        assert worker.succeed(f"{store} -q --references {dev}").splitlines() == [source]
        absent(client, *paths)
        before = worker_log()
        assert "event=rpc method=AddMultipleToStore " in before, before
        target = "drv=" + drv.rsplit("/", 1)[1]
        assert any("event=rpc method=BuildDerivation " in line and target in line.split()
                   for line in before.splitlines()), before
        assert "method=FetchNars" not in before, before

    with subtest("Retrieve only dev without importing it into the client store"):
        client.succeed("mkdir /run/fetched")
        build(" --fetch-to /run/fetched")
        basename = dev.rsplit("/", 1)[1]
        assert client.succeed("ls -A /run/fetched").splitlines() == [basename]
        assert client.succeed(f"cat /run/fetched/{basename}") == expected
        absent(client, *paths)
        after = worker_log()
        assert "event=rpc method=FetchNars " in after and "method=Connect " not in after, after
        assert after.count("method=BuildDerivation ") == before.count("method=BuildDerivation "), after
  '';
}
