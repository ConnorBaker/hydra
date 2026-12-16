{
  system,
  nixpkgs,
  iets,
  nix-eval-jobs,
  pin,
  workers,
  treatment,
}:

assert system == "x86_64-linux";
assert builtins.elem workers [
  4
  6
];
assert builtins.elem treatment [
  "cold"
  "warm"
];
let
  pkgs = nixpkgs.legacyPackages.${system};
  comparison = import ../scripts/compare-releases.nix { inherit pkgs iets nix-eval-jobs; };
  pins = import ./nixpkgs-release-inputs.nix { inherit pkgs; };
  source = pins.${pin}.source;
  archive = pkgs.runCommand "release-${pin}.tar" { } ''
    tar -C ${source} -cf "$out" .
  '';
  run = pkgs.writeShellScript "release-cache" ''
    set -eu
    mkdir -p /var/lib/release/tmp
    cd /var/lib/release
    export TMPDIR=$PWD/tmp
    export PATH=${
      pkgs.lib.makeBinPath [
        pkgs.nix
        pkgs.coreutils
        pkgs.gnutar
        pkgs.util-linux
      ]
    }
    exec ${pkgs.systemd}/bin/systemd-run --scope --quiet -p Delegate=yes \
      ${pkgs.python3}/bin/python3 -I ${./release-cache.py} \
      ${comparison.pilot}/release_pilot.py ${comparison.config} \
      ${pin} ${toString workers} ${treatment} ${archive}
  '';
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "release-cache-${pin}-${toString workers}-${treatment}";
  nodes.evaluator = {
    virtualisation = {
      memorySize = 12288;
      cores = 8;
      diskSize = 24576;
      writableStore = true;
      additionalPaths = [
        run
        source
        pkgs.stdenv
        pkgs.bashNonInteractive
        pkgs.versionCheckHook
        pkgs.hello.src
      ];
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.settings.substitute = false;
  };

  testScript = ''
    from datetime import timedelta
    evaluator.wait_for_unit("multi-user.target")
    result, transcript = evaluator.execute("${run}", timeout=timedelta(minutes=100))
    print(transcript)
    if result:
        print(evaluator.execute("cd /var/lib/release/trial && tail -c 2000 */stderr */build.log"))
        raise AssertionError("release comparison failed")
    evaluator.succeed(
        "cd /var/lib/release/trial && tar czf ../evidence.tar.gz "
        "inputs.json comparison [1-4]-*/*.json */reports.jsonl */stderr */build.log",
        timeout=timedelta(minutes=3),
    )
    evaluator.copy_from_machine("/var/lib/release/evidence.tar.gz")
  '';
}
