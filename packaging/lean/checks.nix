{
  pkgs,
  leanToolchain,
  leanRuntime,
  workspace,
  interface,
}:

let
  inherit (pkgs.lib) fileset;
  leanSources = fileset.fileFilter (file: file.hasExt "lean");
  packageSources = fileset.fileFilter (file: file.name == "lakefile.toml" || file.hasExt "lean");
  sources = fileset.toSource {
    root = ../../.;
    fileset = fileset.unions [
      ../../lakefile.toml
      (packageSources ../../packages)
      (packageSources ../../services)
      (leanSources ../../lean-tests)
      (leanSources ../../nixos-tests)
      (leanSources ../../examples/headless)
      (leanSources ../../docs/manual)
      ../../HydraDocsMain.lean
    ];
  };
  linkageCommands = {
    psql = [
      "${pkgs.postgresql}/bin/psql"
      "--version"
    ];
    interpreter = [
      "${leanRuntime.productionLibrary}/bin/hydra-lean"
      "--version"
    ];
  }
  // pkgs.lib.listToAttrs (
    map
      (
        name:
        pkgs.lib.nameValuePair name [
          (pkgs.lib.getExe leanRuntime.programs.${name})
        ]
      )
      [
        "hydra-managed-warm-scaler-postgres"
        "hydra-managed-warm-setup-postgres"
        "hydra-managed-warm-issuer-postgres"
        "hydra-scheduler-postgres"
        "hydra-evaluation-reconciler-postgres"
        "hydra-lean-evaluator"
        "hydra-web-gateway"
        "hydra-worker"
        "hydra-managed-warm-worker-postgres"
        "hydra-postgres-promote"
        "hydra-trigger-registry"
        "hydra-managed-admission-postgres"
      ]
  );
  linkageScript = pkgs.writeScript "check-postgres-linkage.py" ''
    #!${pkgs.python3}/bin/python3
    from collections import Counter
    import json
    import os
    from pathlib import Path
    import subprocess
    import sys

    commands = json.loads(Path(sys.argv[1]).read_text())
    report = {}
    for name, command in commands.items():
        env = os.environ | {"LC_ALL": "C", "LD_DEBUG": "bindings", "LD_BIND_NOW": "1"}
        result = subprocess.run(command, env=env, capture_output=True, timeout=25)
        if name in ("psql", "interpreter"):
            assert result.returncode == 0, (name, result.returncode, result.stderr.decode(errors="replace"))
        else:
            combined = result.stderr.lower() + result.stdout.lower()
            assert result.returncode >= 0 and b"usage:" in combined, (name, result.returncode)
        resolved = Counter()
        for line in result.stderr.splitlines():
            if b"[OPENSSL_" not in line or b"binding file" not in line:
                continue
            fields = line.split()
            if fields[1:3] != [b"binding", b"file"] or fields[5] != b"to":
                continue
            source, provider = (Path(fields[i].decode()) for i in (3, 6))
            if not source.name.startswith(("libpq.so", "libssl.so", "libcrypto.so")):
                continue
            resolved[f"{source.name} -> {provider.name}"] += 1
        bad = {k: v for k, v in resolved.items() if "lean" in k}
        assert not bad, f"{name}: OpenSSL symbols bound to Lean runtime: {bad}"
        report[name] = dict(resolved)
    print(json.dumps(report, indent=2, sort_keys=True))
  '';
in
{
  postgres-linkage =
    pkgs.runCommand "check-hydra-postgres-linkage" { } ''
      ${pkgs.python3}/bin/python3 ${linkageScript} ${pkgs.writeText "postgres-linkage-commands.json" (builtins.toJSON linkageCommands)} > "$out"
    '';

  lean-imports =
    # Normal builds check only packages they use. Check every package's pins here.
    assert builtins.deepSeq workspace.packages true;
    pkgs.runCommand "check-hydra-lean-imports" { } ''
      ${leanToolchain}/bin/lean -DwarningAsError=true --run ${../LeanImports.lean} ${sources} > "$out"
      if ! ${pkgs.diffutils}/bin/diff -u ${../lean-imports.json} "$out"; then
        echo 'Regenerate the Lean import graph from the repository root:' >&2
        echo 'lean --run packaging/LeanImports.lean --update-imports' >&2
        exit 1
      fi
    '';

  hydra-lean-interface-client =
    pkgs.runCommand "check-hydra-lean-interface-client" { allowedReferences = [ ]; }
      ''
        cd "$TMPDIR"
        unset LEAN_SRC_PATH
        export LEAN_PATH="${interface}/lib/lean"
        cp ${../InterfaceClient.lean} InterfaceClient.lean
        ${interface.leanToolchain}/bin/lean -DwarningAsError=true -o InterfaceClient.olean --run InterfaceClient.lean
        test -s InterfaceClient.olean
        touch "$out"
      '';
}
