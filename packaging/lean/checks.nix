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
  # Check the documented help path, not parser-specific missing-argument diagnostics.
  # The managed helper only accepts internal build commands and has no help mode.
  // pkgs.lib.mapAttrs (
    name: drv: [ (pkgs.lib.getExe drv) ] ++ pkgs.lib.optional (name != "hydra-managed-build") "--help"
  ) leanRuntime.programs;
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
        elif name == "hydra-managed-build":
            combined = result.stderr.lower() + result.stdout.lower()
            assert result.returncode >= 0 and b"expected a managed build command" in combined, (name, result.returncode)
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
            if not source.name.startswith(("libpq.so", "libssl.so", "libcrypto.so", "libhydra-lean-grpc", "libhydra-lib-sql-postgres-ffi")):
                continue
            resolved[f"{source.name} -> {provider.name}"] += 1
        bad = {k: v for k, v in resolved.items() if "lean" in k.split(" -> ", 1)[1]}
        assert not bad, f"{name}: OpenSSL symbols bound to Lean runtime: {bad}"
        report[name] = dict(resolved)
    print(json.dumps(report, indent=2, sort_keys=True))
  '';
in
{
  postgres-linkage = pkgs.runCommand "check-hydra-postgres-linkage" { } ''
    ${pkgs.python3}/bin/python3 ${linkageScript} ${pkgs.writeText "postgres-linkage-commands.json" (builtins.toJSON linkageCommands)} > "$out"
  '';

  postgres-tls =
    pkgs.runCommand "check-hydra-postgres-tls"
      {
        nativeBuildInputs = [
          pkgs.openssl
          pkgs.postgresql
          pkgs.python3
          leanRuntime.productionLibrary
        ];
      }
      ''
        ${pkgs.python3}/bin/python3 - <<'PY' > "$out"
        import os
        from pathlib import Path
        import socket
        import subprocess
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pgdata = root / "pgdata"
            certs = root / "certs"
            certs.mkdir(mode=0o700)
            ext = root / "openssl.cnf"
            ext.write_text(
                "[req]\ndistinguished_name=dn\nx509_extensions=v3_req\nprompt=no\n"
                "[dn]\nCN=127.0.0.1\n"
                "[v3_req]\nsubjectAltName=IP:127.0.0.1,DNS:localhost\n"
                "basicConstraints=CA:TRUE\n"
            )
            cert = certs / "server.crt"
            key = certs / "server.key"
            subprocess.run(
                [
                    "openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes",
                    "-days", "1", "-config", str(ext),
                    "-keyout", str(key), "-out", str(cert),
                ],
                check=True,
                capture_output=True,
            )
            key.chmod(0o600)
            subprocess.run(
                ["initdb", "-D", str(pgdata), "-U", "postgres", "--auth=trust", "--no-locale", "-E", "UTF8"],
                check=True,
                capture_output=True,
            )
            with socket.socket() as sock:
                sock.bind(("127.0.0.1", 0))
                port = sock.getsockname()[1]
            (pgdata / "postgresql.conf").open("a").write(
                f"\nlisten_addresses = '127.0.0.1'\n"
                f"port = {port}\n"
                f"ssl = on\n"
                f"ssl_cert_file = '{cert}'\n"
                f"ssl_key_file = '{key}'\n"
                f"ssl_ca_file = '{cert}'\n"
                f"unix_socket_directories = '{root}'\n"
            )
            (pgdata / "pg_hba.conf").write_text(
                "local all all trust\n"
                "hostssl all all 127.0.0.1/32 trust\n"
                "hostnossl all all 127.0.0.1/32 reject\n"
            )
            subprocess.run(
                ["pg_ctl", "-D", str(pgdata), "-l", str(root / "pg.log"), "-w", "start"],
                check=True,
                capture_output=True,
            )
            try:
                services = root / "pg_service.conf"
                services.write_text(
                    "[tls_check]\n"
                    f"host=127.0.0.1\n"
                    f"hostaddr=127.0.0.1\n"
                    f"port={port}\n"
                    "user=postgres\n"
                    "dbname=postgres\n"
                    "sslmode=verify-full\n"
                    f"sslrootcert={cert}\n"
                )
                services.chmod(0o600)
                probe = root / "TlsProbe.lean"
                probe.write_text(
                    "import HydraSqlPostgres.Service\n"
                    "def main (args : List String) : IO Unit := do\n"
                    "  let [psql, services] := args | throw (IO.userError \"expected psql services\")\n"
                    "  let target : Hydra.Sql.Postgres.ServiceTarget := ⟨\"tls_check\", services⟩\n"
                    "  let tx := (target.connection psql).transaction\n"
                    "  let ssl ← tx \"SELECT ssl FROM pg_stat_ssl WHERE pid = pg_backend_pid()\" true\n"
                    "  unless ssl == \"t\" do throw (IO.userError s!\"expected TLS session, got: {ssl}\")\n"
                    "  IO.println ssl\n"
                    "  Hydra.Sql.Postgres.closePool\n"
                )
                env = dict(os.environ)
                env.pop("HYDRA_SQL_DISABLE_FFI", None)
                result = subprocess.run(
                    ["hydra-lean", "--run", str(probe), "${pkgs.postgresql}/bin/psql", str(services)],
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                assert result.returncode == 0, f"hydra-lean TLS probe failed: {result.returncode}\nstdout={result.stdout}\nstderr={result.stderr}"
                assert result.stdout.strip() == "t", f"unexpected TLS probe output: {result.stdout!r}"
                print("ok: ssl=t via hydra-lean libpq FFI (verify-full)")
            finally:
                subprocess.run(["pg_ctl", "-D", str(pgdata), "-m", "fast", "stop"], capture_output=True)
        PY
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
