"""Private Garage custody for the cold publication receiving fixture."""

import os


class PrivatePublicationCache:
    def __init__(self, machine, host, timeout):
        self.machine = machine
        self.host = host
        self.timeout = timeout
        self.settings = tools["privateCache"]

    def _run(self, *args):
        return self.machine.succeed(shlex.join([self.settings["control"], *args]), timeout=self.timeout)

    def provision(self):
        self.machine.wait_for_unit("garage.service", timeout=self.timeout)
        self.machine.wait_for_open_port(self.settings["port"], timeout=self.timeout)
        self._run("provision")

    def install_credentials(self, role, machine, target):
        assert role in ("publisher", "receiver"), role
        contents = self._run("credentials", role)
        path = self.machine.state_dir / ("private-cache-" + role)
        with open(path, "x", encoding="utf-8", opener=lambda name, flags: os.open(name, flags, 0o600)) as output:
            try:
                output.write(contents)
                output.flush()
                machine.copy_from_host(str(path), target)
            finally:
                path.unlink()

    def policy(self):
        return {"bucket": self.settings["bucket"], "region": self.settings["region"],
                "endpoint": f"http://{self.host}:{self.settings['port']}"}

    def selector(self):
        policy = self.policy()
        return f"s3://{policy['bucket']}?endpoint={policy['endpoint']}&region={policy['region']}&scheme=http"

    @staticmethod
    def _narinfo(path):
        assert path.startswith("/nix/store/") and len(path) > 44 and path[43] == "-", path
        return path[11:43] + ".narinfo"

    def verify_artifact(self, root, closure, trusted_key):
        assert root in closure and len(closure) >= 2, closure.keys()
        observed = json.loads(self._run("verify", trusted_key, root))
        assert set(observed) == set(closure), observed.keys()
        signer = trusted_key.split(":", 1)[0] + ":"
        result = {}
        for path, recorded in closure.items():
            row = observed[path]
            # This fixture uses input-addressed derivations, so the native
            # Nix check requires a valid signature at every path.
            assert not row.get("ca") and any(sig.startswith(signer) for sig in row["signatures"]), row
            assert {key: row[key] for key in ("narHash", "narSize", "references")} == recorded, row
            narinfo = self._narinfo(path)
            info = dict(line.split(": ", 1) for line in self._run("narinfo", narinfo).splitlines())
            assert info["StorePath"] == path and info["URL"].startswith("nar/"), info
            result[path] = info["URL"]
            for key in (narinfo, info["URL"]):
                self._run("check-anonymous", key)
        assert len(set(result.values())) == len(closure), result
        return result

    def require_reader_write_refused(self):
        self._run("check-receiver-write")

    def revoke_publisher(self, path):
        self._run("revoke-publisher", self._narinfo(path))

    def hide_member(self, object_key):
        self._run("hide-member", object_key)

    def restore_member(self, object_key):
        self._run("restore-member", object_key)
