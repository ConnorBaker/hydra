import shlex
from datetime import timedelta

deadline = timedelta(seconds=90)
state = tools["state"]
nix, nix_store = tools["nix"], tools["nixStore"]
destination = f"local?root={state}/receiver&store=/nix/store"
roots = f"{state}/roots"
origin = "http://worker:5000"
inputs = "http://evaluator:5000"
curl = [tools["curl"], "--fail-with-body", "-sS", "--max-time", "10"]
url = "http://127.0.0.1:18090/api/v1/jobsets/demo/build"
trigger = {"force": False, "triggerId": "retained-once"}


def save(node, name, data):
    path = f"{state}/{name}.json"
    node.succeed("umask 077; " + shlex.join(["printf", "%s", json.dumps(data)]) + f" > {path}")
    return path


def sql(statement, node=controller):
    return node.succeed(shlex.join([
        tools["pgAdmin"], "-u", "postgres", "--", tools["psql"], "-XAtq", "-v", "ON_ERROR_STOP=1",
        "hydra", "-c", statement,
    ])).strip()


def invalid(node, *paths, store="local"):
    return set(node.succeed(shlex.join([
        nix_store, "--store", store, "--check-validity", "--print-invalid", "--", *paths,
    ])).splitlines())


def serve(node, label, endpoint):
    key = f"{state}/cache.key"
    node.succeed(f"umask 077; {nix} key generate-secret --key-name {label} > {key}")
    public = node.succeed(f"{nix} key convert-secret-to-public < {key}").strip()
    node.succeed("systemctl start nix-serve")
    controller.wait_until_succeeds(shlex.join(curl + [endpoint + "/nix-cache-info"]), timeout=deadline)
    return public


def trust(node, keys):
    text = "extra-trusted-public-keys = " + " ".join(keys)
    node.succeed(shlex.join(["printf", "%s\\n", text]) + " > /run/retained-trust.conf")


def address(host):
    return controller.succeed(f"getent ahostsv4 {host}").split()[0]


def register():
    return json.loads(controller.succeed(shlex.join(curl + [
        "-H", "Content-Type: application/json", "--data-binary", json.dumps(trigger), url + "/trigger",
    ])))


def detail():
    return json.loads(controller.succeed(shlex.join(curl + [url])))["jobset"]["latest"]


start_all()
for node in (controller, evaluator, worker):
    node.wait_for_unit("multi-user.target", timeout=deadline)
    node.wait_for_unit("nix-daemon.socket", timeout=deadline)

with subtest("Provision one writer with a separate PostgreSQL routing authority"):
    for node in (controller, routes):
        node.wait_for_unit("postgresql-setup.service", timeout=deadline)
        sql("GRANT EXECUTE ON FUNCTION pg_catalog.pg_control_system() TO hydra", node)
    identity = "SELECT system_identifier FROM pg_control_system()"
    data_id, route_id = int(sql(identity)), int(sql(identity, routes))
    assert data_id != route_id
    authority = dict(service="authority", serviceFile=tools["services"], database="hydra",
                     systemId=route_id, dataSystemId=data_id)
    scope = "retained"
    # The provision command reads only the original gate. No standby is deployed.
    plan = save(controller, "plan", dict(
        request=dict(scope=scope, operation="provision", expected=dict(writer="writer", epoch=0),
                     candidate=dict(writer="unused", epoch=1), watermark=dict(lineage=f"postgres:{data_id}", offset=0)),
        old="host=/run/postgresql dbname=hydra user=postgres", candidate="service=unused",
        systemId=data_id, sourceTimeline=1, routeAuthority=authority,
    ))
    controller.succeed(shlex.join([tools["promoter"], tools["psql"], tools["sqlite"], "provision", plan]))
    sql("GRANT USAGE ON SCHEMA hydra_authority_gate TO hydra; "
        "GRANT EXECUTE ON FUNCTION hydra_authority_gate.admit(text, text, numeric) TO hydra")
    route = dict(scope=scope, postgres=authority,
                 writers=[dict(writer="writer", service="writer", serviceFile=tools["services"])])
    registry = dict(backend="postgres", executable=tools["psql"], postgresRoute=route)

with subtest("Stage only the controller derivation and leave the managed worker cold"):
    drv = evaluator.succeed(f"{nix}-instantiate --store daemon {tools['jobs']} -A ci.job").strip()
    output = evaluator.succeed(f"{nix_store} --store local -q --outputs {drv}").strip()
    refs = evaluator.succeed(f"{nix_store} --store local -q --references {drv}").splitlines()
    dependency, = [p for p in refs if p.endswith("-routed-input")]
    assert invalid(evaluator, drv, dependency, output) == {output}
    for node in (controller, worker):
        assert invalid(node, drv, dependency, output) == {drv, dependency, output}

    input_key = serve(evaluator, "input-1", inputs)
    output_key = serve(worker, "output-1", origin)
    trust(worker, cache_keys(worker, nix, state, "worker-base", input_key))
    trust(controller, [output_key])
    controller.succeed(shlex.join([nix, "copy", "--derivation", "--from", inputs, "--to", "local",
                                   "--option", "extra-trusted-public-keys", input_key, drv]), timeout=deadline)
    assert invalid(controller, drv, dependency, output) == {output}
    assert invalid(controller, dependency, output, store=destination) == {dependency, output}
