"""Deploy copies of the packaged web entrypoint with one authority per lane."""

import re
from html.parser import HTMLParser
from urllib.parse import urljoin
from shlex import join


NAMESPACE = "hydra"
AUTHORITY = "cluster-evaluator"
PROJECT = "cluster"
REPLICAS = ("primary", "replacement")
SERVICE_FILE = "/run/hydra-credentials/pg_service.conf"


class EvaluationForm(HTMLParser):
    def __init__(self):
        super().__init__()
        self.form = None
        self.triggers = []

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if tag == "form":
            self.form = values
        if tag == "input" and values.get("name") == "triggerId":
            assert self.form and values["type"] == "hidden"
            assert self.form["method"].lower() == "post"
            self.triggers.append((self.form["action"], values["value"]))

    def handle_endtag(self, tag):
        if tag == "form":
            self.form = None


def cluster_ip(kube, service):
    return kube.succeed(join([
        "k3s", "kubectl", "-n", NAMESPACE, "get", "service", service, "-o", "jsonpath={.spec.clusterIP}",
    ])).strip()


def gateway_config(lane, evaluator_ip):
    profile = lane["evaluator"]
    return {
        "tools": {"store": "local"},
        "jobsets": [{
            "project": PROJECT,
            "name": lane["name"],
            "source": profile["source"],
            "evaluationArgs": profile["evaluationArgs"],
            "selections": [{"name": lane["output"], "output": "out"}],
        }],
        "remote": {
            "evaluator": {"authority": AUTHORITY, "host": evaluator_ip, "port": 50060},
            "profiles": [{"project": PROJECT, "jobset": lane["name"], "profile": profile["key"]}],
            "registry": {"backend": "postgres", "postgres": {
                "service": lane["database"], "serviceFile": SERVICE_FILE,
            }},
            "reservations": {"pool": lane["pool"], "slots": 1},
            "realizationWorker": {
                "name": lane["worker"],
                "host": lane["workerIP"],
                "port": lane["workerPort"],
                "profiles": [lane["realization"]],
            },
        },
    }


def object_(kind, name, spec, *, api="v1"):
    return {"apiVersion": api, "kind": kind, "metadata": {"name": name, "namespace": NAMESPACE}, "spec": spec}


def labels(replica):
    return {"app": "hydra-web", "replica": replica}


def serve_web(lane, index):
    port = 3000 + index
    name = lane["name"]
    path = f"/jobset/{PROJECT}/{name}"
    return {
        "name": f"web-{name}",
        "image": "@imageRef@",
        "imagePullPolicy": "Never",
        "command": ["@web@", f"/etc/hydra/{name}.json", str(port), str(8089 + index)],
        "env": [
            {"name": "HYDRA_WEB_PUBLIC_ORIGIN", "value": "http://" + lane["authority"]},
            {"name": "HYDRA_WEB_STATE_DIR", "value": "/run/hydra"},
            {"name": "TMPDIR", "value": "/run/hydra"},
            {"name": "HOME", "value": "/run/hydra"},
            {"name": "LEAN_NUM_THREADS", "value": "2"},
            {"name": "PGSERVICEFILE", "value": SERVICE_FILE},
        ],
        "volumeMounts": [
            {"name": "credentials", "mountPath": "/run/hydra-credentials", "readOnly": True},
            {"name": "config", "mountPath": "/etc/hydra", "readOnly": True},
            {"name": f"state-{name}", "mountPath": "/run/hydra"},
        ],
        "readinessProbe": {"exec": {"command": [
            "@curl@", "--fail", "--silent", "--max-time", "2",
            "--header", "Host: " + lane["authority"], f"http://127.0.0.1:{port}{path}",
        ]}, "periodSeconds": 2, "timeoutSeconds": 3},
    }


def forward_loopback(lane, index):
    return {
        "name": f"proxy-{lane['name']}",
        "image": "@imageRef@",
        "imagePullPolicy": "Never",
        "command": ["@socat@", f"TCP4-LISTEN:{8000 + index},reuseaddr,fork", f"TCP4:127.0.0.1:{3000 + index}"],
        "ports": [{"name": f"http-{lane['name']}", "containerPort": 8000 + index}],
    }


def frontend(replica, host, lanes, count):
    app = labels(replica)
    sections = "\n".join(
        f"""printf '[%s]\\nhost=hydra-db-rw.hydra.svc.cluster.local\\ndbname=%s\\nuser=%s\\npassword=%s\\ntarget_session_attrs=read-write\\n@pgTimeouts@\\n' \
          '{lane["database"]}' '{lane["database"]}' "$PG_FIXTURE_USER" "$PG_FIXTURE_PASSWORD"
""" for lane in lanes
    )
    credentials = {
        "name": "credentials",
        "image": "@imageRef@",
        "imagePullPolicy": "Never",
        "command": ["@bash@", "-eu", "-c", f"umask 077\n{{\n{sections}\n}} > {SERVICE_FILE}"],
        "env": [
            {"name": name, "valueFrom": {"secretKeyRef": {"name": "hydra-db-app", "key": field}}}
            for name, field in (("PG_FIXTURE_USER", "username"), ("PG_FIXTURE_PASSWORD", "password"))
        ],
        "volumeMounts": [{"name": "credentials", "mountPath": "/run/hydra-credentials"}],
    }
    return object_("Deployment", f"hydra-web-{replica}", {
        "replicas": count,
        "selector": {"matchLabels": app},
        "template": {"metadata": {"labels": app}, "spec": {
            "automountServiceAccountToken": False,
            "nodeSelector": {"kubernetes.io/hostname": host},
            "initContainers": [credentials],
            "containers": [
                component
                for index, lane in enumerate(lanes)
                for component in (serve_web(lane, index), forward_loopback(lane, index))
            ],
            "volumes": [
                {"name": "credentials", "emptyDir": {"medium": "Memory"}},
                {"name": "config", "configMap": {"name": "hydra-web"}},
                *({"name": f"state-{lane['name']}", "emptyDir": {}} for lane in lanes),
            ],
        }},
    }, api="apps/v1")


class WebDeployment:
    """Keep a stable browser Service while replacing the gateway process."""

    def __init__(self, kube, timeout):
        self.kube = kube
        self.timeout = timeout

    def kubectl(self, *args):
        return self.kube.succeed(join(["k3s", "kubectl", "-n", NAMESPACE, *args]), timeout=self.timeout)

    def install(self, lanes, evaluator_ip, gateway, hosts=("kube2", "kube3"), listener="http", *, concurrent=False):
        self.lanes = lanes
        self.hosts = hosts
        self.active = "primary"
        config_map = {
            "apiVersion": "v1", "kind": "ConfigMap", "metadata": {"name": "hydra-web", "namespace": NAMESPACE},
            "data": {lane["name"] + ".json": json.dumps(gateway_config(lane, evaluator_ip)) for lane in lanes},
        }
        resources = [config_map]
        for replica, host in zip(REPLICAS, hosts):
            deployment = frontend(replica, host, lanes, int(concurrent or replica == self.active))
            if concurrent:
                # Witness requests and replies at each pod's existing loopback forwarder.
                for container in deployment["spec"]["template"]["spec"]["containers"]:
                    if container["name"].startswith("proxy-"):
                        container["command"].insert(1, "-v")
            resources.append(deployment)
        for index, lane in enumerate(lanes):
            name = lane["name"]
            resource = f"hydra-web-{name}"
            resources.append(object_("Service", resource, {
                "selector": {"app": "hydra-web"} if concurrent else labels(self.active),
                "ports": [{"name": "http", "port": 8000 + index, "targetPort": f"http-{name}"}],
            }))
            resources.append(object_("HTTPRoute", resource, {
                "parentRefs": [{"name": gateway, "sectionName": listener}],
                "hostnames": [lane["hostname"]],
                "rules": [{
                    # The packaged loopback listener uses Catalyst's peer address.
                    "filters": [{"type": "RequestHeaderModifier", "requestHeaderModifier": {
                        "remove": ["X-Forwarded-For", "X-Forwarded-Host", "X-Forwarded-Proto"],
                    }}],
                    "backendRefs": [{"name": resource, "port": 8000 + index}],
                }],
            }, api="gateway.networking.k8s.io/v1"))
        manifest = json.dumps({"apiVersion": "v1", "kind": "List", "items": resources})
        self.kube.succeed(
            join(["printf", "%s", manifest]) + " | " + join(["k3s", "kubectl", "apply", "-f", "-"]),
            timeout=self.timeout,
        )
        if concurrent:
            # Cold sandbox and init-container startup can consume the entire
            # rollout budget before either application has served a probe.
            self.wait_for_initial_pods()
        self.wait_for_frontend(self.active)
        if concurrent:
            self.wait_for_frontend("replacement")
        for lane in lanes:
            route = f"httproute/hydra-web-{lane['name']}"
            for condition in ("Accepted", "ResolvedRefs"):
                status = '{.status.parents[0].conditions[?(@.type=="' + condition + '")].status}'
                self.kubectl("wait", f"--for=jsonpath={status}=True", route, "--timeout=120s")

    def wait_for_initial_pods(self):
        def both_pods():
            pods = postgres_objects(self.kube, "pods", "-l", "app=hydra-web")["items"]
            live = [pod["metadata"] for pod in pods if not pod["metadata"].get("deletionTimestamp")]
            if sorted(meta["labels"]["replica"] for meta in live) == sorted(REPLICAS):
                return ["pod/" + meta["name"] for meta in live]
            return None

        # Watch exact pod names so an empty or partial selector cannot pass.
        pods = postgres_eventually(both_pods, "both initial frontend pods")
        self.kubectl("wait", "--for=jsonpath={.status.phase}=Running", "--timeout=150s", *pods)

    def wait_for_frontend(self, replica):
        self.kubectl("rollout", "status", f"deployment/hydra-web-{replica}", "--timeout=120s")

    def pod(self, replica):
        selector = ",".join(f"{key}={value}" for key, value in labels(replica).items())
        (pod,) = json.loads(self.kubectl("get", "pods", "-l", selector, "-o", "json"))["items"]
        return pod

    def replace(self):
        origin = REPLICAS.index(self.active)
        old = self.pod(self.active)
        self.kubectl("scale", f"deployment/hydra-web-{self.active}", "--replicas=0")
        self.kubectl("wait", "--for=delete", f"pod/{old['metadata']['name']}", "--timeout=120s")
        self.active = REPLICAS[1 - origin]
        self.kubectl("scale", f"deployment/hydra-web-{self.active}", "--replicas=1")
        self.wait_for_frontend(self.active)
        new = self.pod(self.active)
        assert old["metadata"]["uid"] != new["metadata"]["uid"]
        assert old["spec"]["nodeName"] == self.hosts[origin] and new["spec"]["nodeName"] == self.hosts[1 - origin]
        for lane in self.lanes:
            service = f"hydra-web-{lane['name']}"
            self.kubectl("patch", f"service/{service}", "--type=merge", "-p", json.dumps({
                "spec": {"selector": labels(self.active)},
            }))

    def check_origin(self, lane, index):
        url = f"http://127.0.0.1:{3000 + index}/jobset/{PROJECT}/{lane['name']}"

        def status(*headers):
            return self.kubectl(
                "exec", f"deployment/hydra-web-{self.active}", "-c", f"web-{lane['name']}", "--",
                "@curl@", "--silent", "--output", "/dev/null", "--max-time", "5", "--write-out", "%{http_code}",
                *headers, url,
            ).strip()

        assert status("--header", "Host: " + lane["authority"]) == "200"
        assert status("--header", "Host: " + lane["hostname"]) == "403"
        assert status("--header", "Host: " + lane["authority"], "--header", "X-Request-Base: http://other.test/") == "403"

    def query(self, lane, statement):
        args = (
            "exec", f"deployment/hydra-web-{self.active}", "-c", f"web-{lane['name']}", "--",
            "@psql@", "--no-psqlrc", "--no-password", "--quiet", "--no-align", "--tuples-only", "--set=ON_ERROR_STOP=1",
            f"--dbname=service={lane['database']}", "--command", statement,
        )
        # A stale Service connection can outlive promotion. Retry only read probes,
        # checking the first returned value before any browser replay.
        if statement.lstrip().startswith("SELECT"):
            command = join(["timeout", "15", "k3s", "kubectl", "-n", NAMESPACE, *args])
            return self.kube.wait_until_succeeds(command, timeout=self.timeout).strip()
        return self.kubectl(*args).strip()

    def provision_invocation_range(self, lane, start, end):
        assert self.query(lane, "SELECT count(*) FROM hydra_jobset_run_registry.runs") == "0"
        self.query(lane, "ALTER SEQUENCE hydra_jobset_run_registry.invocations "
                   f"MINVALUE {start} MAXVALUE {end} START WITH {start} RESTART WITH {start}")

    def receipt(self, lane):
        return json.loads(self.query(lane, """
            SELECT json_build_object('invocation', invocation, 'trigger', convert_from(trigger_id, 'UTF8'),
              'submission', encode(submission, 'hex'), 'binding', encode(binding, 'hex'))
            FROM hydra_jobset_run_registry.runs;
        """))

    def registration(self, lane):
        return json.loads(self.query(lane, """
            SELECT json_build_object('request', request_id, 'invocation', invocation, 'attempt', attempt,
              'name', encode(name, 'hex'), 'selection', encode(selection, 'hex'),
              'ordinal', ordinal, 'evidence', encode(evidence, 'hex'))
            FROM hydra_realization_registration.bindings;
        """))

    def grant(self, lane):
        return json.loads(self.query(lane, """
            SELECT json_build_object('request', request_id, 'generation', generation,
              'operation', operation, 'claimant', claimant, 'assignment', assignment,
              'descriptor', convert_from(descriptor, 'UTF8'))
            FROM hydra_reserved_launch_completion.recoverable_grants;
        """))

    def execution(self, lane):
        return json.loads(self.query(lane, """
            SELECT json_build_object('occurrence', convert_from(l.occurrence, 'UTF8'),
              'boundary', encode(l.boundary, 'hex'), 'state', l.state, 'held', s.held,
              'quiescence', convert_from(l.quiet_evidence, 'UTF8'))
            FROM hydra_reserved_launch_completion.slot_grants AS s
              JOIN hydra_reserved_launch_completion.recoverable_grants AS g USING (request_id, generation, operation)
              JOIN hydra_reserved_launch_completion.launches AS l USING (request_id, generation, assignment);
        """))


class Browser:
    """Follow the Perl UI's real evaluation form through Envoy Gateway."""

    def __init__(self, guest, address, port, lane, timeout):
        self.guest = guest
        self.timeout = timeout
        self.lane = lane
        hostname = lane["hostname"]
        self.origin = f"http://{hostname}:{port}"
        self.url = self.origin + f"/jobset/{PROJECT}/{lane['name']}"
        self.curl = ["@curl@", "--noproxy", "*", "--fail-with-body", "--silent", "--show-error", "--max-time", "5",
                     "--resolve", f"{hostname}:{port}:{address}"]

    def detail_command(self):
        return join(self.curl + ["--header", "Accept: application/json", self.url])

    def wait_ready(self):
        self.guest.wait_until_succeeds(self.detail_command(), timeout=self.timeout)

    def _get_once(self, accept):
        # Ingress can return 502 between successful reads during promotion.
        # Keep transient GET failures inside the caller's single polling budget.
        code, output = self.guest.execute(join(self.curl + [
            "--no-fail-with-body", "--header", f"Accept: {accept}", "--write-out", r"\n%{http_code}", self.url,
        ]))
        body, separator, status = output.rstrip("\r\n").rpartition("\n")
        if code in (7, 28, 52, 55, 56) and status == "000":
            print(f"Retrying GET {self.url} after curl exit {code}", flush=True)
            return None
        assert code == 0 and separator, (code, output)
        if status in ("502", "503", "504"):
            print(f"Retrying GET {self.url} after HTTP {status}", flush=True)
            return None
        assert status == "200" and body, (status, body)
        return body

    def form(self):
        html = postgres_eventually(lambda: self._get_once("text/html"), "evaluation form", self.timeout.total_seconds())
        parser = EvaluationForm()
        parser.feed(html)
        ((action, token),) = parser.triggers
        self.action = urljoin(self.url, action)
        assert self.action == self.url and re.fullmatch("[0-9a-f-]{36}", token), html
        return token

    def reject_foreign_origin(self, token):
        result = self.guest.succeed(join(self.curl + [
            "--no-fail-with-body", "--header", "Origin: http://other.test",
            "--data-urlencode", f"triggerId={token}", "--output", "/dev/null", "--write-out", "%{http_code}", self.action,
        ]))
        assert result.strip() == "403", result

    def submit(self, token, *, replay=False):
        # During replacement a successful GET can precede a lost POST reply.
        # Retry only a previously committed submission, with the same token.
        retry = ["--max-time", "10", "--retry", "3", "--retry-max-time", "30"] if replay else []
        result = self.guest.succeed(join(self.curl + retry + [
            "--header", f"Origin: {self.origin}", "--referer", self.url,
            "--data-urlencode", f"triggerId={token}", "--output", "/dev/null", "--write-out", "%{http_code} %{redirect_url}", self.action,
        ]))
        assert result.strip() == "303 " + self.url, result

    def _latest_once(self):
        body = self._get_once("application/json")
        if body is None:
            return None
        run = json.loads(body)["latest"]
        assert isinstance(run, dict) and type(run["id"]) is int, run
        return run

    def latest(self):
        return postgres_eventually(self._latest_once, "latest run", self.timeout.total_seconds())

    def wait_for_evaluation(self, invocation):
        def sealed():
            run = self._latest_once()
            if run is None:
                return False
            assert run["id"] == invocation and run["evaluation"]["status"] in ("pending", "succeeded"), run
            return run["evaluation"]["status"] == "succeeded"

        postgres_eventually(sealed, f"evaluation seal for run {invocation}")

    def wait_for_result(self, invocation, *, evaluation):
        def completed():
            run = self._latest_once()
            if run is None:
                return None
            assert run["id"] == invocation and run["evaluation"]["status"] in ("pending", evaluation), run
            (build,) = run["builds"]
            assert build["status"] in ("pending", "running", "succeeded"), run
            assert run["status"] in ("pending", evaluation), run
            if run["status"] == "succeeded":
                assert build["status"] == run["evaluation"]["status"] == "succeeded", run
            if build["status"] != "succeeded":
                return None
            expected = self.lane["realization"]
            assert build["worker"] == self.lane["worker"] and build["selection"] == {
                "name": self.lane["output"], "output": "out",
            }, run
            assert (build["derivationPath"], build["outputPath"]) == (expected["derivationPath"], expected["outputPath"]), run
            # After evaluation seals, the run can still be checking retained
            # reports. Keep polling until its aggregate status catches up.
            if run["evaluation"]["status"] != evaluation or run["status"] != evaluation:
                return None
            return run

        return postgres_eventually(completed, f"build result for run {invocation}", self.timeout.total_seconds())
