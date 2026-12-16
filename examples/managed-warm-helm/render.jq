# Render data only. The operator retains and authenticates all three inputs.
def require($p; $why): if $p then . else error($why) end;
def ipv4:
  type == "string" and (split(".") | length == 4 and all(.[]; test("^(0|[1-9][0-9]{0,2})$") and tonumber <= 255));
def absolute: type == "string" and startswith("/");
def hex($n): type == "string" and length == $n and test("^[0-9a-f]+$");

require(length == 3; "expected setup, installed pins and site") |
.[0] as $setup | .[1] as $pins | .[2] as $site |
$pins.managedWarmQueue as $q | $q.rule as $r | $r.placements[0] as $w |
require(($setup | {host, port, project, jobset}) == ($pins | {host, port, project, jobset})
        and $setup.rule == $r and $setup.evaluationPlacement == $q.evaluationPlacement
        and ($r.placements | length) == 1 and ($w.claimant | type) == "string";
        "installation policy mismatch") |
require(($q.scope | hex(64)) and ($q.wireHistory | hex(64))
        and $q.evaluator.pool == "evaluation" and $q.destination.pool == "warm"
        and $q.evaluator.ledgerHistory != $q.destination.ledgerHistory
        and all($q.evaluator, $q.destination; (.ledgerHistory | hex(32))
          and (.evaluationOrigin | hex(64)) and (.realizationOrigin | hex(64))
          and .evaluationOrigin != .realizationOrigin); "invalid or crossed histories") |
require(($site.installation | hex(64)) and ($site.builderService | ipv4)
        and ($site.source.evaluationArgs | type == "array" and all(.[]; type == "string"))
        and ($site.cache | type == "string" and length > 0)
        and ($site.unit | type == "string" and endswith(".service"))
        and ($site.system | type == "string" and length > 0)
        and ($site.profiles.gateway == "/run/hydra/pg_service.conf")
        and all($site | (.source.source, .execution, .journal, .systemctl, .ss, .psql, .iets,
                         .profiles.reconciler, .profiles.scheduler, .profiles.worker, .profiles.host); absolute);
        "missing site identity or absolute paths") |
def service($role; $name): {service:$name, serviceFile:$site.profiles[$role]};
def queue($role):
  (if $role == "gateway" then "_ro" else "" end) as $suffix |
  $q | .evaluator += {registry:service($role;"source_ro"), ledger:service($role;"ledger"+$suffix)}
     | .destination += {registry:service($role;"managed"+$suffix), ledger:service($role;"managed"+$suffix)};
def fleet($role): {
  postgres:service($role;"managed"), history:$q.destination.ledgerHistory, scope:$q.scope,
  wireHistory:$q.wireHistory, pool:$q.destination.pool, claimants:[$w.claimant],
  resourceLimits:$q.destination.resourceLimits
};
{host:$pins.host, port:$pins.port} as $evaluator |
{host:$site.builderService, port:20070, claimant:$w.claimant, timeoutMs:60000} as $route |
{route:$route, profile:$w.profile, realizationBatch:2} as $visitor |
{project:$pins.project, jobset:$pins.jobset} as $key |
{
  gateway:{
    jobsets:[($site.source | {source, evaluationArgs}) + {project:$key.project, name:$key.jobset,
             selections:[($r | {name, output})]}],
    remote:({
      registry:{backend:"postgres", executable:$site.psql, postgres:service("gateway";"source")},
      profiles:[$key + {profile:$r.profile, managedExecution:true}],
      evaluator:($evaluator + {authority:$r.authority, iets:$site.iets}),
      managedWarmQueue:queue("gateway")
    } + (if $site.namedPublication then {namedPublication:$site.namedPublication} else {} end))
  },
  reconciler:($key + $evaluator + {managedWarmQueue:queue("reconciler")}),
  scheduler:(fleet("scheduler") + $visitor + {
    registry:service("scheduler";"managed"), worker:$w.worker,
    evaluationOrigin:$q.destination.evaluationOrigin, realizationOrigin:$q.destination.realizationOrigin,
    controlledIntake:true, admissionBatch:1, interval:500
  }),
  worker:(fleet("worker") + {
    claimant:$w.claimant, host:"0.0.0.0", port:$route.port, directory:$site.execution,
    launchScopes:[{key:$w.profile, systems:[$site.system]}],
    advertisedDerivationCaches:{($w.profile):$site.cache}
  }),
  host:(fleet("host") + $visitor + {
    ss:$site.ss, actuator:(($site | {unit, systemctl, installation, journal}) + {claimant:$w.claimant})
  })
}
