# Render data only. The operator retains and authenticates each input.
def require($p; $why): if $p then . else error($why) end;
def ipv4:
  type == "string" and (split(".") | length == 4 and all(.[]; test("\\A(0|[1-9][0-9]{0,2})\\z") and tonumber <= 255));
def client_host:
  ipv4 or (
    type == "string" and length <= 255 and
    (rtrimstr(".") | split(".") |
      all(.[]; length <= 63 and test("\\A[A-Za-z0-9_](?:[A-Za-z0-9_-]*[A-Za-z0-9_])?\\z"))
      and (last | test("\\A(?:[0-9]+|0[xX][0-9A-Fa-f]*)\\z") | not))
  );
def absolute: type == "string" and startswith("/");
def hex($n): type == "string" and length == $n and test("\\A[0-9a-f]+\\z");

require(length == 3; "expected setup, installed pins and site") |
$ARGS.named as $options |
require($options == {} or (($options | keys) == ["receipt"] and
        ($options.receipt | type == "array" and length == 1)); "expected exactly one successor receipt") |
.[0] as $setup | .[1] as $pins | .[2] as $site |
require(($setup.reserveWhileCold // false) == false and ($pins.reserveWhileCold // false) == false;
        "the host controller requires controlled intake") |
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
require(($site.installation | hex(64)) and ($site.builderService | client_host)
        and ($site.source.evaluationArgs | type == "array" and all(.[]; type == "string"))
        and ($site.cache | type == "string" and length > 0)
        and ($site.unit | type == "string" and endswith(".service"))
        and ($site.system | type == "string" and length > 0)
        and ($site.profiles.gateway == "/run/hydra/pg_service.conf")
        and all($site | (.source.source, .execution, .journal, .systemctl, .ss, .psql, .iets,
                         .profiles.reconciler, .profiles.scheduler, .profiles.worker, .profiles.host); absolute);
        "missing site identity or absolute paths") |
# The optional receipt file is a separately authenticated positive reply.
# It replaces only the controller role fields. Never rewrite initial pins.
require(($q | has("controllerTerm") | not); "controller term in shared queue") |
(if $setup.issue == null then
   require($options == {} and ($pins | has("controllerTerm") | not); "unexpected controller term") | {}
 else
   $pins.controllerTerm as $initial |
   require(($setup.issue.holder | hex(64)) and $setup.issue.installation == $site.installation
           and $initial == {history:$q.destination.ledgerHistory, installation:$site.installation,
                            claimant:$w.claimant, holder:$setup.issue.holder, number:"0"};
           "wrong initial controller term") |
   if $options == {} then {controllerTerm:$initial}
   else
     $options.receipt[0] as $t |
     require($t == ($initial + {holder:$t.holder, number:$t.number}) and ($t.holder | hex(64))
             and ($t.number | type == "string" and test("\\A[1-9][0-9]{0,18}\\z")
                  and (length < 19 or . <= "9223372036854775807")); "invalid controller receipt") |
     {controllerTerm:$t}
   end
 end) as $controller |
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
  scheduler:(fleet("scheduler") + $visitor + $controller + {
    registry:service("scheduler";"managed"), worker:$w.worker,
    evaluationOrigin:$q.destination.evaluationOrigin, realizationOrigin:$q.destination.realizationOrigin,
    controlledIntake:true, admissionBatch:1, interval:500
  }),
  worker:(fleet("worker") + {
    claimant:$w.claimant, host:"0.0.0.0", port:$route.port, directory:$site.execution,
    launchScopes:[{key:$w.profile, systems:[$site.system]}],
    advertisedDerivationCaches:{($w.profile):$site.cache}
  }),
  host:(fleet("host") + $visitor + $controller + {
    ss:$site.ss, actuator:(($site | {unit, systemctl, installation, journal}) + {claimant:$w.claimant})
  })
}
