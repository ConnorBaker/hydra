# HARNESS-NO-PRELOAD
use strict;
use warnings;
use File::Temp qw(tempdir);
use Test::More;
use HTTP::Request::Common qw(GET HEAD POST);
use HTTP::Response;
use JSON::MaybeXS qw(encode_json decode_json);

BEGIN {
    $ENV{HYDRA_DATA} = tempdir(CLEANUP => 1);
    mkdir "$ENV{HYDRA_DATA}/www" or die $!;
    delete $ENV{HYDRA_WEB_PUBLIC_ORIGIN};
    $ENV{HYDRA_JOBSET_GATEWAY_ONLY} = 1;
    $ENV{HYDRA_JOBSET_GATEWAY_ENDPOINT} = 'http://localhost';
}
use Catalyst::Test 'Hydra';

my $worker = {role => 'realization', name => '<agent>', systems => ['<system>'], profiles => undef,
              slots => 2, inUse => 0, endpoint => 'private'};
my $evaluator = {role => 'evaluation', name => '<agent>', systems => [], profiles => 1,
                 slots => undef, inUse => undef};
my $build = {selection => {name => ['test'], output => 'out'}, status => 'running'};
my $activity = {status => 'failed', evaluation => 'failed', builds => [$build]};
my $row = {project => 'p', name => 'j', enabled => JSON::MaybeXS::true, runId => 0,
           epoch => '45', activity => $activity};
my $pool = {evaluation => 'service', realization => 'pool', placement => 'advisory'};
my $direct = {evaluation => 'tool', realization => 'store', placement => 'direct'};
my $ops = {mode => 'remote', topology => $pool, machines => [$worker, $evaluator],
           evaluationSlots => undef, realizationSlots => undef,
           jobsets => [$row, {%$row, name => 'new', runId => undef, epoch => undef, activity => undef}]};
my @reads;
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path) = @_;
    push @reads, "$method $path";
    return HTTP::Response->new(200, '', [], encode_json({operations => $ops}));
};

sub page {
    my ($path, $type) = @_;
    return request(GET("http://localhost$path", Accept => $type // 'text/html'));
}

my $machines = page('/machines');
is($machines->code, 200, 'machine status');
unlike($machines->decoded_content, qr{Scheduler worker routes}, 'no scheduler roster for an ordinary pool');
like($machines->decoded_content, qr{&lt;agent&gt;.*&lt;system&gt;}s, 'escaped machine labels');
like($machines->decoded_content, qr{data-field="In use">0</td>}, 'observed zero');
like($machines->decoded_content, qr{data-field="In use">Unknown</td>}, 'usage missing');
my $roles = decode_json(page('/machines', 'application/json')->content)->{machines};
is(scalar @$roles, 2, 'a name can represent two roles');
ok(!exists $roles->[0]{endpoint}, 'unrecognized fields stay private');
my $runner = '/queue-runner-status';
my $status = decode_json(page($runner, 'application/json')->content);
is_deeply([@$status{qw(mode configured observed withoutRun unavailable)}],
          ['remote', 2, 1, 1, 0], 'progress scope');
is($status->{rows}[0]{builds}, 1, 'running build counted despite failed run');
is($status->{rows}[2]{evaluations}, 1, 'failed evaluation counted separately');
like(page($runner)->decoded_content, qr{Running.*view=builds}s, 'build status drill-down');
is_deeply(\@reads, [('GET /api/v1/operations') x 4], 'one operations read per page');
for my $path ('/machines', $runner) {
    is(request(HEAD "http://localhost$path")->code, 200, 'read-only HEAD');
    is(request(POST "http://localhost$path", Referer => 'http://localhost/')->code, 405, 'no POST');
}
{
    local $ops->{mode} = 'remote';
    local $ops->{evaluationSlots} = 3;
    local $ops->{jobsets} = [{%$row, activity => undef}];
    my $remote = decode_json(page($runner, 'application/json')->content);
    is($remote->{unavailable}, 1, 'registered, progress unknown');
    ok(!exists $remote->{rows}, 'no invented zero counts');
    like(page($runner)->decoded_content, qr{Evaluation</dt>\s*<dd[^>]*>3</dd>}, 'remote quota');
}
{
    local $ops->{mode} = 'local';
    local $ops->{topology} = $direct;
    local $ops->{machines} = [];
    my $html = page('/machines')->decoded_content;
    like($html, qr{No external Hydra executors are configured.*Iets on demand.*Nix store}s, 'describe direct execution');
    unlike($html, qr{<table|Unknown|Pool slots|Shared queue capacity}, 'no invented machine rows or capacity');
    like($html, qr{No worker labels reported.*Running <strong>1</strong>.*Succeeded <strong>0</strong>}s, 'direct build without a worker label');
    like($html, qr{href="[^"]*/queue-runner-status"}, 'runner details');
    unlike(page($runner)->decoded_content, qr{Shared slot limits|Unknown}, 'omit absent service limits');
    my $inventory = decode_json(page('/machines', 'application/json')->content);
    is_deeply($inventory->{machines}, [], 'tools are not machines');
    is_deeply($inventory->{topology}, $direct, 'typed mechanisms');
    is_deeply(decode_json(page($runner, 'application/json')->content)->{topology}, $direct, 'runner reports same mechanisms');
}
{
    local $ops->{machines} = [{%$worker, name => 'Nix store'}, {%$evaluator, name => 'Iets'}];
    my $html = page('/machines')->decoded_content;
    like($html, qr{Configured executors.*Nix store.*Iets}s, 'real routes are identified by configuration, not labels');
    local $ops->{topology} = undef;
    unlike(page('/machines')->decoded_content, qr{Nix store|Iets|No external Hydra}, 'unknown topology does not identify tools or workers');
    delete $ops->{topology};
    my $legacy = decode_json(page('/machines', 'application/json')->content);
    is_deeply($legacy->{machines}, [], 'legacy tool rows are ambiguous');
    ok(!defined $legacy->{topology}, 'legacy topology unavailable');
}
{
    local $ops->{mode} = 'remote';
    local $ops->{topology} = {evaluation => 'service', realization => 'worker', placement => 'direct', private => 'secret'};
    local $ops->{machines} = [{%$evaluator, profiles => undef}];
    my $html = page('/machines')->decoded_content;
    like($html, qr{Configured executors.*&lt;agent&gt;}s, 'configured route still visible without capacities');
    unlike($html, qr{Pool slots|Fixed profiles|Not advertised|In use}, 'omit entirely unavailable columns');
    unlike(page('/machines', 'application/json')->content, qr{private|secret}, 'no unrecognized topology fields');
    local $ops->{evaluationSlots} = 0;
    like(page($runner)->decoded_content, qr{Evaluation</dt>\s*<dd[^>]*>0</dd>}, 'reported zero is visible');
}
{
    local $ops->{mode} = 'scheduled';
    local $ops->{topology} = {map { $_ => 'scheduled' } qw(evaluation realization placement)};
    local $ops->{machines} = [$evaluator];
    like(page('/machines')->decoded_content, qr{did not report}, 'older gateway has no scheduler roster');
    local $ops->{realizationRoutes} = undef;
    like(page('/machines')->decoded_content, qr{did not report}, 'unavailable roster is not an empty list');
    $ops->{realizationRoutes} = [];
    like(page('/machines')->decoded_content, qr{lists no worker routes}, 'reported empty roster');
    $ops->{realizationRoutes} = ['18446744073709551615', '0', '7'];
    @reads = ();
    my $routes = page('/machines')->decoded_content;
    is_deeply(\@reads, ['GET /api/v1/operations'], 'one read for evaluator and worker routes');
    like($routes, qr{Gateway evaluator routes.*&lt;agent&gt;.*Scheduler worker routes.*Shared queue capacity}s,
        'separate gateway, scheduler and shared capacity observations');
    my @ids = $routes =~ m{<li class="list-inline-item"><code>([0-9]+)</code></li>}g;
    is_deeply(\@ids, $ops->{realizationRoutes}, 'realization claimant IDs once in configured order');
    unlike($routes, qr/Held grants/, 'unknown holds do not appear as zero');
    my $payload = page('/machines', 'application/json')->content;
    like($payload, qr/"realizationRoutes":\["18446744073709551615","0","7"\]/, 'claimant IDs remain decimal strings');
    is(scalar @{decode_json($payload)->{machines}}, 1, 'the evaluator is the only gateway route');
    {
        local $ops->{topology} = undef;
        like(page('/machines')->decoded_content, qr{did not report evaluator routes.*18446744073709551615}s,
            'missing gateway topology does not hide the scheduler roster');
    }
    {
        my $holds = [
            {claimant => '18446744073709551615', held => 2},
            {claimant => '0', held => 0},
            {claimant => '7', held => 1},
        ];
        local $ops->{realizationHolds} = $holds;
        like(page('/machines')->decoded_content,
            qr{Held grants</th>.*>18446744073709551615</code>.*>2</td>.*>0</code>.*>0</td>.*>7</code>.*>1</td>}s,
            'one hold count per route without probing workers');
        is_deeply(decode_json(page('/machines', 'application/json')->content)->{realizationHolds},
            $holds, 'hold counts preserve roster IDs and include zeros');
        for my $bad ([], [reverse @$holds], [@$holds[0,1], {claimant => '7', held => -1}],
                [@$holds[0,1], {claimant => '7', held => '1'}], [@$holds[0,1], {%{$holds->[2]}, label => 'private'}]) {
            local $ops->{realizationHolds} = $bad;
            is(page('/machines')->code, 502, 'reject mismatched or malformed holds');
        }
        local $ops->{realizationRoutes} = undef;
        is(page('/machines')->code, 502, 'holds cannot advertise an undisclosed claimant');
    }
    {
        my $loads = [map { +{claimant => $_, population => '<daemon>', domain => 'resourceGroup',
            cutMs => '1000', sample => {status => 'unavailable'}} } @{$ops->{realizationRoutes}}];
        my $recent = {status => 'recent', lastAtMs => '980', elapsedUsec => '3',
            cpuUsec => '0', cpuMilli => '0', memory => {basis => 'charged', bytes => '0'}};
        $loads->[0]{sample} = $recent;
        $loads->[1]{sample} = {status => 'stale', lastAtMs => '1'};
        local $ops->{realizationLoads} = $loads;
        like(page('/machines')->decoded_content,
            qr{&lt;daemon&gt;.*Recent at 1000.*0 milli-threads.*0 bytes.*Stale at 1000.*Measurement unavailable}s,
            'independent readings preserve zero, staleness and missing data');
        my $machines_json = decode_json(page('/machines', 'application/json')->content);
        is_deeply($machines_json->{realizationLoads},
            $loads, 'only public population readings reach the browser');
        is_deeply($machines_json->{routeBlockingSummaries}, [
            {claimant => '18446744073709551615', ready => JSON::MaybeXS::true, blockingReasons => []},
            {claimant => '0', ready => JSON::MaybeXS::false, blockingReasons => [{kind => 'loadStale', lastAtMs => '1'}]},
            {claimant => '7', ready => JSON::MaybeXS::false, blockingReasons => [{kind => 'loadUnavailable'}]},
        ], 'route blocking summaries reflect telemetry status');
        like(page('/machines')->decoded_content,
            qr{Telemetry stale \(ending 1\).*Telemetry unavailable}s,
            'HTML table displays structured route blocking reasons');
        for my $bad ([reverse @$loads], [@$loads[0,1]], [@$loads[0,1], {%{$loads->[2]}, cutMs => '0'}],
                map { +[{%{$loads->[0]}, sample => $_}, @$loads[1,2]] }
                    ({%$recent, lastAtMs => '1001'}, {%$recent, elapsedUsec => '0'},
                     {%$recent, status => 'stale'}, {%$recent, memory => {basis => 'unknown', bytes => '0'}},
                     {%$recent, private => 'secret'})) {
            local $ops->{realizationLoads} = $bad;
            is(page('/machines')->code, 502, 'reject inconsistent population readings');
        }
    }
    {
        my $checks = [
            {claimant => '18446744073709551615', response => 'answered'},
            {claimant => '0', response => 'unconfirmed'},
            {claimant => '7', response => 'skipped'},
        ];
        local $ops->{realizationChecks} = $checks;
        like(page('/machines')->decoded_content,
            qr{18446744073709551615</code>.*>Answered<.*>0</code>.*>Unconfirmed<.*>7</code>.*>Skipped<}s,
            'route answers, missing replies and skipped checks stay distinct');
        is_deeply(decode_json(page('/machines', 'application/json')->content)->{realizationChecks},
            $checks, 'route checks preserve roster IDs');
        {
            local $ops->{realizationHolds} = [map { +{claimant => $_, held => 0} } @{$ops->{realizationRoutes}}];
            like(page('/machines')->decoded_content, qr{>Answered</td>\s*<td>0</td>}s, 'confirmed zero with route answer');
        }
        for my $bad ([], [reverse @$checks], [@$checks[0,1], {claimant => '7', response => 'offline'}],
                [@$checks[0,1], {%{$checks->[2]}, endpoint => 'private'}]) {
            local $ops->{realizationChecks} = $bad;
            is(page('/machines')->code, 502, 'reject mismatched or malformed checks');
        }
        local $ops->{realizationRoutes} = undef;
        is(page('/machines')->code, 502, 'no check can advertise an undisclosed claimant');
    }
    {
        local $ops->{realizationRoutes} = ['7', '7'];
        is(page('/machines')->code, 502, 'duplicate claimant cannot masquerade as another route');
    }
    for my $path ('/machines', $runner) {
        local $ops->{resources} = undef;
        like(page($path)->decoded_content, qr/Capacity readings are unavailable/, 'no capacity reading');
        $ops->{resources} = [];
        like(page($path)->decoded_content, qr/shared pool reported no resources/, 'empty pool');
        $ops->{resources} = [
            {name => '<cpu>', capacity => 9223372036854775807, charged => 1, free => 9223372036854775806},
            {name => '0', capacity => 0, charged => 0, free => 0},
        ];
        @reads = ();
        my $html = page($path)->decoded_content;
        is_deeply(\@reads, ['GET /api/v1/operations'], 'same operations response');
        like($html, qr{Shared queue capacity.*&lt;cpu&gt;.*9223372036854775807.*9223372036854775806}s,
            'exact pool quantities and escaped name');
        like($html, qr{data-field="Free">0</td>}, 'zero remains visible');
        my $json = page($path, 'application/json')->content;
        like($json, qr/"free":9223372036854775806\b/, 'large integer preserved in JSON');
        is_deeply(decode_json($json)->{resources}, $ops->{resources}, 'same ordered shared resources');
    }
}
{
    local $ops->{topology} = {evaluation => 'service', realization => 'worker', placement => 'direct'};
    local $ops->{machines} = [$evaluator, {%$worker, profiles => 0, slots => undef, inUse => undef}];
    like(page('/machines')->decoded_content, qr{dynamic worker can accept jobs}, 'zero fixed profiles does not rule out dynamic work');
}
for my $bad ({topology => $direct}, {topology => {}}, {topology => {%$pool, realization => 'other'}},
             {topology => {%$pool, placement => 'other'}}, {topology => {%$pool, evaluation => 'other'}},
             {mode => 'bad'}, {machines => [$worker, $worker]}, {machines => [{%$worker, slots => '2'}]},
             {evaluationSlots => -1}, {jobsets => [$row, $row]}) {
    local @$ops{keys %$bad} = values %$bad;
    is(page('/machines')->code, 502, 'reject malformed service response');
}
{
    local $ops->{jobsets} = [];
    my $empty = page($runner, 'application/json')->content;
    for my $key (qw(enabled withoutRun observed configured unavailable)) {
        like($empty, qr/"$key":0\b/, "numeric empty $key");
    }
}
{
    # Local workers supply labels on success. Also exercise the wider summary contract.
    my @builds = map {
        +{%$build, selection => {name => [$_->[0]], output => 'out'},
          worker => $_->[1], status => $_->[2], endpoint => 'private'}
    } (['a', '<agent>', 'running'], ['b', '<agent>', 'failed'], ['c', '0', 'succeeded'],
       ['d', '', 'pending'], ['e', undef, 'unconfirmed'], ['f', undef, 'cancelled']);
    local $ops->{jobsets} = [
        {%$row, activity => {%$activity, builds => \@builds}},
        {%$row, name => 'other', enabled => JSON::MaybeXS::false,
         activity => {%$activity, builds => [$builds[0]]}},
        {%$row, name => 'unknown', activity => undef},
        {%$row, name => 'new', runId => undef, epoch => undef, activity => undef},
    ];
    @reads = ();
    my $payload = page('/machines', 'application/json')->content;
    my $work = decode_json($payload)->{workerActivity};
    is_deeply([@$work{qw(observed unavailable withoutRun)}], [2, 1, 1], 'coverage includes disabled jobsets and run zero');
    like($payload, qr/"worker":"0"/, 'numeric worker label remains a string');
    unlike($payload, qr/private/, 'no unrecognized build fields');
    my $counts = sub {
        my ($worker, $running, $pending, $failed, $unconfirmed, $succeeded, $cancelled) = @_;
        return {worker => $worker, running => $running, pending => $pending, failed => $failed,
                unconfirmed => $unconfirmed, succeeded => $succeeded, cancelled => $cancelled // 0};
    };
    is_deeply($work->{rows}, [
        $counts->('', 0, 1, 0, 0, 0),
        $counts->('0', 0, 0, 0, 0, 1),
        $counts->('<agent>', 2, 0, 1, 0, 0),
        $counts->(undef, 0, 0, 0, 1, 0, 1),
    ], 'build statuses grouped by exact label across latest runs, separate from routes');
    my $html = page('/machines')->decoded_content;
    is_deeply(\@reads, ['GET /api/v1/operations', 'GET /api/v1/operations'], 'one read per representation');
    like($html, qr{data-field="In use">0</td>.*Worker labels.*&lt;agent&gt;.*data-field="Running">2</td>}s,
        'running reports coexist with zero calls in use');
    like($html, qr{Empty label.*<code>0</code>.*Not reported}s, 'empty, zero and missing labels remain distinct');
    unlike($html, qr{<agent>}, 'escape reported labels');
    local $ops->{topology} = undef;
    is_deeply(decode_json(page('/machines', 'application/json')->content)->{workerActivity}, $work,
        'labels survive unavailable topology');
}
{
    local $ops->{jobsets} = [{%$row, activity => undef}];
    my $work = decode_json(page('/machines', 'application/json')->content)->{workerActivity};
    is_deeply($work, {observed => 0, unavailable => 1, withoutRun => 0}, 'registration supplies no worker counts');
    unlike(page('/machines')->decoded_content, qr/No builds reported/, 'unknown activity differs from zero builds');
    $ops->{jobsets}[0]{activity} = {%$activity, builds => []};
    is_deeply(decode_json(page('/machines', 'application/json')->content)->{workerActivity}{rows}, [],
        'known empty build list');
    like(page('/machines')->decoded_content, qr/No builds reported/, 'observed empty report');
}
done_testing;
