use strict;
use warnings;
use Test::More;
use HTTP::Response;
use LWP::Protocol::http;
use JSON::MaybeXS qw(encode_json);
use Hydra::Helper::JobsetGateway;

# Exercise the actual reply interpretation without contacting a service.
my ($response, @request);
my $reads = 0;
{
    package ScriptedGateway;
    use parent 'Hydra::Helper::JobsetGateway';
    sub _request { shift; ++$reads; @request = @_; return $response }
}
my $gateway = ScriptedGateway->new('http://localhost');
my ($yes, $no) = (JSON::MaybeXS::true, JSON::MaybeXS::false);
my $key = {project => 'p', name => 'j', enabled => $yes};
my $detail = {%$key, source => 'src', selections => [], latest => undef};
my $read = sub { $gateway->read_jobset('p', 'j') };
my $list = sub { $gateway->list_jobsets };
my $trigger = sub { $gateway->trigger_jobset('p', 'j', 0, 'request') };
my $anonymous = sub { $gateway->trigger_jobset('p', 'j', 0, undef) };

sub reply {
    my ($operation, $status, $body) = @_;
    $response = HTTP::Response->new($status, undef, [], encode_json($body));
    return $operation->();
}

sub rejects {
    my ($label, @args) = @_;
    my $ok = eval { reply(@args); 1 };
    ok(!$ok, $label);
}

{
    # Have the actual user agent synthesize a response without opening a socket.
    no warnings 'redefine';
    my $client = Hydra::Helper::JobsetGateway->new('http://localhost');
    my $calls = 0;
    local *LWP::Protocol::http::request = sub { ++$calls; die "private transport details\n" };
    eval { $client->read_jobset('p', 'j') };
    is($@, "LWP internal response (status 500)\n", 'internal failure without exception details');
    eval { $client->trigger_jobset('p', 'j', 0, 'request') };
    is($@, "LWP internal response (status 500)\n", 'same diagnostic for a failed trigger');
    is($calls, 2, 'neither request retried');
}
$response = HTTP::Response->new(500, 'private reason', [], 'private body');
$response->protocol('HTTP/1.1');
$response->header('Client-Warning' => 'Internal response');
eval { $read->() };
is($@, "Jobset gateway returned HTTP 500\n", 'wire response despite a matching header');

my $rows = [{%$key, runId => undef}];
is_deeply(reply($list, 200, {jobsets => $rows}), $rows, 'complete list');
rejects('list and detail together', $list, 200, {jobsets => $rows, jobset => $detail});
rejects('partial list', $list, 206, {jobsets => $rows});
is_deeply(reply($read, 200, {jobset => $detail}), $detail, 'explicitly no run');
rejects('partial detail', $read, 206, {jobset => $detail});
rejects('restart capability must be boolean', $read, 200, {jobset => {%$detail, restartEnabled => 'false'}});
rejects('other key', $read, 200, {jobset => {%$detail, project => 'q'}});
rejects('summary as detail', $read, 200, {jobset => $rows->[0]});
rejects('incomplete run', $read, 200, {jobset => {%$detail, latest => {id => 1}}});
my $selection = {name => ['job'], output => 'out'};
my $build = {selection => $selection, derivationPath => 'drv', status => 'succeeded',
    publication => {destination => 'cache', retained => $no}};
my $run = {id => 0, source => 'old', status => 'unconfirmed',
    evaluation => {status => 'succeeded'}, builds => [$build]};
my $latest = {jobset => {%$detail, latest => $run}};
is_deeply(reply($read, 200, $latest), $latest->{jobset}, 'unconfirmed run and unverified retention');
{
    local $run->{status} = 'cancelled';
    local $build->{status} = 'cancelled';
    rejects('cancelled build with a publication', $read, 200, $latest);
    local $build->{publication} = undef;
    is_deeply(reply($read, 200, $latest), $latest->{jobset}, 'cancelled run and build');
    local $build->{outputPath} = '/store/stale';
    rejects('cancelled build with a result path', $read, 200, $latest);
}
$build->{publication}->{retained} = 'false';
rejects('retention requires a Boolean', $read, 200, $latest);
$build->{publication}->{retained} = $no;
{
    local $build->{outputPath} = '/store/result';
    rejects('unconfirmed publication with a result path', $read, 200, $latest);
    local $build->{publication}->{retained} = $yes;
    is_deeply(reply($read, 200, $latest), $latest->{jobset}, 'confirmed publication with a path');
    for my $bad (undef, '', ' ', [], 2) {
        local $build->{outputPath} = $bad;
        rejects('confirmed publication without a nonblank result path', $read, 200, $latest);
    }
    for my $bad (undef, ' ', [], 2) {
        local $build->{publication}->{destination} = $bad;
        rejects('publication without a destination name', $read, 200, $latest);
    }
    {
        local $build->{outputPath} = undef;
        local $build->{reportedPath} = '/store/literal';
        rejects('a report cannot confirm retention', $read, 200, $latest);
        local $build->{publication}->{retained} = $no;
        is_deeply(reply($read, 200, $latest), $latest->{jobset}, 'unconfirmed with a reported path');
        local $build->{reportedPath} = undef;
        local $build->{status} = 'pending';
        rejects('publication requires a successful build', $read, 200, $latest);
    }
    local $build->{status} = 'failed';
    rejects('failed build with a publication', $read, 200, $latest);
    local $build->{publication} = undef;
    rejects('failed build with a result path', $read, 200, $latest);
}
{
    local $build->{publication} = undef;
    local $build->{outputPath} = '/store/result';
    is_deeply(reply($read, 200, $latest), $latest->{jobset}, 'historical result without publication');
    $build->{outputPath} = '0';
    is_deeply(reply($read, 200, $latest), $latest->{jobset}, 'path shape belongs to the backend');
    $build->{outputPath} = undef;
    is_deeply(reply($read, 200, $latest), $latest->{jobset}, 'same successful build without a path');
    local $build->{reportedPath} = '/store/literal';
    is_deeply(reply($read, 200, $latest), $latest->{jobset}, 'reported path alone after success');
    local $build->{status} = 'pending';
    rejects('unfinished build with a reported path', $read, 200, $latest);
}
{
    my $jobset = $latest->{jobset};
    my $dotted = {name => ['a.b'], output => 'out'};
    my $nested = {name => ['a', 'b'], output => 'out'};
    local $jobset->{selections} = [$dotted, $nested, {%$nested, output => 'dev'}];
    local $jobset->{epoch} = '17';
    is_deeply(reply($read, 200, $latest), $jobset,
        'preserve segmented names and multiple outputs even when latest uses older settings');
    for my $invalid ([$dotted, $dotted], [{name => [], output => 'out'}],
                     [{name => [''], output => 'out'}], [{name => [1], output => 'out'}],
                     [{name => ['a'], output => 1}], [{name => ['a'], output => '*'}]) {
        local $jobset->{selections} = $invalid;
        rejects('invalid selection list', $read, 200, $latest);
    }
    {
        local $run->{builds} = [$build, {%$build, status => 'failed', publication => undef}];
        rejects('two observations for the same build selection', $read, 200, $latest);
    }
    for my $row ($run, $run->{evaluation}, $build, $build->{publication}) {
        local $row->{message} = [];
        rejects('diagnostic must be a string', $read, 200, $latest);
    }
    for my $field (qw(worker derivationPath)) {
        local $build->{$field} = 2;
        rejects("invalid $field", $read, 200, $latest);
    }
    local $jobset->{epoch} = 17;
    rejects('epoch must be a string', $read, 200, $latest);
}
{
    my $step = {kind => 'copy', subject => 'drv', closed => $no, elapsedMs => 0};
    for my $activities (undef, [], [$step, {%$step, kind => 'build', closed => $yes,
            provider => 'local', status => 'failed'}, {%$step, kind => 'substitute'}]) {
        local $build->{activities} = $activities;
        is_deeply(reply($read, 200, $latest), $latest->{jobset},
            'preserve unavailable, empty and ordered observations');
    }
    local $build->{activities} = [$step];
    for my $bad ([kind => 'unknown'], [subject => {}], [closed => 'false'],
                 [elapsedMs => -1], [provider => 5], [status => 'unconfirmed']) {
        local $step->{$bad->[0]} = $bad->[1];
        rejects("invalid activity $bad->[0]", $read, 200, $latest);
    }
}
rejects('duplicate jobset', $list, 200, {jobsets => [@$rows, @$rows]});
rejects('invalid jobset path component', $list, 200, {jobsets => [{%{$rows->[0]}, project => 'a/b'}]});
{
    my $epoch = '9' x 40;
    local $latest->{jobset}->{epoch} = $epoch;
    is(reply($read, 200, $latest)->{epoch}, $epoch, 'long epoch stays a string');
    my $json = encode_json($latest);
    $json =~ s/"$epoch"/$epoch/;
    $response = HTTP::Response->new(200, undef, [], $json);
    eval { $read->() };
    ok($@, 'a large integer cannot masquerade as an epoch string');
}
{
    my $list_runs = sub { $gateway->read_history('p', 'j') };
    my $get_run = sub { $gateway->read_run('p', 'j', '17', '0') };
    my $history = {project => 'p', name => 'j', runs => [
        {epoch => '17', id => 0}, {epoch => undef, id => 2}, {epoch => '19', id => 10}]};
    my $saved = {project => 'p', name => 'j', epoch => '17', selections => [$selection], run => $run};
    is(reply($read, 200, {jobset => {%$detail, logsEnabled => $yes}})->{logsEnabled}, $yes, 'jobset logs enabled');
    rejects('invalid jobset log flag', $read, 200, {jobset => {%$detail, logsEnabled => 'false'}});
    is(reply($get_run, 200, {%$saved, logsEnabled => $no})->{logsEnabled}, $no, 'run logs disabled');
    rejects('invalid run log flag', $get_run, 200, {%$saved, logsEnabled => 1});
    my $get_child = sub { $gateway->read_run('p', 'j', '17', '9') };
    my $child = {%$saved, run => {%$run, id => 9}};
    my $parent = {epoch => '11', id => 8};
    is_deeply(reply($get_child, 200, {%$child, parent => $parent})->{parent}, $parent, 'restart parent');
    for my $bad (undef, {%$parent, epoch => undef}, {%$parent, epoch => '17'}, {%$parent, epoch => 11},
                 {%$parent, id => 0}, {%$parent, id => '8'}, {%$parent, id => 9}, {%$parent, id => 10},
                 {%$parent, project => 'other'}) {
        rejects('invalid restart parent', $get_child, 200, {%$child, parent => $bad});
    }
    my $observed = reply($list_runs, 200, $history);
    is_deeply($observed, $history, "history with a legacy record");
    is(encode_json([map { $_->{id} } @{$observed->{runs}}]), "[0,2,10]", "history IDs remain numbers");
    is_deeply(\@request, ['GET', '/api/v1/jobsets/p/j/runs'], 'jobset history route');
    my $reply = reply($get_run, 200, $saved);
    is_deeply($reply, $saved, "original run and selections");
    is(encode_json([$reply->{run}->{id}]), "[0]", "run ID remains numeric after correlation");
    is_deeply(\@request, ['GET', '/api/v1/jobsets/p/j/runs/17/0'], 'scoped run route');
    # The handle and observed builds cannot establish the original selection list.
    # Only the registration history can rule out this extra selection.
    my $more = [$selection, {name => ['job'], output => 'dev'}];
    is_deeply(reply($get_run, 200, {%$saved, selections => $more})->{selections}, $more,
        'same handle and builds admit another selection list');
    is_deeply(reply($list_runs, 200, {%$history, runs => []})->{runs}, [], 'empty history');
    is(reply($list_runs, 404, {code => 'unknown_jobset'}), undef, 'unknown jobset history');
    is(reply($get_run, 404, {code => 'unknown_run'}), undef, 'unknown run');
    rejects('wrong absence tag', $get_run, 404, {code => 'unknown_jobset'});
    rejects('contradictory run absence', $get_run, 404, {%$saved, code => 'unknown_run'});
    rejects('mixed history and run', $list_runs, 200, {%$saved, %$history});
    rejects('unavailable history', $list_runs, 500, {error => 'failed'});
    rejects('other jobset', $list_runs, 200, {%$history, name => 'other'});
    rejects('other project', $get_run, 200, {%$saved, project => 'other'});
    rejects('wrong epoch', $get_run, 200, {%$saved, epoch => '18'});
    rejects('wrong run', $get_run, 200, {%$saved, run => {%$run, id => 1}});
    rejects('unselected build', $get_run, 200, {%$saved, selections => []});
    for my $ids ([1, 0], [1, 1], ['0']) {
        rejects('invalid run list', $list_runs, 200, {%$history, runs => [map { +{id => $_} } @$ids]});
    }
    for my $epoch (0, '01', '', '1' x 41) {
        rejects('invalid run scope', $list_runs, 200, {%$history, runs => [{id => 1, epoch => $epoch}]});
    }
    @request = ();
    eval { $gateway->read_run('p', 'j', '17', '00') };
    ok($@ && !@request, 'reject a noncanonical ID before calling the gateway');
}
{
    my $first = sub { $gateway->read_history_page('p', 'j') };
    my $end = {id => 100, epoch => '17'};
    my $next = {after => 64, through => $end};
    my $page = {project => 'p', name => 'j', after => 0, through => $end, next => $next,
        runs => [map { +{id => 2 * $_, epoch => '15'} } 1 .. 32]};
    my $result = reply($first, 200, $page);
    is_deeply(\@request, ['GET', '/api/v1/jobsets/p/j/runs/page/32/first'], 'request first page');
    is_deeply($result, $page, 'gaps in a full page');
    my $more = sub { $gateway->read_history_page('p', 'j', $result->{next}) };
    my $final = {%$page, after => 64, next => undef, runs => [$end]};
    is_deeply(reply($more, 200, $final), $final, 'follow through the pinned handle');
    is_deeply(\@request, ['GET', '/api/v1/jobsets/p/j/runs/page/32/64/100/17'], 'pin ID and epoch');
    is(encode_json([$result->{after}, $result->{next}{after}, $result->{through}{id}]),
        '[0,64,100]', 'cursor validation preserves numeric IDs');
    my $legacy = {id => 100, epoch => undef};
    my $old = sub { $gateway->read_history_page('p', 'j', {after => '64', through => $legacy}) };
    my $unlinked = {%$final, through => $legacy, runs => [$legacy]};
    is_deeply(reply($old, 200, $unlinked), $unlinked, 'legacy upper bound');
    is($request[1], '/api/v1/jobsets/p/j/runs/page/32/64/100', 'omit legacy epoch');
    my $empty = {%$page, runs => [], next => undef, through => undef};
    is_deeply(reply($first, 200, $empty), $empty, 'empty first page');
    is(reply($first, 404, {code => 'unknown_jobset'}), undef, 'missing jobset');
    my $expired = {code => 'expired_history'};
    is_deeply(reply($more, 404, {%$expired, error => 'private'}), $expired, 'expired cursor');
    rejects('unexpected expiry', $first, 404, $expired);
    rejects('expiry on success', $more, 200, {%$expired, project => 'p', name => 'j'});
    rejects('failure during traversal', $more, 500, {error => 'failed'});
    rejects('page in full history', sub { $gateway->read_history('p', 'j') }, 200, $page);
    rejects('short nonfinal page', $first, 200, {%$page, runs => [$page->{runs}[-1]]});
    rejects('oversized page', $first, 200, {%$page, runs => [@{$page->{runs}}, $end], next => undef});
    rejects('cursor skips a row', $first, 200, {%$page, next => {%$next, after => 65}});
    rejects('changed anchor', $more, 200, $unlinked);
    rejects('missing anchor epoch', $old, 200, {%$unlinked, through => {id => 100}});
    rejects('repeated last row', $more, 200, {%$final, runs => [$page->{runs}[-1], $end]});
    rejects('wrong lower bound', $more, 200, {%$final, after => 63});
    rejects('missing terminal row', $more, 200, {%$final, runs => [{id => 80, epoch => '17'}]});
    ok(Hydra::Helper::JobsetGateway::compare_ids("18446744073709551615", "18446744073709551616") < 0,
        "compare adjacent URL identifiers exactly");
    my $huge = sub { $gateway->read_history_page('p', 'j', {after => '64',
        through => {id => '18446744073709551616', epoch => '17'}}) };
    my $rounded = {id => 18446744073709551615, epoch => '17'};
    rejects('no rounding of large IDs', $huge, 200, {%$final, runs => [$rounded], through => $rounded});
    @request = ();
    eval { $gateway->read_history_page('p', 'j', {%$next, after => '064'}) };
    ok($@ && !@request, 'reject malformed cursor before requesting');
}
{
    $reads = 0;
    my $job = ['a.b', "x /+%\x{3b2}"];
    my $path = '/api/v1/jobsets/p/j/jobs/%5B%22a.b%22%2C%22x%20%2F%2B%25%CE%B2%22%5D/page/32';
    my $first = sub { $gateway->read_job_page('p', 'j', $job) };
    my $old = {id => 2, epoch => undef};
    my $end = {id => 7, epoch => '17'};
    my $history = {project => 'p', name => 'j', after => 0, runs => [$old, $end],
        through => $end, next => undef};
    my $build = {output => 'out', status => 'succeeded'};
    my $obs = {status => 'failed', evaluation => 'succeeded', builds => [$build]};
    my $earlier = {handle => $old, outputs => [], observation => undef};
    my $last = {handle => $end, outputs => ['dev', 'out'], observation => $obs};
    my $page = {job => $job, configured => ['doc'], history => $history, rows => [$earlier, $last]};
    is_deeply(reply($first, 200, $page), $page, 'current, submitted and observed outputs can differ');
    is_deeply(\@request, ['GET', "$path/first"], 'one UTF-8 JSON path segment for the job');
    my $empty = {%$page, configured => [], rows => [], history => {%$history, through => undef, runs => []}};
    is_deeply(reply($first, 200, $empty), $empty, 'no matching evidence in an empty page');
    my $cursor = {after => '2', through => $end};
    my $more = sub { $gateway->read_job_page('p', 'j', $job, $cursor) };
    my $final = {%$page, history => {%$history, after => 2, runs => [$end]}, rows => [$last]};
    is_deeply(reply($more, 200, $final), $final, 'continue the same run history');
    is_deeply(\@request, ['GET', "$path/2/7/17"], 'continuation pins epoch and ID');
    is($reads, 3, 'one request each for populated, empty and continuation pages');
    my $mixed = {%$page, rows => [
        {%$earlier, observation => {%$obs, builds => []}}, {%$last, observation => undef},
    ]};
    is_deeply(reply($first, 200, $mixed), $mixed, 'selection and run observation are independent');
    {
        my $timing = {startedAtMs => -1, finishedAtMs => 0, elapsedMs => 1};
        local $obs->{timing} = $timing;
        local $obs->{evaluationTiming} = undef;
        local $build->{timing} = $timing;
        is_deeply(reply($first, 200, $page), $page, 'job page preserves optional observation times');
        local $obs->{evaluationTiming} = {};
        rejects('invalid job evaluation timing', $first, 200, $page);
        $obs->{evaluationTiming} = $timing;
        local $build->{timing} = 0;
        rejects('invalid job build timing', $first, 200, $page);
        $build->{timing} = undef;
        local $obs->{private} = 'unexpected';
        rejects('timing does not admit arbitrary job fields', $first, 200, $page);
    }
    my $expiry = {code => 'expired_history'};
    is_deeply(reply($more, 404, $expiry), $expiry, 'expired job cursor');
    is(reply($first, 404, {code => 'unknown_jobset'}), undef, 'unknown jobset');
    rejects('wrong absence scope', $first, 404, {code => 'unknown_run'});
    rejects('mixed job and absence', $first, 404, {%$page, code => 'unknown_jobset'});
    rejects('other jobset', $first, 200, {%$page, history => {%$history, name => 'other'}});
    rejects('wrong lower bound', $more, 200, $page);
    rejects('flattened job name', $first, 200, {%$page, job => ['a', 'b', $job->[1]]});
    rejects('duplicate current output', $first, 200, {%$page, configured => ['out', 'out']});
    rejects('missing run', $first, 200, {%$page, rows => [$last]});
    rejects('reordered rows', $first, 200, {%$page, rows => [$last, $earlier]});
    for my $bad ({handle => {%$end, epoch => '18'}}, {outputs => ['out', 'out']}, {outputs => ['*']},
                 {observation => {%$obs, evaluation => 'queued'}}, {observation => {%$obs, builds => [$build, $build]}},
                 {observation => {%$obs, builds => [{%$build, output => 'doc'}]}},
                 {observation => {%$obs, builds => [{%$build, status => 'unknown'}]}}) {
        rejects('invalid job evidence', $first, 200, {%$page, rows => [$earlier, {%$last, %$bad}]});
    }
    for my $bad ([], [''], [0], [undef], 'a.b') {
        @request = ();
        eval { $gateway->read_job_page('p', 'j', $bad) };
        ok($@ && !@request, 'invalid job name rejected before request');
    }
}
{
    my $sel = {name => ['a.b', "x /+%\x{3b2}"], output => 'out'};
    my $key = {project => 'p', name => 'j', epoch => '17', id => 0, selection => $sel, step => undef};
    my $log = {key => $key, derivationPath => '/store/main.drv', source => 'local-store',
        text => '0', truncated => $no};
    my $step = {ordinal => 0, subject => '/store/other.drv'};
    my $child = {%$log, key => {%$key, step => $step}, derivationPath => $step->{subject},
        source => 'mirror', text => "\x{3b2}" x 32768, truncated => $yes};
    my $whole = sub { $gateway->read_build_log('p', 'j', '17', '0', $sel) };
    my $part = sub { $gateway->read_build_log('p', 'j', '17', '0', $sel, $step) };
    my $base = '/api/v1/jobsets/p/j/logs/17/0/'
        . '%7B%22name%22%3A%5B%22a.b%22%2C%22x%20%2F%2B%25%CE%B2%22%5D%2C%22output%22%3A%22out%22%7D';
    $reads = 0;
    is_deeply(reply($whole, 200, {log => $log}), $log, 'recorded derivation log');
    is_deeply(\@request, ['GET', $base], 'one exact selection, no caller-supplied derivation');
    my $tail = reply($part, 200, {log => $child});
    is_deeply($tail, $child, 'step zero with a 64 KiB UTF-8 tail');
    is(encode_json([$tail->{key}{id}, $tail->{key}{step}{ordinal}]), '[0,0]', 'numeric key fields');
    is_deeply(\@request, ['GET', "$base/%7B%22ordinal%22%3A0%2C%22subject%22%3A%22%2Fstore%2Fother.drv%22%7D"],
        'step ordinal and expected subject');
    is($reads, 2, 'one call per log');
    is(reply($part, 404, {code => 'unknown_log'}), undef, 'log unavailable');
    rejects('wrong absence tag', $whole, 404, {code => 'unknown_run'});
    rejects('mixed absence and success', $whole, 404, {code => 'unknown_log', log => $log});
    rejects('log service error', $part, 500, {error => 'failed'});
    rejects('build log in place of a step', $part, 200, {log => $log});
    rejects('step log in place of a build', $whole, 200, {log => $child});
    rejects('different derivation', $part, 200, {log => {%$child, derivationPath => '/other'}});
    for my $change ({project => 'q'}, {name => 'k'}, {epoch => '18'}, {id => 1},
                    {selection => {%$sel, name => ['a', 'b', $sel->{name}[1]]}},
                    {selection => {%$sel, output => 'dev'}}, {step => {%$step, ordinal => 1}}) {
        rejects('wrong log key', $part, 200, {log => {%$child, text => '', key => {%{$child->{key}}, %$change}}});
    }
    for my $change ({source => ''}, {source => " \t\n\r"}, {text => 0}, {truncated => 'false'}, {text => $child->{text} . '!'},
                    {derivationPath => ''}, {private => 'extra'}) {
        rejects('invalid log response', $whole, 200, {log => {%$log, %$change}});
    }
    for my $args ([{%$sel, path => '/other'}], [$sel, {%$step, ordinal => '0'}], [$sel, {%$step, subject => ''}]) {
        @request = ();
        eval { $gateway->read_build_log('p', 'j', '17', '0', @$args) };
        ok($@ && !@request, 'reject an invalid log key before sending');
    }
}
{
    my $key = {request => 17, generation => 0};
    my $pending = {request => $key, status => 'pending', assigned => $yes};
    my $unobserved = {request => undef, status => undef, assigned => undef};
    my $registered = {selection => {name => ['a.b'], output => 'out'}, ordinal => 0, work => $pending};
    my $run = {project => 'p', name => 'j', attempt => 0, handle => {id => 44, epoch => '7'},
        evaluation => {%$pending, assigned => $no},
        builds => [$registered, {%$registered, ordinal => 1, work => {%$pending, assigned => undef}}]};
    my $row = sub { +{%$run, handle => {id => $_[0], epoch => '7'}} };
    my $next = {id => 13, scope => '944'};
    my $page = {source => 'scheduled', scope => '944', runs => [map { $row->(44 - $_) } 0 .. 31], next => $next};
    my $first = sub { $gateway->catalog };
    $reads = 0;
    my $result = reply($first, 200, $page);
    is_deeply($result, $page, 'keep admissions, repeated selections and assignment evidence');
    is_deeply(\@request, ['GET', '/api/v1/catalog/page/32/first'], 'catalog from the latest admission');
    my $more = sub { $gateway->catalog($result->{next}) };
    my $empty = {%$page, runs => [], next => undef};
    is_deeply(reply($more, 200, $empty), $empty, 'continuation can be empty');
    is_deeply(\@request, ['GET', '/api/v1/catalog/page/32/13/944'], 'exclusive bound in the catalog scope');
    is($reads, 2, 'one request per catalog page');
    is(encode_json([$result->{next}{id}, $result->{runs}[0]{handle}{id}]), '[13,44]', 'numeric IDs');
    my $expired = {code => 'expired_catalog'};
    my $unsupported = {code => 'unsupported_catalog'};
    is_deeply(reply($more, 404, $expired), $expired, 'expired cursor');
    is_deeply(reply($first, 501, $unsupported), $unsupported, 'catalog unavailable here');
    rejects('unexpected first-page expiry', $first, 404, $expired);
    rejects('unsupported with wrong status', $first, 500, $unsupported);
    rejects('mixed error and page', $more, 404, {%$empty, %$expired});
    rejects('other scope', $more, 200, {%$empty, scope => '7'});
    rejects('repeated boundary', $more, 200, {%$empty, runs => [$row->(13)]});
    rejects('duplicate admissions', $more, 200, {%$empty, runs => [$row->(8), $row->(8)]});
    rejects('out of order', $more, 200, {%$empty, runs => [$row->(8), $row->(9)]});
    rejects('zero admission ID', $more, 200, {%$empty, runs => [$row->(0)]});
    rejects('short nonfinal page', $first, 200, {%$page, runs => [$row->(13)]});
    rejects('wrong continuation', $first, 200, {%$page, next => {%$next, id => 12}});
    my $unknown = {%$run, evaluation => $unobserved, builds => [{%$registered, work => $unobserved}]};
    my $registry = {%$empty, source => 'registry', runs => [$unknown]};
    is_deeply(reply($first, 200, $registry), $registry, 'registration alone');
    rejects('assignment without an authority', $first, 200, {%$registry, runs => [$run]});
    my $local = {%$unknown, attempt => undef, evaluation => {%$unobserved, status => 'running'}, builds => []};
    my $direct = {%$empty, source => 'direct', runs => [$local]};
    is_deeply(reply($first, 200, $direct), $direct, 'direct observation');
    rejects('local operation without status', $first, 200, {%$direct, runs => [{%$local, evaluation => $unobserved}]});
    rejects('assigned does not mean running', $first, 200, {%$empty, runs => [$local]});
    my $decision = {%$pending, status => 'cancelled', assigned => undef};
    my $cancelled = {%$empty, runs => [{%$run, evaluation => $decision}]};
    is_deeply(reply($first, 200, $cancelled), $cancelled, 'explicit cancellation');
    my $grant = {operation => '18446744073709551615', claimant => '0', assignment => '9' x 60, held => $yes};
    my $placed = {%$pending, grant => $grant};
    my $sample = {%$empty, runs => [{%$run, evaluation => $placed, builds => [
        {%$registered, work => {%$decision, grant => {%$grant, operation => '0', assignment => '0', held => $no}}}
    ]}]};
    my $received = reply($first, 200, $sample);
    is_deeply($received, $sample, 'current evaluation grant and retained build grant');
    is(encode_json([@{$received->{runs}[0]{evaluation}{grant}}{qw(operation claimant assignment)}]),
        encode_json(['18446744073709551615', '0', '9' x 60]), 'grant identities stay decimal strings');
    for my $bad (undef, {%$grant, operation => '18446744073709551616'}, {%$grant, claimant => '01'},
                 {%$grant, claimant => 0}, {%$grant, assignment => 1}, {%$grant, assignment => '-1'},
                 {%$grant, held => 1}, {%$grant, extra => 'private'}) {
        my $build = {%$registered, work => {%$placed, grant => $bad}};
        rejects('invalid build grant', $first, 200, {%$empty, runs => [{%$run, builds => [$build]}]});
    }
    for my $bad ({assigned => $no}, {assigned => undef}, {request => undef}, {status => undef},
                 {status => 'unconfirmed', assigned => undef}, {status => 'failed'}) {
        rejects('grant conflicts with evaluation evidence', $first, 200,
            {%$empty, runs => [{%$run, evaluation => {%$placed, %$bad}}]});
    }
    rejects('registration alone has no grant', $first, 200, {%$registry,
        runs => [{%$unknown, evaluation => {%$unobserved, grant => $grant}}]});
    for my $bad ({%$decision, assigned => $no}, {%$pending, request => undef},
                 {%$pending, assigned => 0}, {%$pending, request => {request => 17}}) {
        rejects('invalid scheduling evidence', $first, 200, {%$empty, runs => [{%$run, evaluation => $bad}]});
    }
    for my $bad ({%$next, id => '01'}, {%$next, scope => '0'}, {%$next, scope => 944}) {
        @request = ();
        eval { $gateway->catalog($bad) };
        ok($@ && !@request, 'invalid catalog boundary rejected locally');
    }
}
{
    my $open = {startedAtMs => 0, finishedAtMs => undef, elapsedMs => undef};
    my $closed = {startedAtMs => 4, finishedAtMs => -1, elapsedMs => 0};
    local $run->{timing} = {%$closed, elapsedMs => undef};
    local $run->{evaluationTiming} = $closed;
    local $build->{timing} = $open;
    is_deeply(reply($read, 200, $latest), $latest->{jobset},
        'wall reversal, zero elapsed, missing elapsed and an open observation are independent');
    for my $bad ({startedAtMs => 0}, {%$open, startedAtMs => '0'}, {%$open, elapsedMs => 0},
                 {%$closed, finishedAtMs => $no}, {%$closed, elapsedMs => -1}, {%$closed, elapsedMs => '0'}) {
        local $run->{timing} = $bad;
        rejects('invalid run timing', $read, 200, $latest);
    }
    for my $step ({closed => $no, observedElapsedMs => 1}, {closed => $yes, observedElapsedMs => -1}) {
        local $build->{activities} = [{kind => 'build', subject => 'drv', %$step}];
        rejects('invalid observed step duration', $read, 200, $latest);
    }
    local $build->{activities} = [{kind => 'build', subject => 'drv', closed => $yes,
        elapsedMs => 11, observedElapsedMs => 0}];
    is_deeply(reply($read, 200, $latest), $latest->{jobset}, 'keep both step durations');
}
{
    my $time = \&Hydra::Helper::JobsetGateway::format_observed_time;
    my $elapsed = \&Hydra::Helper::JobsetGateway::format_elapsed;
    is($time->(undef), undef, 'missing timestamp');
    is($time->(-1), '1969-12-31 23:59:59.999 UTC', 'before epoch');
    is($time->(0), '1970-01-01 00:00:00.000 UTC', 'epoch');
    is($time->(253402300800000), '253402300800000 ms since Unix epoch', 'outside calendar display');
    is($elapsed->(undef), undef, 'missing duration');
    is($elapsed->(0), '0 ms', 'observed zero');
    is($elapsed->(1250), '1.250s', 'subsecond precision');
    is($elapsed->(90061005), '1d 1h 1m 1.005s', 'multi-day duration');
}
{
    my $ops = {mode => 'scheduled', machines => [], jobsets => [],
        evaluationSlots => undef, realizationSlots => undef};
    my $read = sub { $gateway->operations };
    is_deeply(reply($read, 200, {operations => $ops}), $ops, 'legacy operations without capacity');
    my $empty = {name => '0', capacity => 0, charged => 0, free => 0};
    my $large = {name => 'pool', capacity => 9223372036854775807,
        charged => 9223372036854775806, free => 1};
    my $other = {name => 'pool ', capacity => 9007199254740993, charged => 1, free => 9007199254740992};
    for my $value (undef, [], [$large, $empty, $other]) {
        my $sample = {%$ops, resources => $value};
        is_deeply(reply($read, 200, {operations => $sample}), $sample, 'preserve null, empty and ordered capacity');
    }
    $ops->{topology} = {map { $_ => 'scheduled' } qw(evaluation realization placement)};
    $ops->{resources} = [$large];
    my $row = reply($read, 200, {operations => $ops})->{resources}[0];
    is(encode_json([@$row{qw(capacity charged free)}]), '[9223372036854775807,9223372036854775806,1]',
        'resource quantities stay exact JSON numbers');
    for my $bad ({name => " \t\n\r"}, {name => 0}, {capacity => '0'}, {charged => -1},
                 {free => $no}, {free => undef}, {free => 0.5}, {charged => 1}, {diagnostic => 'extra'},
                 {capacity => 9223372036854775808, charged => 9223372036854775808}) {
        rejects('invalid capacity observation', $read, 200, {operations => {%$ops, resources => [{%$empty, %$bad}]}});
    }
    for my $bad ({}, [$empty, $empty], [{%$large, free => 0}], [{%$other, charged => 0}]) {
        rejects('inconsistent resource inventory', $read, 200, {operations => {%$ops, resources => $bad}});
    }
    rejects('capacity outside scheduled mode', $read, 200, {operations => {%$ops, mode => 'remote', resources => []}});
    rejects('capacity conflicts with topology', $read, 200,
        {operations => {%$ops, topology => {%{$ops->{topology}}, placement => 'direct'}}});
}
{
    my $read = sub { $gateway->operations };
    my $ops = {mode => 'scheduled', jobsets => [], machines => [],
        evaluationSlots => undef, realizationSlots => undef,
        topology => {map { $_ => 'scheduled' } qw(evaluation realization placement)}};
    my $routes = ['18446744073709551615', '0', '9007199254740993', '9007199254740992'];
    for my $value (undef, [], $routes) {
        my $sample = {%$ops, realizationRoutes => $value};
        my $reply = reply($read, 200, {operations => $sample});
        is(encode_json([$reply->{realizationRoutes}]), encode_json([$value]),
            'preserve null, empty, or ordered decimal claimant IDs');
        is_deeply($reply->{machines}, [], 'a claimant is not an observed machine');
    }
    for my $bad ({}, [''], ['00'], ['+1'], ['-1'], ['1 '], ['1', '1'],
                 [undef], [$no], [0], [18446744073709551615], ['18446744073709551616']) {
        rejects('invalid realization roster', $read, 200, {operations => {%$ops, realizationRoutes => $bad}});
    }
    is_deeply(reply($read, 200, {operations => {%$ops, topology => undef, realizationRoutes => []}})->{realizationRoutes},
        [], 'an empty roster is independent of executor metadata');
    rejects('roster outside scheduled mode', $read, 200,
        {operations => {%$ops, mode => 'remote', realizationRoutes => ['1']}});
    rejects('roster conflicts with placement', $read, 200,
        {operations => {%$ops, realizationRoutes => ['1'], topology => {%{$ops->{topology}}, placement => 'direct'}}});
}
$run->{status} = 'other';
rejects('unknown run status', $read, 200, $latest);
is(reply($read, 404, {code => 'unknown_jobset'}), undef, 'absent jobset');
rejects('untagged read error', $read, 404, {error => 'unknown jobset'});
rejects('untagged trigger error', $trigger, 409, {error => 'jobset is disabled'});
rejects('absent and present', $read, 404, {code => 'unknown_jobset', jobset => $detail});
rejects('route error is not absence', $read, 404, {error => 'unknown route'});
rejects('route error is not a trigger refusal', $trigger, 404, {error => 'unknown route'});
is(reply($trigger, 404, {code => 'unknown_jobset', error => 'unknown jobset'})->{status},
    'unknown', 'jobset absent at trigger');
is(reply($trigger, 409, {code => 'trigger_conflict'})->{status}, 'conflict', 'token conflict');
is(reply($trigger, 409, {code => 'jobset_disabled'})->{status}, 'disabled', 'disabled jobset');
is(reply($anonymous, 400, {code => 'trigger_id_required'})->{status}, 'invalid_id', 'missing token');
is(reply($trigger, 503, {code => 'run_identity_exhausted'})->{status}, 'exhausted', 'exhausted pool');
rejects('failed trigger', $trigger, 500, {error => 'gateway request failed'});

my $joined = {accepted => $yes, runId => 7, reused => $yes};
my $registered = {accepted => $yes, runId => 7, durable => $yes, replayed => $yes};
my $restart = sub { $gateway->trigger_jobset('p', 'j', 0, 'request', {epoch => '10', id => '5'}) };
rejects('restart needs a durable registration', $restart, 202, {%$joined, epoch => '11'});
rejects('restart needs an epoch', $restart, 202, $registered);
rejects('restart cannot keep the parent epoch', $restart, 202, {%$registered, epoch => '10'});
rejects('restart cannot reuse the parent ID', $restart, 202, {%$registered, epoch => '11', runId => 5});
my $child_receipt = {%$registered, epoch => '11'};
is_deeply(reply($restart, 202, $child_receipt),
    {status => 'registered', runId => 7, epoch => '11', replayed => $yes}, 'restart replay');
is(encode_json([@{$request[2]}{qw(epoch runId)}]), '["10",5]', 'wire types for the parent handle');
my $forced = sub { $gateway->trigger_jobset('p', 'j', 1, 'request') };
is_deeply(reply($trigger, 202, $child_receipt),
    {status => 'registered', runId => 7, epoch => '11', replayed => $yes},
    'durable trigger preserves valid epoch on replay');
is_deeply(reply($forced, 202, {%$child_receipt, replayed => $no}),
    {status => 'registered', runId => 7, epoch => '11', replayed => $no},
    'forced durable trigger preserves valid epoch');
rejects('local acceptance cannot carry a restart epoch', $anonymous, 202, {%$joined, epoch => '11'});
rejects('ordinary registration must omit the epoch', $trigger, 202, {%$registered, epoch => undef});
is_deeply(reply($forced, 202, {%$registered, replayed => $no}),
    {status => 'registered', runId => 7, replayed => $no}, 'fresh forced registration');
is_deeply(\@request, ['POST', '/api/v1/jobsets/p/j/trigger', {force => $yes, triggerId => 'request'}],
    'force stays on the ordinary trigger route');
is_deeply(reply($trigger, 202, $joined), {status => 'accepted', runId => 7, reused => $yes},
    'local join with token');
is_deeply(reply($anonymous, 202, {%$joined, reused => $no}),
    {status => 'accepted', runId => 7, reused => $no}, 'fresh anonymous local run');
is_deeply(reply($trigger, 202, $registered), {status => 'registered', runId => 7, replayed => $yes},
    'durable replay');
rejects('anonymous registration', $anonymous, 202, $registered);
is(reply(sub { $gateway->trigger_jobset('p', 'j', 0, "\f") }, 202, $registered)->{status},
    'registered', 'form feed is significant under Lean trimAscii');
rejects('blank identity', sub { $gateway->trigger_jobset('p', 'j', 0, ' ') }, 202, $registered);
rejects('mixed durable and local receipt', $trigger, 202, {%$registered, reused => $no});
rejects('replay flag on local receipt', $trigger, 202, {%$joined, replayed => $no});
rejects('acceptance with error', $trigger, 202, {%$joined, code => 'jobset_disabled'});
rejects('wrong type of run identity', $trigger, 202, {%$joined, runId => '7'});
done_testing;
