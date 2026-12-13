use strict;
use warnings;
use Test::More;
use HTTP::Response;
use LWP::Protocol::http;
use JSON::MaybeXS qw(encode_json);
use Hydra::Helper::JobsetGateway;

# Exercise the actual reply interpretation without contacting a service.
my ($response, @request);
{
    package ScriptedGateway;
    use parent 'Hydra::Helper::JobsetGateway';
    sub _request { shift; @request = @_; return $response }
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
    my $observed = reply($list_runs, 200, $history);
    is_deeply($observed, $history, "history with a legacy record");
    is(encode_json([map { $_->{id} } @{$observed->{runs}}]), "[0,2,10]", "history IDs remain numbers");
    is_deeply(\@request, ['GET', '/api/v1/jobsets/p/j/runs'], 'jobset history route');
    my $reply = reply($get_run, 200, $saved);
    is_deeply($reply, $saved, "original run and selections");
    is(encode_json([$reply->{run}->{id}]), "[0]", "run ID remains numeric after correlation");
    is_deeply(\@request, ['GET', '/api/v1/jobsets/p/j/runs/17/0'], 'scoped run route');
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
