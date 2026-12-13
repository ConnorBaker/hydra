use strict;
use warnings;
use Test::More;
use HTTP::Response;
use LWP::Protocol::http;
use JSON::MaybeXS qw(encode_json);
use Hydra::Helper::JobsetGateway;

# Exercise the actual reply interpretation without contacting a service.
my $response;
{
    package ScriptedGateway;
    use parent 'Hydra::Helper::JobsetGateway';
    sub _request { return $response }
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
