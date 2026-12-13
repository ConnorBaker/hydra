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
my $ops = {mode => 'local', machines => [$worker, $evaluator],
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
like($machines->decoded_content, qr{&lt;agent&gt;.*&lt;system&gt;}s, 'escaped machine labels');
like($machines->decoded_content, qr{data-field="In use">0</td>}, 'observed zero');
like($machines->decoded_content, qr{data-field="In use">Unknown</td>}, 'usage missing');
my $roles = decode_json(page('/machines', 'application/json')->content)->{machines};
is(scalar @$roles, 2, 'a name can represent two roles');
ok(!exists $roles->[0]{endpoint}, 'unrecognized fields stay private');
my $runner = '/queue-runner-status';
my $status = decode_json(page($runner, 'application/json')->content);
is_deeply([@$status{qw(mode configured observed withoutRun unavailable)}],
          ['local', 2, 1, 1, 0], 'progress scope');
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
for my $bad ({mode => 'bad'}, {machines => [$worker, $worker]}, {machines => [{%$worker, slots => '2'}]},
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
done_testing;
