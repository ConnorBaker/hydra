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

my $build = {selection => {name => ['a.b'], output => 'out'}, status => 'running', worker => '<worker>'};
my $activity = {status => 'running', evaluation => 'succeeded', builds => [$build]};
my $latest = {project => 'p', name => 'j', enabled => JSON::MaybeXS::false, runId => 0,
              epoch => '45', activity => $activity};
my @jobsets = ($latest,
    {project => 'p', name => 'legacy', enabled => JSON::MaybeXS::true, runId => 17},
    {project => 'q', name => 'new', enabled => JSON::MaybeXS::true, runId => undef},
);
my @reads;
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path) = @_;
    push @reads, "$method $path";
    return HTTP::Response->new(200, '', [], encode_json({jobsets => \@jobsets}));
};

sub page {
    my ($path, $type) = @_;
    return request(GET("http://localhost$path", Accept => $type // 'text/html'));
}

{
    local $activity->{status} = 'failed';
    local $activity->{builds} = [$build,
        map { +{selection => {name => [$_], output => 'out'}, status => $_} }
        qw(running failed cancelled unconfirmed succeeded pending)];
    my $registered = {%$latest, name => 'registered', activity => undef};
    my $empty = {%$latest, name => 'empty', activity => {%$activity, builds => []}};
    push @jobsets, $registered, $empty;
    for my $path ('/', '/project/p') {
        @reads = ();
        my $index = page($path)->decoded_content;
        is_deeply(\@reads, ['GET /api/v1/jobsets'], "$path uses one summary read");
        like($index, qr{/jobset/p/j/run/45/0">Run 0</a>\s*<span[^>]+>Failed</span>}, "$path links exact failed run");
        like($index, qr{data-field="Evaluation"><span[^>]+>Succeeded</span>}, "$path independent evaluation");
        like($index, qr{>2 running</span>}, "$path counts repeated outcomes");
        for my $status (qw(failed cancelled unconfirmed succeeded pending)) {
            like($index, qr{>1 $status</span>}, "$path counts $status");
        }
        like($index, qr{>Disabled</span>}, "$path keeps disabled jobsets visible");
        like($index, qr{/registered/run/45/0">Run 0</a>\s*<span[^>]+>Registered</span>}, "$path registration only");
        like($index, qr{data-field="Reported builds">Unavailable}, "$path missing activity");
        like($index, qr{data-field="Reported builds">\s*0\s*</td>}, "$path observed zero builds");
        unlike($index, qr{/legacy/run/}, "$path cannot link a run without its epoch");
        if ($path eq '/') {
            like($index, qr{>No run[\s<]}, 'never triggered');
        } else {
            unlike($index, qr{/jobset/q/}, 'project scope');
        }
    }
    splice @jobsets, -2;
    @reads = ();
}

like(page('/')->decoded_content, qr{href="[^"]*/status"}, 'navigation to status');
my $html = page('/status')->decoded_content;
is_deeply(\@reads, [('GET /api/v1/jobsets') x 2], 'one summary request per page');
like($html, qr{/jobset/p/j/run/45/0}, 'run zero with epoch');
like($html, qr/class="nav-link active"\s+aria-current="page"\s+href=/, 'active filter has separate attributes');
like($html, qr/class="nav-link"\s+href="[^"]*state=running/, 'other filters keep a separate href');
like($html, qr{/jobset/p/j/build/45/0/W1siYS5iIl0sIm91dCJd}, 'exact segmented build link');
like($html, qr{&lt;worker&gt;}, 'worker escaped');
like($html, qr{Disabled}, 'disabled jobset retains observations');
unlike($html, qr{/legacy/run/}, 'no invented epoch');
my $json = page('/status', 'application/json')->content;
like($json, qr/"runId":0\b/, 'numeric run ID');
my $rows = decode_json($json)->{rows};
is_deeply([map { $_->{status} } @$rows], [qw(running succeeded unavailable idle)], 'work first, unknown and idle distinct');
is_deeply(decode_json(page('/status?state=running', 'application/json')->content)->{rows},
    [$rows->[0]], 'running build only, regardless of overall status');
is(page('/status?state=running&state=idle')->code, 400, 'ambiguous filter');
is(page('/status?state=queued')->code, 400, 'no inferred executor queue');
{
    local $activity->{status} = 'cancelled';
    local $build->{status} = 'cancelled';
    my $filtered = decode_json(page('/status?state=cancelled', 'application/json')->content);
    is_deeply([map { [$_->{status}, $_->{runStatus}] } @{$filtered->{rows}}],
        [['cancelled', 'cancelled']], 'explicit cancellation survives filtering');
    is_deeply(decode_json(page('/status?state=failed', 'application/json')->content)->{rows},
        [], 'cancellation does not count as failure');
}

is(request(HEAD 'http://localhost/status')->code, 200, 'HEAD reads status');
@reads = ();
is(request(POST 'http://localhost/status', Referer => 'http://localhost/')->code, 405, 'read-only');
is_deeply(\@reads, [], 'no upstream command');
{
    local $activity->{status} = 'failed';
    local $activity->{evaluation} = 'unconfirmed';
    local $build->{status} = 'pending';
    my $pending = decode_json(page('/status?state=pending', 'application/json')->content);
    is_deeply([map { $_->{runStatus} } @{$pending->{rows}}], ['failed'], 'run and build outcomes can differ');
    like(page('/status?state=unconfirmed')->decoded_content, qr{data-field="Work">.*Evaluation}s,
        'unconfirmed evaluation remains visible');
}
{
    local $activity->{evaluation} = 'pending';
    my $url = '/status?view=';
    my $queue = decode_json(page($url . 'queue', 'application/json')->content);
    is_deeply([map { $_->{status} } @{$queue->{rows}}], [qw(running pending)], 'visible work in the latest runs');
    is($queue->{unavailable}, 1, 'unobserved status reported separately');
    like(page($url . 'queue')->decoded_content, qr{Activity unavailable for 1&nbsp;jobset}, 'coverage visible');
    my $running = decode_json(page($url . 'running', 'application/json')->content);
    is_deeply([map { $_->{worker} } @{$running->{rows}}], ['<worker>'], 'running builds only');
    my $evals = decode_json(page($url . 'evals', 'application/json')->content);
    is_deeply([map { $_->{status} } @{$evals->{rows}}], ['pending'], 'latest evaluations only');
    my $path = $url . 'builds&project=p&jobset=j';
    my $builds = decode_json(page($path, 'application/json')->content);
    is_deeply($builds->{rows}, $running->{rows}, 'builds in the chosen jobset');
    is($builds->{unavailable}, 0, 'outside jobsets excluded');
    like(page($path)->decoded_content, qr{jobset=j}, 'scope retained in links');
    my $scoped = page('/status?jobset=j&state=running&project=p&view=builds')->decoded_content;
    like($scoped, qr{/job/p/j/WyJhLmIiXQ"}, 'job and output have separate links');
    like($scoped, qr{dropdown-item active"[^>]+jobset=j[^>]*>Latest builds</a>}, 'scope highlights builds regardless of filter order');
    like($scoped, qr{/jobset/p/j/runs"[^>]*>\s*Evaluations}, 'jobset menu opens evaluation history');
    is(page($url . 'builds&project=q&jobset=j')->code, 404, 'project mismatch');
    is(page($url . 'builds&jobset=j')->code, 400, 'jobset needs project');
    is(page($path . '&project=q')->code, 400, 'duplicate scope');
    is(page($url . 'evals&view=queue')->code, 400, 'duplicate view');
}
for my $bad ({epoch => undef}, {epoch => 45}, {runId => undef},
             {activity => {%$activity, evaluation => 'queued'}},
             {activity => {%$activity, builds => [$build, $build]}},
             {activity => {%$activity, builds => [{%$build, worker => 1}]}}) {
    @jobsets = ({%$latest, %$bad});
    is(page('/status')->code, 502, 'reject malformed summary');
}
@jobsets = ();
like(page('/status')->decoded_content, qr{No jobsets are configured}, 'empty deployment');
done_testing;
