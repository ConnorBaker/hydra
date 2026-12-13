# HARNESS-NO-PRELOAD
use strict;
use warnings;
use File::Temp qw(tempdir);
use Test::More;
use HTTP::Request::Common qw(GET HEAD POST);
use HTTP::Response;
use JSON::MaybeXS qw(encode_json);
use URI;

BEGIN {
    $ENV{HYDRA_DATA} = tempdir(CLEANUP => 1);
    mkdir "$ENV{HYDRA_DATA}/www" or die $!;
    delete $ENV{HYDRA_WEB_PUBLIC_ORIGIN};
    $ENV{HYDRA_JOBSET_GATEWAY_ONLY} = 1;
    $ENV{HYDRA_JOBSET_GATEWAY_ENDPOINT} = 'http://localhost';
}
use Catalyst::Test 'Hydra';

my @reads;
my $builds = [map {
    +{status => $_, selection => {name => [$_], output => 'out'}}
} qw(pending running failed)];
my $key = {project => 'p & 0', name => '0', enabled => JSON::MaybeXS::false};
my @jobsets = (
    {%$key, runId => 0, epoch => '17',
     activity => {status => 'running', evaluation => 'pending', builds => $builds}},
    {%$key, name => 'registered', runId => 2},
    {%$key, name => 'idle', runId => undef},
);
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path) = @_;
    push @reads, "$method $path";
    return HTTP::Response->new(202, '', [], '{"accepted":true,"reused":false,"runId":1}') if $method eq 'POST';
    return HTTP::Response->new(200, '', [], encode_json({jobsets => \@jobsets}));
};

my $origin = 'http://localhost';
my $project = 'p%20%26%200';
my $scoped = "/jobset/$project/0";
for my $case (
    ['/queue', {view => 'queue'}],
    ['/evals', {view => 'evals'}],
    ['/all', {view => 'builds'}],
    ["/project/$project/all", {view => 'builds', project => $key->{project}}],
    ["$scoped/all", {view => 'builds', project => $key->{project}, jobset => '0'}],
) {
    my ($path, $query) = @$case;
    my $res = request(GET "$origin$path", Accept => 'text/html');
    is($res->code, 302, "$path redirects");
    my $uri = URI->new($res->header('Location'));
    is($uri->path, '/status', 'gateway status destination');
    is_deeply({$uri->query_form}, $query, 'preserve scope without query injection');
}
my $history = request(HEAD "$origin$scoped/evals", Accept => 'text/html');
is($history->code, 302, 'HEAD on jobset evaluations');
is($history->header('Location'), "$origin$scoped/runs", 'retained history link');
for my $path ('/all', '/queue-summary', "$scoped/evals") {
    is(request(GET "$origin$path", Accept => 'application/json')->code, 404, 'no classic JSON');
    is(request(GET "$origin$path?page=2")->code, 404, 'no silently dropped paging');
    is(request(POST "$origin$path", Referer => "$origin/")->code, 404, 'no write alias');
}
is(request(GET "$origin/all/other")->code, 404, 'no extra arguments');
is(request(GET "$origin/project/../all")->code, 404, 'no path traversal');
for my $scope (
    ['/project/Version%25201/all', {project => 'Version%201'}],
    ['/jobset/A/B%25%32%30C/all', {project => 'A', jobset => 'B%20C'}],
) {
    my ($path, $names) = @$scope;
    my $response = request(GET "$origin$path");
    is($response->code, 302, 'literal percent in a name');
    is_deeply({URI->new($response->header('Location'))->query_form},
              {%$names, view => 'builds'}, 'preserve names in status filters');
}
is(request(GET "$origin/jobset/A/B%252BC/evals")->header('Location'),
   "$origin/jobset/A/B%252BC/runs", 'history retains the literal escape');
is_deeply(\@reads, [], 'redirects and rejections use no service reads');
my $html = request(GET "$origin/queue-summary", Accept => 'text/html')->decoded_content;
is_deeply(\@reads, ['GET /api/v1/jobsets'], 'one summary read');
like($html, qr{/jobset/p%20%26%200/0/run/17/0}, 'exact run link');
like($html, qr{data-field="Evaluation">pending<.*data-field="Pending builds">1<.*data-field="Running builds">1<}s,
    'evaluation excluded from build counts');
like($html, qr{Activity unavailable.*No run}s, 'registration without progress differs from idle');
@jobsets = ();
like(request(GET "$origin/queue-summary")->decoded_content, qr/No jobsets are configured/, 'empty configuration');

# Two valid names can differ only by interpreting a literal percent escape.
my $path = '/jobset/Version%25201/B%252BC';
my $keyed = {project => 'Version%201', name => 'B%2BC', enabled => JSON::MaybeXS::true};
@jobsets = ({%$keyed, runId => undef},
            {%$keyed, project => 'Version 1', name => 'B+C', runId => undef});
my $projectPage = request(GET "$origin/project/Version%25201")->decoded_content;
like($projectPage, qr{href="\Q$origin$path\E"}, 'project links to the selected jobset');
@reads = ();
my $trigger = request(POST "$origin$path", Referer => "$origin/");
is_deeply(\@reads, ['POST /api/v1/jobsets/Version%25201/B%252BC/trigger'],
          'trigger the selected jobset exactly once');
is($trigger->header('Location'), "$origin$path", 'return to the same jobset');

done_testing;
