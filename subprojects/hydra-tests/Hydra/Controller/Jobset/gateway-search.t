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

like(page('/')->decoded_content, qr{action="[^"]*/search".*name="query"}s, 'search form on Projects');
@reads = ();
my $html = page('/search?query=WORKER')->decoded_content;
is_deeply(\@reads, ['GET /api/v1/jobsets'], 'one summary read across all jobsets');
like($html, qr{/jobset/p/j/run/45/0}, 'exact run zero');
like($html, qr{/jobset/p/j/build/45/0/W1siYS5iIl0sIm91dCJd}, 'exact segmented build link');
like($html, qr{/job/p/j/WyJhLmIiXQ"}, 'job retains the literal dot in its name');
like($html, qr{&lt;worker&gt;}, 'worker escaped');
like($html, qr{latest run}, 'search scope visible');
like(page('/search?query=a.b')->decoded_content, qr{/jobset/p/j/build/}, 'displayed name');
like(page('/search?query=out')->decoded_content, qr{/jobset/p/j/build/}, 'output name');
like(page('/search?query=legacy')->decoded_content, qr{/jobset/p/legacy"}, 'jobset without activity');
my $projects = decode_json(page('/search?query=p', 'application/json')->content)->{projects};
is_deeply($projects, ['p'], 'matching project returned once');
$html = page('/search?query=%3Ctest%3E')->decoded_content;
like($html, qr{No matches found}, 'no matches');
like($html, qr{&lt;test&gt;}, 'query escaped');
unlike($html, qr{<test>}, 'no raw query');
like(page('/search?query=a.*')->decoded_content, qr{No matches found}, 'literal query');
@reads = ();
is(page('/search?query=a&query=b')->code, 400, 'ambiguous query');
is(page('/search?query=match&page=1&page=2')->code, 400, 'ambiguous page');
is(page('/search?query=match&page=0')->code, 400, 'invalid page');
is(page('/search?query=%20')->code, 400, 'blank query');
is(request(POST 'http://localhost/search', Referer => 'http://localhost/')->code, 405, 'read-only');
is_deeply(\@reads, [], 'no request on invalid input');
@jobsets = (map { +{%$latest, name => "match-$_"} } 1 .. 51);
my $results = decode_json(page('/search?query=match', 'application/json')->content);
is(scalar @{$results->{jobsets}}, 50, 'bounded results');
is($results->{total}, 51, 'total in the sampled summary');
$html = page('/search?query=match')->decoded_content;
my ($next) = $html =~ /rel="next" href="([^"]+)"/;
ok($next, 'next page link');
$next =~ s/&amp;/&/g;
$html = request(GET $next, Accept => 'text/html')->decoded_content;
like($html, qr{/jobset/p/match-51"}, 'follow link to the final match');
unlike($html, qr{/jobset/p/match-50"}, 'no overlap for an unchanged summary');
like($html, qr/rel="prev"/, 'previous page link');
@jobsets = (map { +{%$latest, project => 'out', name => "out-$_"} } 1 .. 25);
$results = decode_json(page('/search?query=out&page=2', 'application/json')->content);
is($results->{total}, 51, 'count one project, 25 jobsets and 25 builds');
is_deeply([map { $_->{name} } @{$results->{builds}}], ['out-25'], 'page across groups');
@jobsets = ({%$latest, epoch => undef});
is(page('/search?query=j')->code, 502, 'invalid summaries are unavailable');
done_testing;
