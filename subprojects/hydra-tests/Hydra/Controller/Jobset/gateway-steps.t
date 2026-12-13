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

my $step = {kind => 'build', subject => '<dep>', closed => JSON::MaybeXS::true, elapsedMs => 0};
my $build = {selection => {name => ['a.b'], output => 'out'}, activities => [
    $step, {%$step, kind => 'copy'}, {%$step, kind => 'substitute'}, $step,
]};
my $run = {project => 'p', name => 'j', enabled => JSON::MaybeXS::false,
           runId => 0, epoch => '42', builds => [
    $build, {selection => {name => ['a', 'b'], output => 'out'}, activities => []},
    {selection => {name => ['a', 'b'], output => 'dev'}, activities => undef},
]};
my $result = {steps => [
    $run, {%$run, name => 'registered', builds => undef},
    {%$run, name => 'legacy', epoch => undef, builds => undef},
    {%$run, name => 'idle', epoch => undef, runId => undef, builds => undef},
    {%$run, name => 'waiting', builds => []},
]};
my @requests;
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path) = @_;
    push @requests, "$method $path";
    return HTTP::Response->new(200, '', [], encode_json($result));
};

my $url = 'http://localhost/steps';
my $html = request(GET $url, Accept => 'text/html')->decoded_content;
is_deeply(\@requests, ['GET /api/v1/steps'], 'one steps operation for all jobsets');
like($html, qr{/jobset/p/j/build/42/0/W1siYS5iIl0sIm91dCJd#tabs-steps}, 'literal dot and zero ID');
like($html, qr{/jobset/p/j/build/42/0/W1siYSIsImIiXSwib3V0Il0#tabs-steps}, 'nested name');
like($html, qr{/job/p/j/WyJhLmIiXQ"}, 'literal dot is one job segment');
is(scalar(() = $html =~ m{/job/p/j/WyJhIiwiYiJd"}g), 2, 'both nested outputs link to the same job');
like($html, qr/>build<.*>copy<.*>substitute<.*>build</s, 'ordered repeated activity');
like($html, qr/&lt;dep&gt;.*0 ms.*Closed.*Unknown/s, 'closure with no outcome');
like($html, qr/No build steps were observed/, 'empty trace');
like($html, qr/Build step information is unavailable/, 'unobserved trace');
like($html, qr/No builds were reported/, 'empty build list');
like($html, qr/No run is available/, 'idle jobset');
like($html, qr{/jobset/p/registered/run/42/0}, 'registration links to an exact read');
unlike($html, qr{/jobset/p/legacy/run/}, 'no invented legacy epoch');
like($html, qr/registration\. Open the run/, 'exact run guidance');
is_deeply(decode_json(request(GET $url, Accept => 'application/json')->content), $result, 'JSON projection');
is(request(HEAD $url)->code, 200, 'read-only HEAD');
@requests = ();
is(request(POST $url, Referer => 'http://localhost/')->code, 405, 'reject writes');
is_deeply(\@requests, [], 'no write reaches the service');
for my $bad ({epoch => undef}, {runId => undef}, {builds => [$build, $build]},
             {builds => [{selection => $build->{selection}}]},
             {builds => [{%$build, activities => [{%$step, closed => 1}]}]}) {
    $result = {steps => [{%$run, %$bad}]};
    is(request(GET $url)->code, 502, 'reject malformed observation');
}
$result = {steps => [], operations => {}};
is(request(GET $url)->code, 502, 'reject mixed operation tags');
$result = {steps => []};
like(request(GET $url, Accept => 'text/html')->decoded_content, qr/No jobsets are configured/, 'empty list');

done_testing;
