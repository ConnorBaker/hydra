# HARNESS-NO-PRELOAD
use strict;
use warnings;
use File::Temp qw(tempdir);
use Test::More;
use HTTP::Request::Common qw(GET POST);
use HTTP::Response;
use JSON::MaybeXS qw(encode_json decode_json);
use URI::Escape qw(uri_escape);

BEGIN {
    $ENV{HYDRA_DATA} = tempdir(CLEANUP => 1);
    mkdir "$ENV{HYDRA_DATA}/www" or die $!;
    delete $ENV{HYDRA_WEB_PUBLIC_ORIGIN};
    delete $ENV{HYDRA_JOBSET_BUILD_INPUTS};
    $ENV{HYDRA_JOBSET_GATEWAY_ONLY} = 1;
    $ENV{HYDRA_JOBSET_GATEWAY_ENDPOINT} = 'http://localhost';
}
use Catalyst::Test 'Hydra';

my $selection = {name => ['a.b'], output => 'out'};
my $id = 9007199254740993;
my $build = {status => 'succeeded', selection => $selection,
    derivationPath => '/store/job<1>.drv', outputPath => '/store/result'};
my $key = {project => 'p', name => 'j', epoch => '17', id => $id, selection => $selection};
my $run = {id => $id, source => 'source', status => 'failed', evaluation => {status => 'failed'}, builds => [$build]};
my $detail = {project => 'p', name => 'j', epoch => '17', selections => [$selection], run => $run};
my $inputs = {key => $key, derivationPath => $build->{derivationPath}, outputPath => $build->{outputPath},
    sources => ['/store/src<&>'], derivations => [{path => '/store/tool<1>.drv', outputs => ['out', 'dev&', '0']}]};
my $url = "http://localhost/jobset/p/j/build/17/$id/W1siYS5iIl0sIm91dCJd";
my $path = "$url/inputs";
my $token = uri_escape(JSON::MaybeXS->new(utf8 => 1, canonical => 1)->encode($selection));
my @reads;
my $reply;
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path) = @_;
    push @reads, "$method $path";
    return HTTP::Response->new(200, '', [], encode_json($detail)) if $path =~ m{/runs/};
    return $reply // HTTP::Response->new(200, '', [], encode_json({inputs => $inputs}));
};

sub page {
    my ($suffix, $accept) = @_;
    @reads = ();
    return request(GET "$path$suffix", Accept => ($accept // 'text/html'));
}

unlike(request(GET $url)->decoded_content, qr/Declared build inputs/, 'no link by default');
is(page('')->code, 404, 'default off');
is_deeply(\@reads, [], 'disabled link reads nothing');
$ENV{HYDRA_JOBSET_BUILD_INPUTS} = '1';
is(page('?selection=other')->code, 400, 'no alternate selection');
is_deeply(\@reads, [], 'query rejected before reading');
is(request(POST $path, Origin => 'http://localhost')->code, 405, 'read only');
is_deeply(\@reads, [], 'write blocked before reading');
like(request(GET $url, Accept => 'text/html')->decoded_content, qr{/inputs">Declared build inputs}, 'link for successful build');
my $view = page('');
is($view->header('Cache-Control'), 'no-store', 'paths are not cacheable');
my $html = $view->decoded_content;
is_deeply(\@reads, ["GET /api/v1/jobsets/p/j/runs/17/$id", "GET /api/v1/jobsets/p/j/inputs/17/$id/$token"],
    'selected output at exact historical run only');
like($html, qr{job&lt;1&gt;.*tool&lt;1&gt;.*out.*dev&amp;.*>0<.*src&lt;&amp;&gt;}s, 'escaped ordered direct declaration');
is_deeply(decode_json(page('', 'application/json')->content), {inputs => $inputs}, 'preserve exact declaration');
{
    local $inputs->{sources} = [];
    local $inputs->{derivations} = [];
    like(page('')->decoded_content, qr/No input derivations declared.*No source paths declared/s, 'known empty');
}
$reply = HTTP::Response->new(200, '', [], '{"inputs":null}');
like(page('')->decoded_content, qr/no usable input declaration/, 'unavailable');
is_deeply(decode_json(page('', 'application/json')->content), {inputs => undef}, 'explicit null');
for my $code (qw(unknown_run unknown_build)) {
    $reply = HTTP::Response->new(404, '', [], encode_json({code => $code}));
    is(page('')->code, 404, $code);
}
for my $change ({project => 'x'}, {name => 'x'}, {epoch => '18'}, {id => $id - 1}, {id => "$id"},
    {selection => {name => ['a','b'], output => 'out'}}, {selection => {%$selection, output => 'dev'}}) {
    $reply = HTTP::Response->new(200, '', [], encode_json({inputs => {%$inputs, key => {%$key, %$change}}}));
    is(page('')->code, 502, 'crossed input key rejected');
}
for my $bad ({derivationPath => '/elsewhere'}, {outputPath => '/other'}, {outputPath => undef},
    {sources => [1]}, {sources => [' ']}, {derivations => undef}, {derivations => [{path => '/x', outputs => [undef]}]},
    {sources => [('x') x 4097]}, {sources => ['x' x 1048576]}) {
    $reply = HTTP::Response->new(200, '', [], encode_json({inputs => {%$inputs, %$bad}}));
    is(page('')->code, 502, 'inconsistent, malformed or oversized input declaration rejected');
}
for my $body ('{}', '{"inputs":null,"code":"x"}', '{"inputs":null,"extra":true}') {
    $reply = HTTP::Response->new(200, '', [], $body);
    is(page('')->code, 502, 'missing or ambiguous observation');
}
$reply = HTTP::Response->new(200, '', ['Client-Aborted' => 'max_size'], '{"inputs":null}');
is(page('')->code, 502, 'aborted reply rejected even if its prefix parses');
$reply = undef;
{
    local $detail->{selections} = [];
    is(page('')->code, 502, 'unselected build');
    is(scalar @reads, 1, 'no input query for unselected build');
}
{
    local $run->{builds} = [];
    is(page('')->code, 404, 'missing build');
    is(scalar @reads, 1, 'no input query for absent build');
}
{
    local $build->{outputPath};
    local $build->{reportedPath} = '/store/result';
    is(page('')->code, 404, 'reported path alone is insufficient');
    is(scalar @reads, 1, 'no input query for unverified result');
}
{
    local $run->{builds} = [$build, $build];
    is(page('')->code, 502, 'ambiguous build');
    is(scalar @reads, 1, 'no input query for duplicate');
}
done_testing;
