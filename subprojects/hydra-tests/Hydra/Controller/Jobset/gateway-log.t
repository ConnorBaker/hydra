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
use MIME::Base64 qw(encode_base64url);
use URI::Escape qw(uri_escape);

my $selection = {name => ['a.b'], output => 'out'};
my $key = {project => 'p', name => 'j', epoch => '17', id => 0, selection => $selection, step => undef};
my $child = '/store/child<0>.drv';
my $step = {kind => 'build', subject => $child, closed => JSON::MaybeXS::true, elapsedMs => 0};
my $build = {status => 'running', selection => $selection, derivationPath => '/store/root.drv',
             activities => [{%$step, kind => 'copy'}, $step, $step]};
my $detail = {
    project => 'p', name => 'j', epoch => '17', selections => [$selection],
    run => {id => 0, source => 'flake', status => 'running', evaluation => {status => 'succeeded'}, builds => [$build]},
};
my $log = {key => $key, derivationPath => $build->{derivationPath}, text => '', source => 'local-store',
           truncated => JSON::MaybeXS::false};
my @reads;
my %scope;
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path) = @_;
    push @reads, "$method $path";
    my $body = $path =~ m{/runs/} ? $detail : $log ? {log => $log, %scope} : undef;
    return $body ? HTTP::Response->new(200, '', [], encode_json($body))
                 : HTTP::Response->new(404, '', [], '{"code":"unknown_log"}');
};

my $url = 'http://localhost/jobset/p/j/build/17/0/W1siYS5iIl0sIm91dCJd';
my $subject = encode_base64url(encode_json([$child]));
my $json = JSON::MaybeXS->new(utf8 => 1, canonical => 1);
my $api = 'GET /api/v1/jobsets/p/j/logs/17/0/' . uri_escape($json->encode($selection));

sub page {
    my ($suffix) = @_;
    @reads = ();
    return request(GET "$url$suffix", Accept => 'text/html');
}
like(page('')->decoded_content, qr/Log access is unavailable/, 'no capability on older gateway');
{
    local $step->{observedElapsedMs} = 1250;
    local $build->{timing} = {startedAtMs => 0, finishedAtMs => undef, elapsedMs => undef};
    my $summary = page('')->decoded_content;
    like($summary, qr{Started 1970-01-01 00:00:00.000 UTC.*?Elapsed unavailable}s, 'open build has no measured duration');
    like($summary, qr{Provider 0 ms.*?Observed 1.250s}s, 'separate step clocks on the build');
    like(page('/step/2')->decoded_content, qr{Provider duration.*?0 ms.*?Observed interval.*?1.250s}s,
        'step detail preserves provider zero and independent observation');
}
$detail->{logsEnabled} = JSON::MaybeXS::false;
like(page('')->decoded_content, qr/Log access is disabled/, 'disabled');
unlike(page('/step/2')->decoded_content, qr{View log}, 'disabled on step');
$detail->{logsEnabled} = JSON::MaybeXS::true;
my $html = page('')->decoded_content;
like($html, qr{\Q$url/log\E"}, 'scoped build log link');
like($html, qr{\Q$url/step/2\E".*\Q$url/step/3\E"}s, 'repeated steps have different links');
is_deeply(\@reads, ['GET /api/v1/jobsets/p/j/runs/17/0'], 'rendering links never fetches logs');
unlike(page('/step/1')->decoded_content, qr{View log}, 'copy has no build log');
$html = page('/step/2')->decoded_content;
like($html, qr{child&lt;0&gt;\.drv.*0 ms.*Closed.*Unknown}s, 'step identity and independent observations');
like($html, qr{\Q$url/step/2/log/$subject\E"}, 'subject tied to ordinal');
is(page('/step/4')->code, 404, 'unknown step');
like(page('/log')->decoded_content, qr{empty log}, 'empty log returned');
is_deeply(\@reads, [$api], 'one log request for the selected output');
for my $unsupported (undef, 'attempt', 'unknown', {attempt => {authority => 'w', attempt => '1', stream => 'build'}}) {
    %scope = (logScope => $unsupported);
    is(page('/log')->code, 502, 'reject an unverified or invalid log scope');
}
%scope = (logScope => 'derivation');
$key->{step} = {ordinal => 1, subject => $child};
$log->{derivationPath} = $child;
$log->{text} = "\n<script>unsafe()</script>&";
$log->{truncated} = JSON::MaybeXS::true;
my $path = "/step/2/log/$subject";
$html = page($path)->decoded_content;
is_deeply(\@reads, [$api . '/' . uri_escape($json->encode($key->{step}))], 'zero-based step with expected subject');
like($html, qr{Run 0.*&quot;a\.b&quot;.* / out}s, 'log names the exact job and output');
like($html, qr{child&lt;0&gt;\.drv.*local store.*another attempt.*Earlier text was omitted}s, 'source, scope and truncation');
like($html, qr{<code>\n&lt;script&gt;unsafe\(\)&lt;/script&gt;&amp;</code>}, 'preserve leading newline and escape text');
is(page("/step/3/log/$subject")->code, 502, 'reject wrong ordinal in reply');
$log = undef;
is(page($path)->code, 404, 'missing log is not empty');
for my $invalid ('/step/0', '/step/01', '/step/18446744073709551616', '/step/1/log/bad', '/log/path') {
    is(page($invalid)->code, 404, 'invalid log or step link');
    is_deeply(\@reads, [], 'invalid request refused locally');
}
is(page('/log?path=/other')->code, 400, 'no path query');
is(request(POST "$url/log", Referer => 'http://localhost/')->code, 405, 'read only');
is_deeply(\@reads, [], 'no path query or write reaches service');
done_testing;
