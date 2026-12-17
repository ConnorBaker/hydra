# HARNESS-NO-PRELOAD
use strict;
use warnings;
use File::Temp qw(tempdir);
use Test::More;
use Digest::SHA qw(sha256_hex);
use HTTP::Request::Common qw(GET HEAD POST);
use HTTP::Response;
use JSON::MaybeXS qw(encode_json decode_json);

BEGIN {
    $ENV{HYDRA_DATA} = tempdir(CLEANUP => 1);
    mkdir "$ENV{HYDRA_DATA}/www" or die $!;
    delete $ENV{HYDRA_WEB_PUBLIC_ORIGIN};
    delete $ENV{HYDRA_JOBSET_ATTEMPT_LOGS};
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
my $archive = HTTP::Response->new(501, '', [], '{"code":"unsupported_attempt_logs"}');
my @reads;
my ($lookup, $posted);
my %scope;
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path) = @_;
    push @reads, "$method $path";
    if ($path eq '/api/v2/jobsets/attempt-logs' || $path eq '/api/v2/jobsets/attempt-result') {
        $posted = $_[3];
        return $lookup;
    }
    return $archive if $path =~ m{/attempt-logs/};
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
unlike(page('/step/2')->decoded_content, qr{View log|Archived attempt}, 'both readers disabled');
my $runRead = 'GET /api/v1/jobsets/p/j/runs/17/0';
my $discovery = 'GET /api/v2/jobsets/p/j/attempt-logs/17/0/' . uri_escape($json->encode($selection)) . '/';
my $second = {%$key, step => {ordinal => 1, subject => $child}};
my $third = {%$key, step => {ordinal => 2, subject => $child}};
my $first = {key => $second, derivationPath => $child,
             identity => {authority => '<host>', attempt => 'one&two', stream => '<out>'}};
my $other = {%$first, identity => {%{$first->{identity}}, stream => 'err'}};
my $last = {%$first, identity => {%{$first->{identity}}, attempt => '0'}};

sub bindings {
    my ($key, @rows) = @_;
    return HTTP::Response->new(200, '', [], encode_json({attemptBindings => {key => $key, bindings => \@rows}}));
}

$archive = bindings($second, $first, $other, $last);
my $attempts = page('/step/2')->decoded_content;
is_deeply(\@reads, [$runRead, $discovery . uri_escape($json->encode($second->{step}))],
    'only the exact retained step and binding list, without fetching log bytes');
like($attempts, qr{Archived attempt streams.*&lt;host&gt;.*one&amp;two.*&lt;out&gt;.*one&amp;two.*>err<.*>0<.*&lt;out&gt;}s,
    'two streams and a second attempt in archive order with escaped identities');
unlike($attempts, qr{View log|<host>|<out>}, 'independent from derivation log access');
my $selector = sha256_hex($json->encode($first));
my $resultPath = "/step/2/attempt-result/$selector";
unlike($attempts, qr{attempt-result/}, 'command results require explicit opt-in');
is(page($resultPath)->code, 404, 'result also defaults off');
is_deeply(\@reads, [], 'no disabled result reads');
my $pathFirst = "/step/2/attempt-log/$selector";
unlike($attempts, qr/attempt-log\//, 'discovery alone does not publish stream contents');
is(page($pathFirst)->code, 404, 'attempt log publication defaults off');
is_deeply(\@reads, [], 'no reader call when disabled');
{
    local $ENV{HYDRA_JOBSET_ATTEMPT_LOGS} = 1;
    my $pathLast = '/step/2/attempt-log/' . sha256_hex($json->encode($last));
    my $links = page('/step/2')->decoded_content;
    like($links, qr{\Q$url$pathFirst\E".*\Q$url$pathLast\E"}s, 'distinct attempt links in archive order');
    my @visible = ($runRead, $discovery . uri_escape($json->encode($second->{step})));
    is_deeply(\@reads, \@visible, 'enabled listing fetches no bytes');
    is(page("$pathFirst?path=/other")->code, 400, 'reject query overrides');
    is(request(HEAD "$url$pathFirst")->code, 405, 'no log request for HEAD');
    my $post = request(POST "$url$pathFirst", Referer => 'http://localhost/');
    is($post->code, 405, 'GET only');
    is($post->header('Allow'), 'GET', 'do not advertise HEAD');
    is_deeply(\@reads, [], 'invalid requests stay local');

    like($links, qr{\Q$url$resultPath\E"}, 'result link uses the same exact binding');
    is(page("$resultPath?step=1")->code, 400, 'no result query');
    is(request(HEAD "$url$resultPath")->code, 405, 'no result HEAD');
    is(request(POST "$url$resultPath", Referer => 'http://localhost/')->code, 405, 'no result POST');
    is_deeply(\@reads, [], 'rejected result requests stay local');
    my $result = {binding => $first, exitCode => 0, status => 'unconfirmed'};
    $lookup = HTTP::Response->new(200, '', [], encode_json($result));
    $archive = bindings($second, $last, $first);
    my $command = page($resultPath);
    is($command->code, 200, 'assessment independent of command success');
    is($command->header('Cache-Control'), 'no-store', 'no caching the attempt result');
    like($command->decoded_content, qr{child&lt;0&gt;.*&lt;host&gt;.*one&amp;two.*&lt;out&gt;.*Command exit code</th><td>0</td>.*assessment</th><td>unconfirmed</td>}s,
        'escaped identity, zero exit and unconfirmed assessment');
    is_deeply($posted, $first, 'result submits exactly the rediscovered binding');
    my @resultReads = (@visible, 'POST /api/v2/jobsets/attempt-result');
    is_deeply(\@reads, \@resultReads, 'no stream bytes required');
    my $upper = {binding => $last, exitCode => 4294967295, status => 'failed'};
    $lookup = HTTP::Response->new(200, '', [], encode_json($upper));
    my $lastResult = '/step/2/attempt-result/' . sha256_hex($json->encode($last));
    is_deeply(decode_json(request(GET "$url$lastResult", Accept => 'application/json')->content), $upper,
        'attempt zero and maximum exit preserved');
    for my $bad ($upper, {%$result, binding => $other}, {%$result, binding => {%$first, key => $third}},
            {%$result, binding => {%$first, derivationPath => '/other'}}, {%$result, text => 'leak'},
            (map {+{%$result, exitCode => $_}} undef, '0', -1, 4294967296, JSON::MaybeXS::false),
            (map {+{%$result, status => $_}} undef, 'running', 'pending', 'unknown')) {
        $lookup = HTTP::Response->new(200, '', [], encode_json($bad));
        is(page($resultPath)->code, 502, 'reject crossed or invalid result');
    }
    for my $case ([404, 'unknown_attempt_result', 404], [501, 'unsupported_attempt_result', 501],
                  [404, 'unknown_attempt_log', 502], [500, 'unavailable', 502]) {
        $lookup = HTTP::Response->new($case->[0], '', [], encode_json({code => $case->[1]}));
        is(page($resultPath)->code, $case->[2], 'distinguish missing, unsupported and failed results');
        is_deeply(\@reads, \@resultReads, 'no fallback or result retry');
    }
    $archive = bindings($second, $last);
    is(page($resultPath)->code, 404, 'expired selector');
    is_deeply(\@reads, \@visible, 'no result lookup without exact fresh binding');

    my $bytes = {%$log, key => $second, derivationPath => $child, source => 'archive<0>',
                 text => "<script>&", truncated => JSON::MaybeXS::true};
    my $answer = {log => $bytes, logScope => {attempt => $first->{identity}}};
    $lookup = HTTP::Response->new(200, '', [], encode_json($answer));
    $archive = bindings($second, $last, $first);
    my $stream = page($pathFirst);
    is($stream->code, 200, 'archived stream even with derivation logs disabled');
    is($stream->header('Cache-Control'), 'no-store', 'archive page not cached');
    is_deeply(\@reads, [@visible, 'POST /api/v2/jobsets/attempt-logs'], 'resolve visible step, rediscover, then fetch');
    is_deeply($posted, $first, 'exact rediscovered binding despite reordering');
    like($stream->decoded_content, qr{archive&lt;0&gt;.*&lt;host&gt;.*one&amp;two.*&lt;out&gt;.*Earlier text was omitted.*&lt;script&gt;&amp;}s,
        'escaped source, attempt and log bytes');
    unlike($stream->decoded_content, qr{another attempt|<script>&}, 'no derivation log warning or raw content');
    my $empty = {log => {%$bytes, text => '', truncated => JSON::MaybeXS::false}, logScope => {attempt => $last->{identity}}};
    $lookup = HTTP::Response->new(200, '', [], encode_json($empty));
    like(page($pathLast)->decoded_content, qr{attempt <code>0</code>.*archive returned an empty log}s, 'empty stream on attempt zero');
    is_deeply($posted, $last, 'second attempt selected independently');
    is_deeply(decode_json(request(GET "$url$pathLast", Accept => 'application/json')->content), $empty, 'JSON retains scope');

    for my $bad ({%$answer, logScope => 'derivation'}, $empty, {%$answer, logScope => {attempt => $other->{identity}}},
                 {%$answer, log => {%$bytes, key => $third}}, {%$answer, log => {%$bytes, derivationPath => '/other'}},
                 {%$answer, log => {%$bytes, text => "\x{2603}" x 21846}}) {
        $lookup = HTTP::Response->new(200, '', [], encode_json($bad));
        my $denied = page($pathFirst);
        is($denied->code, 502, 'reject crossed identity, step, path or oversized bytes');
        unlike($denied->decoded_content, qr{&lt;script&gt;&amp;|<script>&}, 'failed validation hides provider text');
    }
    $lookup = HTTP::Response->new(404, '', [], '{"code":"unknown_attempt_log"}');
    is(page($pathFirst)->code, 404, 'expired stream distinct from empty');
    is_deeply(\@reads, [@visible, 'POST /api/v2/jobsets/attempt-logs'], 'no fallback after expiration');
    $archive = bindings($second, $last);
    is(page($pathFirst)->code, 404, 'removed binding');
    is_deeply(\@reads, \@visible, 'no bytes after binding disappears');
    $archive = bindings($third, {%$first, key => $third});
    is(page("/step/3/attempt-log/$selector")->code, 404, 'same subject and identity at another ordinal');
    is_deeply(\@reads, [$runRead, $discovery . uri_escape($json->encode($third->{step}))], 'full binding selector');
    is(page("/step/1/attempt-log/$selector")->code, 404, 'copy step cannot select a stream');
    is_deeply(\@reads, [$runRead], 'wrong activity kind stops before discovery');
    my $large = {%$first, identity => {%{$first->{identity}}, authority => 'x' x 4096}};
    $archive = bindings($second, $large);
    unlike(page('/step/2')->decoded_content, qr{attempt-log/}, 'no oversized binding link');
    is(page('/step/2/attempt-log/' . sha256_hex($json->encode($large)))->code, 404, 'no oversized binding POST');
    is_deeply(\@reads, \@visible, 'no lookup for oversized binding');
}
$archive = bindings($third);
unlike(page('/step/3')->decoded_content, qr{Archived attempt}, 'empty archive for repeated subject');
is_deeply(\@reads, [$runRead, $discovery . uri_escape($json->encode($third->{step}))],
    'same subject at its own later ordinal');
for my $reply (bindings($third, $first), bindings($second, $first, {%$last, key => $third}),
               bindings($second, $first, $first), HTTP::Response->new(500)) {
    $archive = $reply;
    my $page = page('/step/2');
    is($page->code, 200, 'archive failure preserves the build step');
    like($page->decoded_content, qr{child&lt;0&gt;\.drv.*Archived attempt information is unavailable}s,
        'distinguish unavailable metadata from an empty result');
    unlike($page->decoded_content, qr{one&amp;two|Archived attempt streams}, 'no partial or crossed list');
}
@reads = ();
is_deeply(decode_json(request(GET "$url/step/2", Accept => 'application/json')->content), $step, 'unchanged step JSON');
is(request(HEAD "$url/step/2", Accept => 'text/html')->code, 200, 'step HEAD');
is_deeply(\@reads, [$runRead, $runRead], 'no discovery for JSON or HEAD');
{
    local $build->{activities}[0] = {%$step, subject => '0'};
    my $zero = {%$key, step => {ordinal => 0, subject => '0'}};
    $archive = bindings($zero, {%$first, key => $zero, derivationPath => '0'});
    like(page('/step/1')->decoded_content, qr{Archived attempt streams}, 'first ordinal and nonblank zero subject');
    local $step->{subject} = ' ';
    is(page('/step/2')->code, 200, 'blank subject still readable');
    is_deeply(\@reads, [$runRead], 'blank subject has no attempt identity');
}
$archive = bindings($second, $first);
$detail->{logsEnabled} = JSON::MaybeXS::true;
my $html = page('')->decoded_content;
like($html, qr{\Q$url/log\E"}, 'scoped build log link');
like($html, qr{\Q$url/step/2\E".*\Q$url/step/3\E"}s, 'repeated steps have different links');
is_deeply(\@reads, ['GET /api/v1/jobsets/p/j/runs/17/0'], 'rendering links never fetches logs');
unlike(page('/step/1')->decoded_content, qr{View log}, 'copy has no build log');
is_deeply(\@reads, [$runRead], 'no archive read for a copy');
$html = page('/step/2')->decoded_content;
like($html, qr{derivation log above may describe another attempt}, 'derivation link is independent');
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
