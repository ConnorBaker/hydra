# HARNESS-NO-PRELOAD
use strict;
use warnings;
use File::Temp qw(tempdir);
use Test::More;
use HTTP::Request::Common qw(GET POST);
use HTTP::Response;
use JSON::MaybeXS qw(encode_json);

BEGIN {
    $ENV{HYDRA_DATA} = tempdir(CLEANUP => 1);
    mkdir "$ENV{HYDRA_DATA}/www" or die $!;
    delete $ENV{HYDRA_WEB_PUBLIC_ORIGIN};
    $ENV{HYDRA_JOBSET_GATEWAY_ONLY} = 1;
    $ENV{HYDRA_JOBSET_GATEWAY_ENDPOINT} = 'http://localhost';
}
use Catalyst::Test 'Hydra';

my ($yes, $no) = (JSON::MaybeXS::true, JSON::MaybeXS::false);
my $url = 'http://localhost/jobset/Version%25201/ci';
my $scope = {project => 'Version%201', name => 'ci'};
my $run = {source => 'src', status => 'pending', builds => [], evaluation => {status => 'pending'}};
my $jobset = {%$scope, enabled => $yes, source => 'src', selections => [],
              latest => {%$run, id => 7}, epoch => '123'};
my $receipt = {accepted => $yes, durable => $yes, replayed => $no, epoch => '456', runId => 9};
my @writes;
my $parent;
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path, $body) = @_;
    if ($method eq 'POST') {
        push @writes, [$path, $body];
        return HTTP::Response->new($receipt->{code} ? 409 : 202, '', [], encode_json($receipt));
    }
    my $reply = $path =~ m{/runs/(\d+)/(\d+)\z}
        ? {%$scope, epoch => "$1", selections => [], run => {%$run, id => 0 + $2}}
        : {jobset => $jobset};
    $reply->{parent} = $parent if $parent && $reply->{run} && $reply->{run}{id} == 9;
    return HTTP::Response->new(200, '', [], encode_json($reply));
};

for my $change ({}, {restartEnabled => $no}, {restartEnabled => $yes, enabled => $no},
                {restartEnabled => $yes, epoch => undef}, {restartEnabled => $yes, latest => undef}) {
    local @$jobset{keys %$change} = values %$change;
    my $page = request(GET $url);
    is($page->code, 200, 'jobset still readable');
    unlike($page->decoded_content, qr/name="restartId"/, 'no unavailable restart');
}
$jobset->{restartEnabled} = $yes;
my $html = request(GET $url)->decoded_content;
my ($token) = $html =~ /name="restartId"\s+value="([0-9a-f-]{36})"/;
ok($token, 'restart has its own request identity');
like($html, qr/name="restart"\s+value="123-7"/, 'restart pins the displayed run');
my $form = [restart => '123-7', restartId => $token];
is(request(POST $url, $form)->code, 403, 'requires same origin');
is(request(POST "$url?restart=123-7", Referer => $url)->code, 400, 'no query restart');
for my $fields ([restart => '123-7'], [restartId => $token], [@$form, triggerId => $token],
                [@$form, restart => '123-8'], [restart => '123-0', restartId => $token],
                [restart => '123-18446744073709551616', restartId => $token],
                [restart => '123-7', restartId => 'invalid']) {
    is(request(POST $url, Referer => $url, Content => $fields)->code, 400, 'invalid restart');
}
is_deeply(\@writes, [], 'no fallback to ordinary evaluation');
for my $case ([undef, $no], [{epoch => '124', id => 7}, $yes],
              [{epoch => '123', id => 7}, $no], [{epoch => '123', id => 7}, $yes]) {
    my $replayed;
    ($parent, $replayed) = @$case;
    $receipt->{replayed} = $replayed;
    my $response = request(POST $url, Referer => $url, Content => $form);
    is($response->code, 303, 'redirect to the registered run');
    is($response->header('Location'), "$url/run/456/9", 'new run has its own epoch');
    is_deeply(shift @writes, ['/api/v1/jobsets/Version%25201/ci/restart',
        {force => $no, triggerId => $token, epoch => '123', runId => 7}], 'exact parent and stable request');
    my $cookie = $response->header('Set-Cookie');
    my $page = request(GET "$url/run/456/9", Cookie => $cookie);
    is($page->code, 200, 'the child run remains readable');
    if ($parent && $parent->{epoch} eq '123') {
        like($page->decoded_content, qr{Restart of <a href="\Q$url/run/123/7\E">run 7</a>}, 'confirmed parent is linked');
        like($page->decoded_content, $replayed ? qr/already registered as run 9/ : qr/(?<!already )registered as run 9/,
            'registration confirmed for the exact parent');
        for my $visit (GET("$url/run/456/9", Cookie => $cookie), GET("$url/run/456/9")) {
            my $html = request($visit)->decoded_content;
            like($html, qr{Restart of <a href="\Q$url/run/123/7\E">run 7</a>}, 'durable link on refresh and direct visit');
            unlike($html, qr/registered as run 9/, 'registration confirmation is transient');
        }
    } else {
        unlike($page->decoded_content, qr/registered as run 9/, 'restart confirmation requires the same parent');
        unlike($page->decoded_content, qr{Restart of <a href="\Q$url/run/123/7\E">run 7</a>},
            'the saved confirmation cannot supply the parent link');
        if ($parent) {
            like($page->decoded_content, qr{Restart of <a href="\Q$url/run/124/7\E">run 7</a>},
                'the historical parent from the run remains visible');
        }
    }
}
my $restart = request(POST $url, Referer => $url, Content => $form);
shift @writes;
my $other = request(GET "$url/run/457/9", Cookie => $restart->header('Set-Cookie'));
is($other->code, 200, 'same run number in another epoch remains readable');
unlike($other->decoded_content, qr/registered as run 9/, 'confirmation requires the exact child');
unlike(request(GET "$url/run/123/7")->decoded_content, qr/Restart of/, 'ordinary run has no parent');

# A caller can repeat a committed request before following the first redirect.
my ($trigger) = $html =~ /name="triggerId"\s+value="([0-9a-f-]{36})"/;
ok($trigger, 'ordinary trigger token');
$receipt = {accepted => $yes, durable => $yes, replayed => $yes, runId => 7};
my $session;
for (1 .. 2) {
    my $response = request(POST $url, Referer => $url, ($session ? (Cookie => $session) : ()),
        Content => [triggerId => $trigger]);
    is($response->code, 303, 'replay redirects');
    is($response->header('Location'), $url, 'same jobset');
    is_deeply(shift @writes, ['/api/v1/jobsets/Version%25201/ci/trigger',
        {force => $no, triggerId => $trigger}], 'same trigger bytes');
    $session //= (split /;/, $response->header('Set-Cookie'))[0];
}
ok($session, 'use the same browser session');
my $notice = qr/This request was already registered as run 7\./;
my $page = request(GET $url, Cookie => $session);
is($page->code, 200, 'redirected jobset readable');
like($page->decoded_content, $notice, 'confirmation survives a second replay');
my $refresh = request(GET $url, Cookie => $session);
is($refresh->code, 200, 'refreshed jobset readable');
unlike($refresh->decoded_content, $notice, 'confirmation is shown only once');

$receipt = {code => 'trigger_conflict'};
is(request(POST $url, Referer => $url, Content => $form)->code, 409, 'no alternative');
is(scalar @writes, 1, 'no retries after refusal');
done_testing;
