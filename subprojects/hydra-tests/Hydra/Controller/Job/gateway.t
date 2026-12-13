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

my $job = ['a.b'];
my $path = '/job/p/j/' . encode_base64url(encode_json($job));
my $through = {id => 41, epoch => '32'};
my $observation = {
    status => 'running', evaluation => 'succeeded', builds => [{output => 'dev', status => 'running'}],
};
my ($expired, @reads);
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $url) = @_;
    push @reads, "$method $url";
    my $first = $url =~ m{/first\z};
    return HTTP::Response->new(404, '', [], '{"code":"expired_history"}') if $expired;
    my @runs = $first ? (map { +{id => $_, epoch => $_ == 1 ? undef : '32'} } 1..32) : ($through);
    my @rows = map { +{handle => $_, outputs => [], observation => undef} } @runs;
    $rows[0]->{outputs} = ['out'];
    $rows[-1]->{outputs} = ['dev', 'out'];
    $rows[-1]->{observation} = $observation;
    return HTTP::Response->new(200, '', [], encode_json({
        job => $job, configured => ['out', '<new>'], rows => \@rows,
        history => {project => 'p', name => 'j', runs => \@runs, after => $first ? 0 : 32,
                    through => $through, next => $first ? {after => 32, through => $through} : undef},
    }));
};

sub page {
    my ($suffix, $type) = @_;
    return request(GET("http://localhost$suffix", Accept => $type // 'text/html'));
}

{
    local $observation->{builds}[0]{timing} = {startedAtMs => 0, finishedAtMs => 9, elapsedMs => 9};
    local $observation->{evaluationTiming} = {startedAtMs => 0, finishedAtMs => 4, elapsedMs => 4};
    my $timed = page($path)->decoded_content;
    like($timed, qr{Elapsed 4 ms.*?dev.*?Elapsed 9 ms.*?No build reported}s, 'separate evaluation and output timing');
    is(scalar(() = $timed =~ /Elapsed 9 ms/g), 1, 'timing belongs only to the reported output');
    @reads = ();
}
my $html = page($path)->decoded_content;
is_deeply(\@reads, ['GET /api/v1/jobsets/p/j/jobs/%5B%22a.b%22%5D/page/32/first'], 'one exact read');
like($html, qr/&lt;new&gt;/, 'escaped current selection');
like($html, qr/Not selected/, 'no matching output on a past run');
like($html, qr/Build status unavailable/, 'registration without activity');
like($html, qr/No build reported/, 'selected without a reported build');
unlike($html, qr{/jobset/p/j/run/32/1"}, 'no link for an unaddressable run');
my $token = encode_base64url(encode_json([$job, 'dev']));
my @builds = $html =~ m{href="[^"]*/jobset/p/j/build/([^"]+)"}g;
is_deeply(\@builds, ["32/32/$token"], 'one scoped link for the reported output');
my $next = "$path?cursor=32-41-32";
like($html, qr/\Q$next\E/, 'continues under the original job');
@reads = ();
my $json = page($next, 'application/json')->content;
is_deeply(\@reads, ['GET /api/v1/jobsets/p/j/jobs/%5B%22a.b%22%5D/page/32/32/41/32'], 'one pinned continuation');
like($json, qr/"id":41\b/, 'numeric run ID');
is(page('/job/p/j/' . encode_base64url(encode_json(['a','b'])))->code, 502, 'different segments with same dotted spelling');
$expired = 1;
is(page($next)->code, 404, 'expired history');
@reads = ();
for my $alias ('[]', '[0]', '[""]', '[ "a.b" ]', '[123456789012345678901234567890]') {
    is(page('/job/p/j/' . encode_base64url($alias))->code, 404, 'reject invalid job token');
}
is(page("$path/latest")->code, 404, 'no legacy child actions');
is(page("$next&cursor=32-41-32")->code, 400, 'ambiguous cursor');
is(request(POST "http://localhost$path", Referer => 'http://localhost/')->code, 405, 'read-only');
is_deeply(\@reads, [], 'no request for invalid links or writes');
done_testing;
