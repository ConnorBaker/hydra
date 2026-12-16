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

my $open = {status => 'running', assigned => undef, request => undef};
my $sel = {name => ['a.b'], output => 'out'};
my $item = {project => 'p', name => '0', attempt => undef, evaluation => $open,
    handle => {id => 1, epoch => '23'}, builds => [{selection => $sel, ordinal => undef, work => $open}]};
my $page = {source => 'direct', scope => '41',
    runs => [map { +{%$item, project => 'other', handle => {id => $_, epoch => '23'}} } reverse 2..33],
    next => {scope => '41', id => 2}};
my @reads;
my $status = 200;
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path) = @_;
    push @reads, "$method $path";
    return HTTP::Response->new($status, '', [], encode_json($page));
};
sub history {
    my ($query, $type) = @_;
    return request(GET("http://localhost/status?history=1$query", Accept => $type // 'text/html'));
}

my $scope = '&view=builds&project=p&jobset=0&state=running';
my $html = history($scope)->decoded_content;
is_deeply(\@reads, ['GET /api/v1/catalog/page/32/first'], 'one page across jobsets');
like($html, qr/No matching work was reported on this page/, 'no claim about other pages');
my ($next) = $html =~ /rel="next" href="([^"]+)"/;
like($next, qr/before=41-2/, 'empty filtered page can continue');
like(history($scope, 'application/json')->content, qr/"id":2\b/, 'cursor ID stays numeric');
$next =~ s/&amp;/&/g;
$page->{runs} = [$item];
$page->{next} = undef;
$html = request(GET($next))->decoded_content;
is($reads[-1], 'GET /api/v1/catalog/page/32/2/41', 'continue with the same scope');
like($html, qr{/jobset/p/0/build/23/1/W1siYS5iIl0sIm91dCJd#tabs-steps}, 'exact steps on an older run');
unlike($html, qr{>Evaluation</td>}, 'builds only');

my $pending = {status => 'pending', assigned => JSON::MaybeXS::true, request => {request => 0, generation => 0}};
$page->{source} = 'scheduled';
$item->{evaluation} = $pending;
$item->{attempt} = 0;
$item->{builds} = [map { +{selection => $sel, ordinal => $_, work => $pending} } 0..1];
$html = history('&view=queue')->decoded_content;
like($html, qr{Attempt 0}, 'preserve attempt zero');
like($html, qr{Ordinal 0.*Ordinal 1}s, 'distinct registrations can select the same output');
like($html, qr{Pending</span>.*Assigned}s, 'assigned work remains pending');
unlike($html, qr{/build/23/1/}, 'no local build links for scheduled work');
is_deeply(decode_json(history('&view=running', 'application/json')->content)->{rows}, [], 'no running claim');

unlike($html, qr/Grant reservation/, 'assignment alone supplies no reservation evidence');
{
    my $grant = {operation => '18446744073709551615', assignment => '18446744073709551616',
                 claimant => '0', held => JSON::MaybeXS::true};
    local $item->{builds}[0]{work} = {%$pending, grant => $grant};
    local $item->{builds}[1]{work} = {status => 'failed', assigned => undef,
        request => {request => 2, generation => 1}, grant => {%$grant, assignment => '0', held => JSON::MaybeXS::false}};
    my $rows = history('&view=builds')->decoded_content;
    like($rows, qr/Ordinal 0.*Assigned.*Grant reservation held.*Claimant 0.*Operation 18446744073709551615.*Assignment 18446744073709551616/s,
        'grant identifiers survive without rounding');
    like($rows, qr/Ordinal 1.*Grant reservation released.*Assignment 0/s, 'retained grant with released reservation');
    unlike(history('&view=queue')->decoded_content, qr/Grant reservation released/, 'terminal grant stays out of queue');
    unlike(history('&view=running')->decoded_content, qr/Grant reservation/, 'assignment does not establish execution');
    my $list = decode_json(history('&view=builds', 'application/json')->content)->{rows};
    is_deeply($list->[0]{grant}, $grant, 'grant belongs to the matching work');
    ok(!exists $list->[0]{proposal}, 'a grant alone supplies no proposal position');
    my $proposal = {position => 2, batch => 'a' x 32};
    local $item->{builds}[0]{work}{proposal} = $proposal;
    local $item->{builds}[1]{work}{proposal} = {%$proposal, position => 1};
    like(history('&view=queue')->decoded_content,
        qr/Position 1 among shown proposals.*Batch <code>a{32}<.*no queue priority or start order/s,
        'hidden terminal work excluded from the position');
    my $json = decode_json(history('&view=builds', 'application/json')->content);
    is_deeply($json->{rows}[0]{proposal}, $proposal, 'proposal attached to matching grant');
    is($json->{rows}[1]{proposal}{position}, 1, 'retain relative order independent of registration order');
    is(decode_json(history('&view=queue&state=pending', 'application/json')->content)->{rows}[-1]{proposal}{position},
        1, 'a filtered JSON read omits hidden positions');
    for my $bad ({position => 0}, {position => 1}, {position => 3}, {batch => "b" x 32}, {position => 1025}, {batch => 'other'}, {hidden => 'private'}) {
        local $item->{builds}[0]{work}{proposal} = {%$proposal, %$bad};
        is(history('&view=queue')->code, 502, 'invalid proposal rejected');
    }
    local $item->{builds}[0]{work} = {%$pending, proposal => $proposal};
    is(history('&view=queue')->code, 502, 'a proposal requires a grant');
}

$page->{source} = 'registry';
$item->{evaluation} = {status => undef, assigned => undef, request => undef};
$item->{builds} = [];
$item->{handle}{epoch} = undef;
$html = history('')->decoded_content;
like($html, qr/Registrations only/, 'missing progress');
unlike($html, qr{/jobset/p/0/run/}, 'no link without epoch');
@reads = ();
for ('&history=1', '&before=0-2', '&before=41-2&before=41-2', '&view=builds&project=..') {
    is(history($_)->code, 400, 'reject malformed or duplicate parameters');
}
is_deeply(\@reads, [], 'invalid requests make no service calls');
$status = 404;
$page = {code => 'expired_catalog'};
like(history('&before=41-2')->decoded_content, qr/expired.*Newest runs/s, 'restart expired history');
$status = 501;
$page = {code => 'unsupported_catalog'};
like(history('')->decoded_content, qr/does not provide run history/, 'unsupported is not an empty result');
done_testing;
