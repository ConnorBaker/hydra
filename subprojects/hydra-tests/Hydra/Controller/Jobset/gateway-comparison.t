# HARNESS-NO-PRELOAD
use strict;
use warnings;
use File::Temp qw(tempdir);
use Test::More;
use HTTP::Request::Common qw(GET);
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

my @handles = ({epoch => '10', id => 0}, {epoch => '20', id => 1}, {id => 2});
my $selection = {name => ['a.b'], output => 'out'};
my $missing;
my @reads;
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path) = @_;
    die "Unexpected gateway request" unless $method eq 'GET' && $path =~ s{\A/api/v1/jobsets/p/j/runs}{};
    push @reads, $path;
    my $reply = {project => 'p', name => 'j'};
    if ($path eq '') {
        $reply->{runs} = \@handles;
    } else {
        return HTTP::Response->new(404, '', [], '{"code":"unknown_run"}') if $missing;
        my (undef, $epoch, $id) = split '/', $path;
        $reply->{epoch} = $epoch;
        $reply->{selections} = [$selection];
        $reply->{run} = {
            id => 0 + $id, source => "source<$id>", status => 'running', evaluation => {status => 'succeeded'},
            builds => [{selection => $selection, derivationPath => "/drv<$id>", status => $id ? 'running' : 'failed'}],
        };
    }
    return HTTP::Response->new(200, '', [], encode_json($reply));
};

sub get_page {
    my ($suffix, $type) = @_;
    return request(GET("http://localhost/jobset/p/j/$suffix", Accept => $type // 'text/html'));
}

my $history = get_page('runs')->decoded_content;
like($history, qr/value="10-0"\s+selected/, 'select previous addressable run by default');
unlike($history, qr{<option[^>]*>Run 2</option>}, 'skip an unaddressable run');
my $path = 'runs?base=10-0&target=20-1';
@reads = ();
my $html = get_page($path)->decoded_content;
is_deeply(\@reads, ['', '/10/0', '/20/1'], 'only history and two exact reads');
like($html, qr/source&lt;0&gt;.*source&lt;1&gt;/s, 'both original sources escaped');
like($html, qr/Status changed.*Derivation path changed/s, 'both changes visible');
my @links = $html =~ m{href="[^"]*/jobset/p/j/((?:run|build)/[^"]+)"}g;
is(scalar @links, 4, 'links to both runs and builds');
is(get_page($_)->code, 200, "opens $_") for @links;
my $json = get_page($path, 'application/json')->content;
like($json, qr/"id":0\b/, 'response preserves numeric identifiers');
is(decode_json($json)->{rows}->[0]->{target}->{status}, 'running', 'current observation');
is(get_page("$path&base=20-1")->code, 400, 'reject repeated base');
is(get_page('runs?base=10-0&target=10-0')->code, 400, 'choose two distinct runs');
is(get_page('runs?base=20-0&target=20-1')->code, 404, 'reject stale epoch');
$missing = 1;
is(get_page($path)->code, 404, 'lost run cannot become an empty comparison');

done_testing;
