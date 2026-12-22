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

my @handles = ({epoch => '10', id => 1}, {epoch => '20', id => 2}, (map { +{id => $_, epoch => undef} } 3 .. 32));
my $last = {epoch => '70', id => 37};
my $selection = {name => ['a.b'], output => 'out'};
my $missing;
my $publications;
my @reads;
no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path) = @_;
    die "Unexpected gateway request" unless $method eq 'GET' && $path =~ s{\A/api/v1/jobsets/p/j/runs}{};
    push @reads, $path;
    my $reply = {project => 'p', name => 'j'};
    if ($path eq '/page/32/first') {
        $reply = {%$reply, runs => \@handles, after => 0, through => $last, next => {after => 32, through => $last}};
    } elsif ($path eq '/page/32/32/37/70') {
        $reply = {%$reply, runs => [$last], after => 32, through => $last, next => undef};
    } elsif ($path eq '/page/32/32/37/71' || $path eq '/page/32/18446744073709551615/18446744073709551616/5') {
        return HTTP::Response->new(404, '', [], '{"code":"expired_history"}');
    } else {
        return HTTP::Response->new(404, '', [], '{"code":"unknown_run"}')
            if $missing || $path !~ m{\A/(?:10/0|10/1|20/2|70/37)\z};
        my (undef, $epoch, $id) = split m{/}, $path;
        $reply->{epoch} = $epoch;
        $reply->{selections} = [$selection];
        $reply->{run} = {
            id => 0 + $id, source => "source<$id>", status => 'running', evaluation => {status => 'succeeded'},
            builds => [{selection => $selection, derivationPath => "/drv<$id>", status => $id > 1 ? 'running' : 'failed'}],
        };
    }
    if ($reply->{run} && $reply->{run}{id} == 0) {
        push @{$reply->{selections}}, {name => ['a', 'b'], output => 'out'}, {name => ['a.b'], output => 'dev'};
        $reply->{run}{builds}[0]{status} = 'pending';
        $reply->{run}{builds}[0]{message} = "Awaiting <grant> & worker\nline 2";
    }
    if ($reply->{run} && $reply->{run}{id} == 1) {
        $reply->{run}{message} = 'Waiting <job>';
        $reply->{run}{evaluation}{message} = "source & input\nline 2";
        $reply->{run}{timing} = {startedAtMs => 1000, finishedAtMs => 0, elapsedMs => 99};
        $reply->{run}{evaluationTiming} = {startedAtMs => 1000, finishedAtMs => 1000, elapsedMs => 0};
        $reply->{run}{builds}[0]{timing} = {startedAtMs => 1000, finishedAtMs => 1001, elapsedMs => undef};
    }
    $reply->{run}{evaluation}{message} = '0' if $reply->{run} && $reply->{run}{id} == 37;
    if ($publications && $reply->{run}) {
        my $run = $reply->{run};
        my $nested = {name => ['a', 'b'], output => 'out'};
        push @{$reply->{selections}}, $nested;
        my $build = $run->{builds}[0];
        $build->{status} = 'succeeded';
        $build->{message} = '0' if $run->{id} == 1;
        $build->{publication} = $run->{id} == 1
            ? {destination => 'cache<1>', retained => JSON::MaybeXS::true}
            : {destination => 'cache&2', retained => JSON::MaybeXS::false, message => 'lost <reference>'};
        $build->{outputPath} = '/store/path<1>' if $run->{id} == 1;
        $build->{reportedPath} = '/reported-only';
        unshift @{$run->{builds}}, {selection => $nested, status => 'succeeded', derivationPath => '/other.drv',
            ($run->{id} == 1 ? () : (message => 'other <worker>', publication => {destination => 'nested', retained => JSON::MaybeXS::true},
                                      outputPath => '/store/second'))};
    }
    return HTTP::Response->new(200, '', [], encode_json($reply));
};

sub get_page {
    my ($suffix, $type) = @_;
    return request(GET("http://localhost/jobset/p/j/$suffix", Accept => $type // 'text/html'));
}

my $run = get_page('run/10/0')->decoded_content;
is_deeply(\@reads, ['/10/0'], 'requested outputs and build status share one run observation');
my ($requested) = $run =~ m{<h3>Requested outputs</h3>(.*?)</table>}s;
like($requested, qr{pending\s*<a href="[^"]*/build/10/0/}, 'pending build links to the exact run');
is(scalar(() = $requested =~ /No build reported/g), 2, 'different segments and output names do not inherit pending status');

unlike($run, qr/(?:Run|Evaluator) diagnostic/, 'omit absent diagnostics');
my $diagnostics = qr{Run diagnostic</dt><dd><pre>Waiting &lt;job&gt;</pre>.*?Evaluator diagnostic</dt><dd><pre>source &amp; input\nline 2</pre>}s;
like(get_page('run/10/1')->decoded_content, $diagnostics, 'distinguish run and evaluator diagnostics on the run page');

my $page_json = get_page('runs', 'application/json')->content;
unlike($page_json, qr/"(?:id|after)"\s*:\s*"/, 'row and cursor IDs remain numeric');
my $history = get_page('runs')->decoded_content;
like($history, qr{dropdown-item active"[^>]+/runs">Evaluations</a>}, 'history highlights Evaluations');
like($history, qr/value="10-1"\s+selected/, 'select previous addressable run by default');
unlike($history, qr{<option[^>]*>Run 3</option>}, 'skip an unaddressable run');
like($history, qr{/run/70/37">Latest run 37}, 'latest exact run visible from the first page');
like($history, qr{runs\?cursor=32-37-70">Next page}, 'continue from the last displayed run');
like($history, qr{runs\?cursor=32-37-70&amp;keep=10-1">Keep for comparison}, 'carry the exact first choice');
@reads = ();
my $last_page = get_page('runs?cursor=32-37-70&keep=10-1')->decoded_content;
is_deeply(\@reads, ['/page/32/32/37/70'], 'one bounded read for this page');
like($last_page, qr/value="10-1"\s+selected/, 'earlier choice is the default base');
like($last_page, qr/id="compare-target".*?value="70-37"/s, 'current target selectable');
unlike($last_page, qr{rel="next"}, 'stop at pinned upper bound');
is(get_page('runs?cursor=32-37-71')->code, 404, 'expired upper bound cannot restart history silently');
is(get_page('runs?cursor=37-37-70')->code, 400, 'reject non-progressing cursor');
is(get_page('runs?cursor=32-37-70&cursor=4-37-70')->code, 400, 'reject repeated cursor');
my $large = 'runs?cursor=18446744073709551615-18446744073709551616-5';
is(get_page($large)->code, 404, 'adjacent decimal IDs can advance past the machine word boundary');
is(get_page("runs?cursor=18446744073709551615-20000000000000000000-5&keep=5-18446744073709551616")->code,
    400, 'a later choice cannot round down');
my $path = 'runs?base=10-1&target=70-37';
@reads = ();
my $html = get_page($path)->decoded_content;
is_deeply(\@reads, ['/10/1', '/70/37'], 'only two exact reads across pages');
my ($base, $target) = split /Target &middot;/, $html, 2;
like($base, $diagnostics, 'base retains both escaped, multiline diagnostics');
like($target, qr{Evaluator diagnostic</dt><dd><pre>0</pre>}, 'a zero diagnostic belongs to the target');
unlike($target, qr/Run diagnostic|Waiting/, 'no diagnostic carried between runs');
like($html, qr/source&lt;1&gt;.*source&lt;37&gt;/s, 'both original sources escaped');
like($html, qr{Started 1970-01-01 00:00:01.000 UTC.*?Finished 1970-01-01 00:00:00.000 UTC.*?Elapsed 99 ms}s,
    'elapsed survives a backward clock adjustment');
like($html, qr{Observed evaluation time.*?Elapsed 0 ms.*?Target.*?Observed evaluation time.*?Unavailable}s,
    'zero and absent timing on separate runs');
like($html, qr{Run 1 build.*?Elapsed unavailable}s, 'never derive elapsed from the two wall times');
like($html, qr/Status changed.*Derivation path changed/s, 'both changes visible');
my @links = $html =~ m{href="[^"]*/jobset/p/j/((?:run|build)/[^"]+)"}g;
is(scalar @links, 4, 'links to both runs and builds');
like($html, qr{/job/p/j/WyJhLmIiXQ"}, 'compare by output and open the scoped job');
is(get_page($_)->code, 200, "opens $_") for @links;
is(get_page('runs?base=70-37&target=10-1')->code, 200, 'opposite comparison direction');
like(get_page('runs?base=10-0&target=20-2', 'application/json')->content,
    qr/"id":0\b/, 'exact reads support run zero');
my $json = get_page($path, 'application/json')->content;
unlike($json, qr/Waiting|source & input/, 'HTML diagnostics leave the comparison JSON unchanged');
like($json, qr/"id":1\b/, 'response preserves numeric identifiers');
is(decode_json($json)->{rows}->[0]->{target}->{status}, 'running', 'current observation');
is(get_page("$path&base=20-2")->code, 400, 'reject repeated base');
is(get_page('runs?base=10-0&target=10-0')->code, 400, 'choose two distinct runs');
is(get_page('runs?base=20-0&target=20-2')->code, 404, 'reject stale epoch');

my $pending = 'runs?base=10-0&target=20-2';
@reads = ();
my @pendingCells = get_page($pending)->decoded_content =~ m{<td data-field="(?:Base|Target)">(.*?)</td>}gs;
is_deeply(\@reads, ['/10/0', '/20/2'], 'build diagnostics use only the two original observations');
is(scalar @pendingCells, 6, 'literal job, nested job and another output');
like($pendingCells[0], qr{pending.*Build diagnostic</div><pre>Awaiting &lt;grant&gt; &amp; worker\nline 2</pre>}s,
    'preserve the original pending diagnostic and escape its text');
unlike(join('', @pendingCells[1..5]), qr/Build diagnostic|Awaiting/, 'no transfer across runs, segments or outputs');
unlike(get_page($pending, 'application/json')->content, qr/Awaiting|message/, 'keep diagnostics out of comparison JSON');

$publications = 1;
@reads = ();
my $published = get_page($path)->decoded_content;
is_deeply(\@reads, ['/10/1', '/70/37'], 'publication uses the same two run observations');
my @cells = $published =~ m{<td data-field="(?:Base|Target)">(.*?)</td>}gs;
is(scalar @cells, 4, 'separate literal and nested job names despite reversed build order');
like($cells[0], qr{cache&lt;1&gt;.*Current retention verified for this read.*?/store/path&lt;1&gt;}s,
    'base shows verified publication for the literal name');
like($cells[1], qr{cache&amp;2.*Current retention is unconfirmed.*lost &lt;reference&gt;}s,
    'target preserves an independent retention verdict and diagnostic');
unlike($cells[1], qr{/store/|reported-only|retention verified}, 'no fallback path on an unconfirmed observation');
like($cells[0], qr{Build diagnostic</div><pre>0</pre>}, 'preserve a zero diagnostic beside publication');
unlike($cells[1] . $cells[2], qr/Build diagnostic/, 'absent diagnostics stay absent');
like($cells[3], qr{Build diagnostic</div><pre>other &lt;worker&gt;</pre>}, 'reordered nested build on target only');
like($cells[2], qr/No publication observation/, 'success can lack a publication observation');
like($cells[3], qr{nested.*?/store/second}s, 'nested job has its own publication');
unlike(get_page($path, 'application/json')->content, qr/publication|destination|outputPath/, 'comparison JSON stays unchanged');
$missing = 1;
is(get_page($path)->code, 404, 'lost run cannot become an empty comparison');

done_testing;
