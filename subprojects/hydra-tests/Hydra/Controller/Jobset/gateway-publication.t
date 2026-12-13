use strict;
use warnings;
use JSON::PP;
use Template;
use Hydra::Helper::JobsetGateway;
use Test::More;

my $template = Template->new({
    INCLUDE_PATH => "$ENV{HYDRA_HOME}/root",
    BLOCKS => {'layout.tt' => '[% content %]'},
});

sub render {
    my ($build, $page) = @_;
    my $html;
    $template->process($page // 'jobset-gateway.tt', {
        gatewayBuild => $build,
        gatewayElapsed => \&Hydra::Helper::JobsetGateway::format_elapsed,
        gatewayJobsetName => ['example', 'jobs'],
        gatewayRun => {id => 7},
        c => {uri_for => sub {'/'}},
        gatewayJobName => sub {join '.', @{$_[0]}},
        gatewayJobset => {
            project => 'example', name => 'jobs', source => '/nix/store/source',
            enabled => JSON::PP::false,
            latest => {
                id => 7, source => '/nix/store/source', status => $build->{status},
                evaluation => {status => 'succeeded'}, builds => [$build],
            },
        },
    }, \$html) or die $template->error();
    return $html;
}

my %build = (
    selection => {name => ['ci', 'job'], output => 'out'},
    derivationPath => '/nix/store/job<1>.drv', reportedPath => '/nix/store/reported<1>',
    worker => 'builder-2', status => 'succeeded', outputPath => '/nix/store/fixture-output',
);
my $html = render({%build, publication => {destination => 'cache<2>', retained => JSON::PP::true}});
like($html, qr/succeeded \(recorded\)/, 'recorded build success');
like($html, qr/Realization worker.*builder-2/s, 'producing worker stays separate');
like($html, qr/Publication destination <strong>cache&lt;2&gt;<\/strong>/, 'destination is labeled and escaped');
like($html, qr/Current retention verified for this read.*<code>\/nix\/store\/fixture-output<\/code>/s,
    'the destination path accompanies verified retention');

$html = render({%build, publication => {
    destination => 'cache<2>', retained => JSON::PP::false, message => 'Current retention is unconfirmed',
}});
like($html, qr/succeeded \(recorded\)/, 'an unconfirmed observation preserves the recorded success');
like($html, qr/Publication destination <strong>cache&lt;2&gt;<\/strong>/, 'the destination stays visible');
like($html, qr/Current retention is unconfirmed/, 'an unconfirmed observation has its own status');
unlike($html, qr/fixture-output|reported|job&lt;1|Current retention verified/, 'an unverified path stays hidden');

$html = render({%build, outputPath => undef, publication => {
    destination => 'cache', retained => JSON::PP::false, message => 'Current retention verified <old>',
}});
like($html, qr/Current retention is unconfirmed.*Gateway message <code>Current retention verified &lt;old&gt;/s,
    'a diagnostic cannot replace the retention status');

$html = render(\%build);
like($html, qr/A recorded path may no longer be available.*does not check your access/s,
    'the page distinguishes result history from access');
like($html, qr/Recorded realization path <code>\/nix\/store\/fixture-output<\/code>/, 'ordinary realization still displays a path');
unlike($html, qr/\(recorded\)|Publication destination/, 'ordinary realization has no publication claim');

unlike($html, qr/reported|job&lt;1/, 'the observed result takes precedence');

$html = render({%build, outputPath => '0'});
like($html, qr/Recorded realization path <code>0<\/code>/, 'a defined result can be false in Perl');

my %scheduled = (%build, outputPath => undef, worker => undef);
$html = render(\%scheduled);
like($html, qr/Evaluator-reported path <code>\/nix\/store\/reported&lt;1&gt;<\/code>/,
    'escape the reported path and identify its origin');
like($html, qr/Current availability and retention are unverified/, 'make the observation limit explicit');
unlike($html, qr/Publication destination|Current retention verified/, 'a reported path is not a publication');

$html = render({%scheduled, reportedPath => undef});
like($html, qr/Derivation <code>\/nix\/store\/job&lt;1&gt;\.drv<\/code>/, 'identify the floating derivation');
unlike($html, qr/reported/, 'no inferred result path');

for my $status (qw(pending failed unconfirmed)) {
    $html = render({%scheduled, status => $status});
    unlike($html, qr/reported/, "no reported result for $status");
    like($html, qr/<dt>Run status<\/dt><dd>\Q$status\E<\/dd>/, "run shows $status");
    like($html, qr/<td>\Q$status\E<\/td>/, "build shows $status");
}

# Legacy observations have no epoch. Their activities remain accessible on
# the jobset itself, with the same distinctions as the linked build page.
for my $page (qw(jobset-gateway.tt jobset-gateway-build.tt)) {
    like(render({%build, activities => undef}, $page), qr/Build step information is unavailable/,
        "$page distinguishes an absent activity trace");
    like(render({%build, activities => []}, $page), qr/No build steps were observed/,
        "$page reports an observed empty trace");
    my $steps = render({%build, activities => [
        {kind => 'copy', subject => 'input<1>', provider => 'cache&2', closed => JSON::PP::true, elapsedMs => 0},
        {kind => 'build', subject => 'job', closed => JSON::PP::false},
    ]}, $page);
    like($steps, qr/copy.*input&lt;1&gt;.*cache&amp;2.*0 ms.*Closed.*Unknown.*Open.*Unknown/s,
        "$page preserves order and zero duration without inferring an outcome");
    unlike($steps, qr{/(?:run|build)/}, "$page invents no link without an epoch");
}

done_testing;
