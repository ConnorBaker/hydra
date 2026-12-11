use strict;
use warnings;
use JSON::PP;
use Template;
use Test::More;

my $template = Template->new({
    INCLUDE_PATH => "$ENV{HYDRA_HOME}/root",
    BLOCKS => {'layout.tt' => '[% content %]'},
});

sub render {
    my ($build) = @_;
    my $html;
    $template->process('jobset-gateway.tt', {
        c => {uri_for => sub {'/'}},
        gatewayJobName => sub {join '.', @{$_[0]}},
        gatewayJobset => {
            project => 'example', name => 'jobs', source => '/nix/store/source',
            enabled => JSON::PP::false,
            latest => {
                id => 7, source => '/nix/store/source', status => 'succeeded',
                evaluation => {status => 'succeeded'}, builds => [$build],
            },
        },
    }, \$html) or die $template->error();
    return $html;
}

my %build = (
    selection => {name => ['ci', 'job'], output => 'out'},
    worker => 'builder-2', status => 'succeeded', outputPath => '/nix/store/fixture-output',
);
my $html = render({%build, publication => {destination => 'cache<2>', retained => JSON::PP::true}});
like($html, qr/succeeded \(recorded\)/, 'recorded build success');
like($html, qr/Realization worker.*builder-2/s, 'producing worker stays separate');
like($html, qr/Publication destination <strong>cache&lt;2&gt;<\/strong>/, 'destination is labeled and escaped');
like($html, qr/Current retention verified.*<code>\/nix\/store\/fixture-output<\/code>/s,
    'the destination path accompanies verified retention');

$html = render({%build, publication => {
    destination => 'cache<2>', retained => JSON::PP::false, message => 'Current retention is unconfirmed',
}});
like($html, qr/succeeded \(recorded\)/, 'an unconfirmed observation preserves the recorded success');
like($html, qr/Publication destination <strong>cache&lt;2&gt;<\/strong>/, 'the destination stays visible');
like($html, qr/Current retention is unconfirmed/, 'an unconfirmed observation has its own status');
unlike($html, qr/fixture-output|Current retention verified/, 'an unverified path stays hidden');

$html = render(\%build);
like($html, qr/<code>\/nix\/store\/fixture-output<\/code>/, 'ordinary realization still displays a path');
unlike($html, qr/\(recorded\)|Publication destination/, 'ordinary realization has no publication claim');

done_testing;
