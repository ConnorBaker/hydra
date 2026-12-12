use strict;
use warnings;
use Sys::Hostname::Long ();
use Test2::V0;

# Install the probe before the plugin imports hostname_long.
my $lookups = 0;
{
    no warnings 'redefine';
    local *Sys::Hostname::Long::hostname_long = sub {
        $lookups++;
        return 'builder.example';
    };
    require Hydra::Plugin::InfluxDBNotification;
}

my $plugin = 'Hydra::Plugin::InfluxDBNotification';
my $disabled = $plugin->new(config => {});
ok(!$disabled->isEnabled, 'disabled without InfluxDB configuration');
$disabled->buildFinished(undef, []);
$plugin->new(config => {influxdb => {db => 'hydra'}})->buildFinished(undef, []);
is($lookups, 0, 'loading and skipping notifications does not resolve the hostname');

for my $time (1, 2) {
    is(
        Hydra::Plugin::InfluxDBNotification::createLine('build', {job => 'a'}, {duration => '3i'}, $time),
        "build,job=a,host=builder.example duration=3i $time",
        'the measurement includes the host tag'
    );
}
is($lookups, 1, 'measurements share one hostname lookup');

done_testing;
