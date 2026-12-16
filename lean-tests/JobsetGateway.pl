use strict;
use warnings;
use Hydra::Helper::JobsetGateway;

my ($origin, $other) = @ARGV;
my $client = Hydra::Helper::JobsetGateway->new($origin);
my @key = ('project +', 'job #1');
my @submission = (@key, 0, ' key ');
my $retry = $client->trigger_jobset(@submission);
die "Expected a registered replay\n"
    unless $retry->{status} eq 'registered' && $retry->{runId} == 7 && $retry->{replayed};
for my $source ('first', 'second') {
    my $row = $client->read_jobset(@key);
    die "Wrong jobset observation\n"
        unless $row->{source} eq $source && $row->{logsEnabled} && $row->{restartEnabled};
}
die "Wrong project returned the original detail\n" if defined $client->read_jobset('other', $key[1]);
my $missing = $client->trigger_jobset('other', $key[1], 0, ' key ');
die "Wrong project returned the original receipt\n" unless $missing->{status} eq 'unknown';

my $redirect = Hydra::Helper::JobsetGateway->new($other);
for my $call (sub { $redirect->read_jobset(@key) }, sub { $redirect->trigger_jobset(@submission) }) {
    eval { $call->() };
    die "Redirect did not stop at 307\n" unless $@ eq "Jobset gateway returned HTTP 307\n";
}
