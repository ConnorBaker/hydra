use strict;
use warnings;
use Hydra::Helper::JobsetGateway;
use HTTP::Response;
use JSON::MaybeXS qw(encode_json);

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

my $exact = {
    project => $key[0], name => $key[1], epoch => '71', id => 9007199254740993,
    selection => { name => ['a.b', 'c/d'], output => 'out' },
    step => { ordinal => 1, subject => '/step.drv' },
};
my $first = { key => $exact, derivationPath => '/step.drv',
    identity => { authority => 'archive', attempt => 'first', stream => '9007199254740993' } };
my $second = { %$first, identity => { %{$first->{identity}}, attempt => 'second' } };
my $ask = sub {
    $client->attempt_log_bindings(@key, '71', '9007199254740993', $exact->{selection}, $exact->{step});
};
my $request = '/api/v2/jobsets/project%20%2B/job%20%231/attempt-logs/71/9007199254740993/'
    . '%7B%22name%22%3A%5B%22a.b%22%2C%22c%2Fd%22%5D%2C%22output%22%3A%22out%22%7D/'
    . '%7B%22ordinal%22%3A1%2C%22subject%22%3A%22%2Fstep.drv%22%7D';

{
    # Inject contradictory replies past the Lean provider checks.
    no warnings 'redefine';
    my ($status, $response);
    local *Hydra::Helper::JobsetGateway::_request = sub {
        my ($self, $method, $path, $body) = @_;
        die "Unexpected attempt request\n" unless $method eq 'GET' && $path eq $request && !defined $body;
        return HTTP::Response->new($status, undef, undef, encode_json($response));
    };
    $status = 200;
    $response = { attemptBindings => { key => $exact, bindings => [$first, $second] } };
    my $bindings = $ask->();
    die "Expected both exact attempt identities\n" unless @$bindings == 2
        && $bindings->[0]{identity}{stream} eq '9007199254740993'
        && $bindings->[1]{identity}{attempt} eq 'second';
    $response->{attemptBindings}{bindings} = [];
    my $empty = $ask->();
    die "Expected empty retained attempt list\n" unless ref($empty) eq 'ARRAY' && !@$empty;

    for my $other ({ %$exact, id => 9007199254740992 }, { %$exact, epoch => '72' },
            { %$exact, selection => { name => ['a', 'b', 'c/d'], output => 'out' } },
            { %$exact, step => { ordinal => 0, subject => '/step.drv' } }) {
        $response = { attemptBindings => { key => $other, bindings => [] } };
        eval { $ask->() };
        die "Accepted crossed empty discovery\n" unless $@ eq "Jobset gateway returned invalid attempt bindings\n";
        $response = { attemptBindings => { key => $exact, bindings => [{ %$first, key => $other }] } };
        eval { $ask->() };
        die "Accepted crossed attempt binding\n" unless $@ eq "Jobset gateway returned invalid attempt bindings\n";
    }
    for my $rows ([$first, $first], [{ %$first, derivationPath => '/other.drv' }],
            [{ %$first, identity => { %{$first->{identity}}, stream => ' ' } }]) {
        $response = { attemptBindings => { key => $exact, bindings => $rows } };
        eval { $ask->() };
        die "Accepted invalid attempt binding\n" unless $@ eq "Jobset gateway returned invalid attempt bindings\n";
    }
    $response->{log} = {};
    eval { $ask->() };
    die "Accepted ambiguous attempt discovery\n" unless $@ eq "Jobset gateway returned an ambiguous reply\n";
    ($status, $response) = (501, { error => 'attempt logs unavailable here', code => 'unsupported_attempt_logs' });
    die "Unsupported discovery returned data\n" if defined $ask->();
    ($status, $response) = (500, { error => 'gateway request failed' });
    eval { $ask->() };
    die "Provider failure appeared as absence\n" unless $@ eq "Jobset gateway returned HTTP 500\n";
}
