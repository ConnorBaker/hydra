use strict;
use warnings;
use Test::More;
use Hydra::Helper::JobsetComparison qw(compare_runs);
use JSON::MaybeXS qw(encode_json);

my $dotted = {name => ['a.b'], output => 'out'};
my $nested = {name => ['a', 'b'], output => 'out'};
my $dev = {name => ['a', 'b'], output => 'dev'};
my $zero = {name => ['0'], output => 'out'};

sub detail {
    my ($epoch, $id, $selections, @builds) = @_;
    return {
        project => 'p', name => 'j', epoch => $epoch, selections => $selections,
        run => {id => $id, source => "src-$epoch", status => 'running',
            evaluation => {status => 'succeeded'}, builds => \@builds},
    };
}

sub build {
    my ($selection, $status, $drv) = @_;
    return {selection => $selection, status => $status, derivationPath => $drv};
}

my $base = detail('1', 0, [$nested, $dotted, $dev],
    build($dev, 'failed', '/old.drv'), build($dotted, 'succeeded', '/old.drv'),
    build($nested, 'pending', '/unchanged.drv'));
my $target = detail('2', 7, [$dotted, $zero, $nested],
    build($zero, 'running', '/new.drv'), build($dotted, 'unconfirmed', '/new.drv'));
my $comparison = compare_runs($base, $target);
is($comparison->{sourceComparison}, 'changed', 'different source strings');
is($comparison->{base}->{evaluationStatus}, 'succeeded', 'evaluator status');
is($comparison->{base}->{status}, 'running', 'run status is independent');
like(encode_json($comparison->{base}), qr/"id":0\b/, 'zero id stays numeric');

my ($first, $second, $third, $fourth) = @{$comparison->{rows}};
is_deeply([map { $_->{selection} } @{$comparison->{rows}}], [$nested, $dotted, $dev, $zero],
    'union in base then target order preserves segmentation and output');
is($first->{target}->{state}, 'unreported', 'selected but no build report');
ok(!exists $first->{statusComparison}, 'do not infer failure');
is($second->{target}->{status}, 'unconfirmed', 'retain the observed status');
is($second->{statusComparison}, 'changed', 'status differs');
is($second->{derivationComparison}, 'changed', 'derivation path differs');
is($third->{target}->{state}, 'not_selected', 'output only selected on the base');
is($fourth->{base}->{state}, 'not_selected', 'only selected on the target');
is($fourth->{target}->{status}, 'running', 'zero segment survives');

my $empty = detail('3', 8, []);
is_deeply(compare_runs($empty, $empty)->{rows}, [], 'no selections on either side');
is(scalar @{compare_runs($base, $empty)->{rows}}, 3, 'all trailing selections retained');
my $same = detail('1', 9, [$nested, $dotted], build($nested, 'pending', '/unchanged.drv'),
    build($dotted, 'succeeded', ''));
my $rows = compare_runs($base, $same)->{rows};
is($rows->[0]->{statusComparison}, 'same', 'same observed status');
is($rows->[0]->{derivationComparison}, 'same', 'same derivation path');
ok(!exists $rows->[1]->{derivationComparison}, 'missing path has no comparison');
for my $other (undef, {%$target, name => 'other'}, {%$target, project => 'another'}) {
    eval { compare_runs($base, $other) };
    like($@, qr/Expected two retained runs/, 'unavailable or unrelated run cannot supply empty rows');
}

done_testing;
