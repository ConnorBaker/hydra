package Hydra::Helper::JobsetComparison;

use strict;
use warnings;
use Exporter 'import';
use JSON::MaybeXS qw(encode_json);

our @EXPORT_OK = qw(compare_runs);

# JobsetGateway::read_run checks key uniqueness and build membership in
# the original selection. Do not use today's jobset configuration here.
sub _key {
    my ($selection) = @_;
    return encode_json([$selection->{name}, $selection->{output}]);
}

sub _index {
    my ($detail) = @_;
    my %rows = map { _key($_) => { state => 'unreported' } } @{$detail->{selections}};
    for my $build (@{$detail->{run}->{builds}}) {
        $rows{_key($build->{selection})} = {
            state => 'reported',
            status => $build->{status},
            (exists $build->{timing} ? (timing => $build->{timing}) : ()),
            derivationPath => $build->{derivationPath},
        };
    }
    return \%rows;
}

sub _summary {
    my ($detail) = @_;
    my $run = $detail->{run};
    return {
        epoch => $detail->{epoch}, id => $run->{id}, source => $run->{source},
        (map { exists $run->{$_} ? ($_ => $run->{$_}) : () } qw(timing evaluationTiming)),
        status => $run->{status}, evaluationStatus => $run->{evaluation}->{status},
    };
}

sub compare_runs {
    my ($base, $target) = @_;
    die "Expected two retained runs of one jobset\n" unless $base && $target
        && $base->{project} eq $target->{project} && $base->{name} eq $target->{name};

    my ($left, $right) = map { _index($_) } ($base, $target);
    my (%seen, @rows);
    for my $selection (@{$base->{selections}}, @{$target->{selections}}) {
        my $key = _key($selection);
        next if $seen{$key}++;
        my $baseEntry = $left->{$key} // { state => 'not_selected' };
        my $targetEntry = $right->{$key} // { state => 'not_selected' };
        my $row = { selection => $selection, base => $baseEntry, target => $targetEntry };
        if ($baseEntry->{state} eq 'reported' && $targetEntry->{state} eq 'reported') {
            $row->{statusComparison} = $baseEntry->{status} eq $targetEntry->{status} ? 'same' : 'changed';
            if (length $baseEntry->{derivationPath} && length $targetEntry->{derivationPath}) {
                $row->{derivationComparison} =
                    $baseEntry->{derivationPath} eq $targetEntry->{derivationPath} ? 'same' : 'changed';
            }
        }
        push @rows, $row;
    }
    return {
        project => $base->{project}, name => $base->{name},
        base => _summary($base), target => _summary($target),
        sourceComparison => $base->{run}->{source} eq $target->{run}->{source} ? 'same' : 'changed',
        rows => \@rows,
    };
}

1;
