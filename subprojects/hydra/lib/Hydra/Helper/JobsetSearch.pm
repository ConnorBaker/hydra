package Hydra::Helper::JobsetSearch;

use strict;
use warnings;
use feature qw(fc unicode_strings);
use Hydra::Helper::CatalystUtils;

use Hydra::Helper::RequestParams qw(requestParams);
use Types::Standard qw(Str);

sub search {
    my ($c) = @_;
    my $params = requestParams($c, {
        query => Str,
        page => Str,
    }, from => $c->req->query_parameters);
    my $query = $params->{query};
    badRequest($c, 'Enter a single search term.') if !defined $query || !length(trim($query));
    $query = trim($query);
    my $page = $params->{page} // 1;
    badRequest($c, 'Invalid search page.') unless $page =~ /\A[1-9][0-9]{0,8}\z/;
    my $term = fc $query;
    my $matches = sub { defined $_[0] && index(fc($_[0]), $term) >= 0 };

    # One summary read. Do not fetch jobset details or attempt to recover
    # missing activity from earlier runs.
    my $rows = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->list_jobsets });
    # Count against this reply, retaining only the requested page in display order.
    my $limit = 50;
    my $skip = ($page - 1) * $limit;
    my $total = 0;
    my $visible = sub {
        ++$total;
        return $total > $skip && $total <= $skip + $limit;
    };
    my (%seen, @projects, @jobsets, @builds);
    for my $row (@$rows) {
        my $project = $row->{project};
        next if $seen{$project}++ || !$matches->($project);
        push @projects, $project if $visible->();
    }
    for my $row (@$rows) {
        next unless $matches->($row->{name}) && $visible->();
        push @jobsets, { map { $_ => $row->{$_} } qw(project name enabled) };
    }
    for my $row (@$rows) {
        next unless $row->{activity};
        for my $build (@{$row->{activity}{builds}}) {
            my $selection = $build->{selection};
            my $label = Hydra::Controller::Jobset::gatewayJobName($selection->{name});
            next unless $matches->($label) || $matches->($selection->{output}) || $matches->($build->{worker});
            next unless $visible->();
            push @builds, {
                (map { $_ => $row->{$_} } qw(project name runId epoch)),
                worker => $build->{worker}, selection => {name => $selection->{name}, output => $selection->{output}},
            };
        }
    }

    my $results = {
        projects => \@projects, jobsets => \@jobsets, builds => \@builds,
        total => $total, page => 0 + $page, pageSize => $limit,
    };
    $c->stash->{template} = 'jobset-gateway-search.tt';
    $c->stash->{gatewayJobName} = \&Hydra::Controller::Jobset::gatewayJobName;
    $c->stash->{gatewayQuery} = $query;
    $c->stash->{resource} = $results;
}

1;
