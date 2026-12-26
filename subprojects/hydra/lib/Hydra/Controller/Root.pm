package Hydra::Controller::Root;

use utf8;
use strict;
use warnings;
use base 'Hydra::Base::Controller::ListBuilds';
use Hydra::Helper::Nix;
use Hydra::Helper::CatalystUtils;
use Hydra::Helper::JobsetGateway;
use Hydra::Helper::JobsetSearch;
use Hydra::Helper::OIDC qw(configuredProvider);
use Hydra::Config qw(signinMethods passwordSigninEnabled);
use Hydra::View::TT;
use Nix::Store;
use Nix::StorePath;
use Number::Bytes::Human qw(format_bytes);
use Encode;
use File::Basename;
use JSON::MaybeXS;
use HTML::Entities;
use HTTP::Negotiate ();
use LWP::UserAgent;
use List::Util qw[min max];
use List::SomeUtils qw{any};
use Net::Prometheus;
use Types::Standard qw/StrMatch Str/;
use Hydra::Helper::RequestParams qw(requestParams);
use WWW::Form::UrlEncoded::PP qw();

use constant NARINFO_REGEX => qr{^([a-z0-9]{32})\.narinfo$};
# e.g.: https://hydra.example.com/build-trace-v2/2sxdgnzp1nlxb0kbczsjnjvlpm9zjqvv-foo.drv/out.doi
#
# `build-trace-v2/<drvBaseName>/<outputName>.doi`, per the binary cache
# layout in the Nix manual:
# https://nix.dev/manual/nix/2.35/protocols/binary-cache
# Two path segments, encoding the key: a derivation's store path -- with
# no store directory on it -- and an output name.
#
# The prefix (`build-trace-v2`) is spelled out in the `:Path` below
# rather than kept in a constant: Catalyst does not evaluate `Path`
# attribute values, it takes them literally, so a constant there would
# name the route after itself. `Args` type constraints are different --
# those are eval'd in the controller's package, which is why the regexes
# below can be constants.
use constant BUILD_TRACE_DRV_REGEX => qr{^[a-z0-9]{32}-[^/]+$};
use constant BUILD_TRACE_OUTPUT_REGEX => qr{^([a-zA-Z_][a-zA-Z0-9_.-]*)\.doi$};

# Put this controller at top-level.
__PACKAGE__->config->{namespace} = '';


sub noLoginNeeded {
  my ($c) = @_;

  my $hostname = $c->request->headers->header('X-Forwarded-For') || $c->request->hostname;
  my $readonly_ips = $c->config->{readonly_ips} // "";
  my $whitelisted = any { $_ eq $hostname } split(/,/, $readonly_ips);

  return $whitelisted ||
         $c->request->path eq "api/push-github" ||
         $c->request->path eq "api/push-gitea" ||
         $c->request->path =~ m{^github-(?:redirect|login)$} ||
         $c->request->path =~ m{^oidc-(?:redirect|callback)/} ||
         $c->request->path eq "login" ||
         $c->request->path eq "logo" ||
         $c->request->path =~ /^static\//;
}


sub _constant_time_eq {
    my ($a, $b) = @_;
    return 0 unless defined($a) && defined($b) && length($a) == length($b);
    my $diff = 0;
    for (my $i = 0; $i < length($a); $i++) {
        $diff |= ord(substr($a, $i, 1)) ^ ord(substr($b, $i, 1));
    }
    return $diff == 0;
}

sub checkPostOrigin {
    my ($c) = @_;
    return unless $c->req->method eq 'POST';
    my $referer = $c->req->header('Referer') // $c->req->header('Origin') // '';
    my $base = $c->req->base;
    die unless $base =~ /\/$/;
    error($c, "POST requests should come from ‘$base’.", 403)
        unless substr("$referer/", 0, length $base) eq $base;
}

# Browser bookmarks only. Classic page numbers, filters and JSON replies
# have no equivalent in the latest-run views.
sub _gatewayBookmark {
    my ($c) = @_;
    my $req = $c->req;
    my $action = $c->action->reverse;
    my %views = (queue => 'queue', evals => 'evals', all => 'builds',
                 'project/all' => 'builds', 'jobset/all' => 'builds');
    return undef unless exists $views{$action} || $action eq 'jobset/evals' || $action eq 'queue_summary';
    return undef unless $req->method eq 'GET' || $req->method eq 'HEAD';
    return undef if @{$req->arguments} || length($req->uri->query // '');
    my $format = HTTP::Negotiate::choose([
        ['html', 1, 'text/html'], ['json', 1, 'application/json'], ['json', 1, 'text/x-json'],
    ], $req->headers);
    return undef unless defined $format && $format eq 'html';
    return 1 if $action eq 'queue_summary';

    my @names = @{$req->captures};
    my $uri;
    if ($action eq 'jobset/evals') {
        $uri = $c->controller('Jobset')->gatewayJobsetUrl($c, @names, 'runs');
    } else {
        my %query = (view => $views{$action});
        $query{project} = $names[0] if @names;
        $query{jobset} = $names[1] if @names == 2;
        $uri = $c->uri_for('/status', \%query);
    }
    $c->response->redirect($uri);
    $c->detach;
}
sub begin :Private {
    my ($self, $c, @args) = @_;

    $c->stash->{curUri} = $c->request->uri;
    $c->stash->{version} = $ENV{"HYDRA_RELEASE"} || "<devel>";
    $c->stash->{nixVersion} = $ENV{"NIX_RELEASE"} || "<devel>";
    $c->stash->{nixEvalJobsVersion} = $ENV{"NIX_EVAL_JOBS_RELEASE"} || "<devel>";
    $c->stash->{curTime} = time;
    $c->stash->{flashMsg} = $c->flash->{flashMsg};
    $c->stash->{successMsg} = $c->flash->{successMsg};

    $c->stash->{enableSearch} = $c->config->{search_enable} // "1" ne "0";
    if (Hydra::Helper::JobsetGateway::only($c->config)) {
        $c->stash->{jobsetGatewayOnly} = 1;
        accessDenied($c, 'This Hydra interface does not accept a proxy base.')
            if defined $c->req->header('X-Request-Base');
        my $address = $c->req->address // '';
        my $host = lc($c->req->uri->host // '');
        accessDenied($c, 'This Hydra interface is available only on loopback.')
            unless $address eq '127.0.0.1' || $address eq '::1';
        # An explicitly configured origin permits a local reverse proxy to
        # preserve the browser's Host header. Never infer it from proxy headers.
        my $origin = $ENV{HYDRA_WEB_PUBLIC_ORIGIN};
        accessDenied($c, 'Unexpected jobset web origin.')
            unless defined $origin
                ? $c->req->base->as_string eq "$origin/"
                : ($host eq '127.0.0.1' || $host eq '::1' || $host eq 'localhost');
        $c->response->headers->header('Vary', 'Accept');
        $c->response->headers->header('Cache-Control', 'no-store');
        notFound($c, 'Invalid scope name.')
            if grep { $_ eq '.' || $_ eq '..' || m{/} || !length } @{$c->req->captures};
        return if _gatewayBookmark($c);
        my $path = $c->req->path;
        my $jobset = $path =~ m{\Ajobset/[^/]+/[^/]+\z};
        my $gateway_route = $path =~ m{\Agateway(?:/.*)?\z};
        my $gateway_post = $path =~ m{\Agateway/(?:projects/[^/]+|jobsets/[^/]+/[^/]+/config|builds/[^/]+/[^/]+/[0-9]+/[0-9]+/[^/]+|admin)\z};
        my $attempt = $path =~ m{\Ajobset/[^/]+/[^/]+/build/[0-9]+/[0-9]+/[A-Za-z0-9_-]+/step/[1-9][0-9]*/attempt-(?:log|result)/[0-9a-f]{64}\z};
        notFound($c, 'This page is unavailable in jobset gateway mode.')
            unless $path eq '' || $jobset || $attempt || $gateway_route
            || $path eq 'nix-cache-info' || $path =~ m{\A[0-9abcdfghijklmnpqrsvwxyz]{32}\.narinfo\z}
            || $path =~ m{\Anar/[0-9abcdfghijklmnpqrsvwxyz]{32}-[^/]+\z}
            || $path =~ m{\A(?:search|status|steps|machines|queue-runner-status|project/[^/]+|static/.+)\z}
            || $path =~ m{\Ajob/[^/]+/[^/]+/[A-Za-z0-9_-]+\z}
            || $path =~ m{\Ajobset/[^/]+/[^/]+/(?:runs|run/[0-9]+/[0-9]+)\z}
            || $path =~ m{\Ajobset/[^/]+/[^/]+/build/[0-9]+/[0-9]+/[A-Za-z0-9_-]+(?:/inputs|/log|/step/[1-9][0-9]*(?:/log/[A-Za-z0-9_-]+)?)?\z};
        checkPostOrigin($c);
        if (defined $origin && $gateway_post && $c->req->method eq 'POST') {
            my $expected = $ENV{HYDRA_GATEWAY_ADMIN_TOKEN} // '';
            my $supplied = $c->req->header('X-Hydra-Admin-Token') // '';
            accessDenied($c, 'Gateway administrative mutations require HYDRA_GATEWAY_ADMIN_TOKEN when HYDRA_WEB_PUBLIC_ORIGIN is set.')
                unless length($expected) > 0 && _constant_time_eq($expected, $supplied);
        }
        if (!$jobset && !$gateway_post && $c->req->method ne 'GET' && ($attempt || $c->req->method ne 'HEAD')) {
            $c->response->header('Allow', $attempt ? 'GET' : 'GET, HEAD');
            error($c, 'This page is read-only.', 405);
        }
        return;
    }

    $c->stash->{logo} = defined $c->config->{hydra_logo} ? "/logo" : "";
    $c->stash->{tracker} = defined $c->config->{tracker} ? $c->config->{tracker} : "";
    $c->stash->{localStore} = isLocalStore;
    $c->stash->{logoutToken} = logoutToken($c) if $c->user_exists;

    $c->stash->{isPrivateHydra} = $c->config->{private} // "0" ne "0";

    $c->stash->{signinMethods} = signinMethods($c->config, $c->req->path);
    $c->stash->{signinForm} = passwordSigninEnabled($c->config) ? 1 : 0;

    if ($c->user) {
        if ($c->user->type eq "github") {
            $c->stash->{authMethodName} = "GitHub";
        } elsif ($c->user->type eq "oidc") {
            my $provider = configuredProvider($c, $c->session->{oidc_provider});
            $c->stash->{authMethodName} = ($provider && $provider->{display_name}) // "OIDC";
        }
    }

    if ($c->stash->{isPrivateHydra} && ! noLoginNeeded($c)) {
        requireUser($c);
    }

    if (scalar(@args) == 0 || $args[0] ne "static") {
        $c->stash->{nrRunningBuilds} = dbh($c)->selectrow_array(
            "select count(distinct build) from buildsteps where busy != 0");
        $c->stash->{nrQueuedBuilds} = $c->model('DB::Builds')->search({ finished => 0 })->count();
    }

    # Gather the supported input types.
    $c->stash->{inputTypes} = {
        'string' => 'String value',
        'boolean' => 'Boolean',
        'nix' => 'Nix expression',
        'build' => 'Previous Hydra build',
        'sysbuild' => 'Previous Hydra build (same system)',
        'eval' => 'Previous Hydra evaluation'
    };
    $_->supportedInputTypes($c->stash->{inputTypes}) foreach @{$c->hydra_plugins};

    my $isWebhook = $c->req->path eq "api/push-github" || $c->req->path eq "api/push-gitea";

    # XSRF protection: require POST requests to have the same origin.
    checkPostOrigin($c) unless $isWebhook;

    # Handlers read the result through `requestParams`, which checks it.
    $c->forward('deserialize');

    # Set the Vary header to "Accept" to ensure that browsers don't
    # mix up HTML and JSON responses.
    $c->response->headers->header('Vary', 'Accept');
}


sub deserialize :ActionClass('Deserialize') { }


sub index :Path :Args(0) {
    my ($self, $c) = @_;
    if ($c->stash->{jobsetGatewayOnly}) {
        my $jobsets = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->list_jobsets });
        $c->stash->{template} = 'jobset-gateway-index.tt';
        my %projects;
        push @{$projects{$_->{project}}}, $_ for @$jobsets;
        $c->stash->{gatewayProjects} = [
            map { +{ name => $_, jobsets => $projects{$_} } } sort keys %projects
        ];
        return $self->status_ok($c, entity => { jobsets => $jobsets });
    }
    $c->stash->{template} = 'overview.tt';
    $c->stash->{projects} = [$c->model('DB::Projects')->search({}, {order_by => ['enabled DESC', 'name']})];
    $c->stash->{newsItems} = [$c->model('DB::NewsItems')->search({}, { order_by => ['createtime DESC'], rows => 5 })];
    $self->status_ok($c,
        entity => $c->stash->{projects}
    );
}


sub queue :Local :Args(0) :ActionClass('REST') { }

sub queue_GET {
    my ($self, $c) = @_;
    $c->stash->{template} = 'queue.tt';
    $c->stash->{flashMsg} //= $c->flash->{buildMsg};
    $self->status_ok(
        $c,
        entity => [$c->model('DB::Builds')->search(
            { finished => 0 },
            { order_by => ["globalpriority desc", "id"],
            , columns => [@buildListColumns]
            })]
    );
}


sub queue_summary :Local :Path('queue-summary') :Args(0) {
    my ($self, $c) = @_;
    if ($c->stash->{jobsetGatewayOnly}) {
        my $jobsets = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->list_jobsets });
        my @rows;
        for my $j (@$jobsets) {
            my %row = map { $_ => $j->{$_} } qw(project name enabled epoch runId);
            if (my $activity = $j->{activity}) {
                $row{evaluation} = $activity->{evaluation};
                for my $state (qw(pending running)) {
                    $row{$state} = grep { $_->{status} eq $state } @{$activity->{builds}};
                }
            }
            push @rows, \%row;
        }
        $c->stash->{gatewayQueue} = \@rows;
        $c->stash->{template} = 'jobset-gateway-queue-summary.tt';
        return;
    }
    $c->stash->{template} = 'queue-summary.tt';

    $c->stash->{queued} = dbh($c)->selectall_arrayref(
        "select jobsets.project as project, jobsets.name as jobset, count(*) as queued, min(timestamp) as oldest, max(timestamp) as newest from Builds " .
        "join Jobsets jobsets on jobsets.id = builds.jobset_id " .
        "where finished = 0 group by jobsets.project, jobsets.name order by queued desc",
        { Slice => {} });

    $c->stash->{systems} = dbh($c)->selectall_arrayref(
        "select system, count(*) as c from Builds where finished = 0 group by system order by c desc",
        { Slice => {} });
}


sub status :Local :Args(0) :ActionClass('REST') { }

# The cursor pages registrations across the service. Keep registration order
# and apply view filters only after reading the page, even on a scoped link.
sub _gatewayCatalog {
    my ($self, $c, $params, $states) = @_;
    my ($view, $project, $jobset, $state) = @$params{qw(view project jobset state)};
    for my $name ($project, $jobset) {
        badRequest($c, 'Invalid run history scope.')
            if defined $name && !Hydra::Helper::JobsetGateway::valid_route_name($name);
    }
    my $before = requestParams($c, { before => Str }, from => $c->req->query_parameters)->{before};
    my $cursor;
    if (defined $before) {
        badRequest($c, 'Invalid run history cursor.') unless !ref $before && $before =~ /\A([0-9]+)-([0-9]+)\z/;
        $cursor = { scope => $1, id => $2 };
        badRequest($c, 'Invalid run history cursor.') unless Hydra::Helper::JobsetGateway::valid_catalog_cursor($cursor);
    }
    my $page = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->catalog($cursor) });
    my $stash = $c->stash;
    my %titles = (all => 'Run history', builds => 'Build history', evals => 'Evaluation history',
                  queue => 'Pending and running work', running => 'Running builds');
    $stash->{gatewayTitle} = $titles{$view};
    $stash->{gatewayHistory} = 1;
    $stash->{gatewayRestart} = $c->uri_for('/status', { %$params, history => 1 }) if $cursor;
    if ($page->{code}) {
        $stash->{gatewayCatalogError} = $page->{code};
        return $self->status_ok($c, entity => $page);
    }
    $stash->{gatewaySource} = $page->{source};
    if (my $next = $page->{next}) {
        my $id = $next->{id}; # Preserve numeric ID in JSON.
        $stash->{gatewayOlder} = $c->uri_for('/status', {
            %$params, history => 1, before => "$next->{scope}-$id",
        });
    }
    my @rows;
    my $unknown = 0;
    for my $run (@{$page->{runs}}) {
        next if defined $project && $run->{project} ne $project;
        next if defined $jobset && $run->{name} ne $jobset;
        my @work = $view eq 'evals' ? () : @{$run->{builds}};
        unshift @work, {work => $run->{evaluation}} unless $view eq 'builds' || $view eq 'running';
        for my $entry (@work) {
            my $work = $entry->{work};
            my $key = $work->{status} // 'unavailable';
            $unknown = 1 if $key eq 'unavailable';
            next unless grep { $_ eq $key } @$states;
            next unless $state eq 'all' || $state eq $key;
            push @rows, {
                (map { $_ => $run->{$_} } qw(project name attempt)),
                runId => $run->{handle}{id}, epoch => $run->{handle}{epoch},
                selection => $entry->{selection}, ordinal => $entry->{ordinal},
                %$work, status => $key,
            };
        }
    }
    # The page was ranked before project and status filters. Reveal only
    # relative order among the rows shown together in this view.
    my %shown;
    for my $row (sort { $a->{proposal}{position} <=> $b->{proposal}{position} }
                 grep { defined $_->{proposal} } @rows) {
        my $p = $row->{proposal};
        $row->{proposal} = {batch => $p->{batch}, position => ++$shown{$p->{batch}}};
    }
    $stash->{gatewayFilters} = [
        map { +{ key => $_, url => $c->uri_for('/status', {
            %$params, history => 1, state => $_, (defined $before ? (before => $before) : ()),
        }) } } ('all', @$states)
    ];
    $stash->{gatewayRows} = \@rows;
    $stash->{gatewayUnknown} = $unknown;
    return $self->status_ok($c, entity => {
        source => $page->{source}, rows => \@rows, next => $page->{next},
        hasUnknownStatus => $unknown ? JSON::MaybeXS::true : JSON::MaybeXS::false,
    });
}


sub _gatewayStatus {
    my ($self, $c) = @_;
    my $query = requestParams($c, {
        view => Str,
        project => Str,
        jobset => Str,
        history => Str,
        before => Str,
        state => Str,
    }, from => $c->req->query_parameters);
    my $view = $query->{view} // 'all';
    my %titles = (all => 'Jobset status', queue => 'Queue', running => 'Running builds',
                  evals => 'Latest evaluations', builds => 'Latest builds');
    badRequest($c, 'Unknown status view.') unless exists $titles{$view};
    my ($project, $jobset) = @$query{qw(project jobset)};
    badRequest($c, 'Choose a project before filtering builds by jobset.')
        if (defined $jobset && !defined $project)
            || (defined $project && $view ne 'builds');

    my $history = $query->{history};
    badRequest($c, 'Invalid run history request.')
        if (defined $history && $history ne '1') || (!$history && defined $query->{before});
    my @states = qw(running pending failed cancelled unconfirmed succeeded);
    push @states, qw(unavailable idle) if !$history && $view eq 'all';
    push @states, qw(unavailable) if $history;
    @states = qw(running pending) if $view eq 'queue';
    @states = qw(running) if $view eq 'running';
    my $state = $query->{state} // 'all';
    badRequest($c, 'Unknown status filter.')
        unless !ref $state && grep { $_ eq $state } ('all', @states);

    my %scopeQuery;
    if (defined $project) {
        $c->stash->{gatewayProjectName} = $scopeQuery{project} = $project;
        if (defined $jobset) {
            $scopeQuery{jobset} = $jobset;
            $c->stash->{gatewayJobsetName} = [$project, $jobset];
        }
    }
    $c->stash->{template} = 'jobset-gateway-status.tt';
    $c->stash->{gatewayJobName} = \&Hydra::Controller::Jobset::gatewayJobName;
    $c->stash->{gatewayView} = $view;
    $c->stash->{gatewayState} = $state;
    my %params = (%scopeQuery, view => $view, state => $state);
    my $alternate = $state eq 'all' || grep { $_ eq $state } qw(running pending failed cancelled succeeded unconfirmed);
    $c->stash->{gatewaySwitch} = $c->uri_for('/status', {
        %params, state => $alternate ? $state : 'all', ($history ? () : (history => 1)),
    });
    return $self->_gatewayCatalog($c, \%params, \@states) if $history;

    my $jobsets = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->list_jobsets });
    if (defined $project) {
        $jobsets = [grep { $_->{project} eq $project && (!defined $jobset || $_->{name} eq $jobset) } @$jobsets];
        notFound($c, 'No such project or jobset.') unless @$jobsets;
    }
    my %groups;
    for my $j (@$jobsets) {
        my %scope = map { $_ => $j->{$_} } qw(project name enabled epoch runId);
        my $activity = $j->{activity};
        if (!$activity) {
            my $key = defined $j->{runId} ? 'unavailable' : 'idle';
            push @{$groups{$key}}, { %scope, status => $key };
            next;
        }
        $scope{runStatus} = $activity->{status};
        my $evaluation = $activity->{evaluation};
        push @{$groups{$evaluation}}, { %scope, status => $evaluation }
            unless $view eq 'builds' || $view eq 'running';
        next if $view eq 'evals';
        for my $build (@{$activity->{builds}}) {
            push @{$groups{$build->{status}}}, {
                %scope, status => $build->{status}, selection => $build->{selection}, worker => $build->{worker},
            };
        }
    }
    my @rows = map { @{$groups{$_} // []} } @states;
    my $visible = $state eq 'all' ? \@rows : $groups{$state} // [];
    my $unavailable = scalar @{$groups{unavailable} // []};
    $c->stash->{gatewayUnavailable} = $unavailable;
    $c->stash->{gatewayHasJobsets} = scalar @$jobsets;
    $c->stash->{gatewayTitle} = $titles{$view};
    $c->stash->{gatewayRows} = $visible;
    $c->stash->{gatewayFilters} = [
        map { +{
            key => $_,
            count => $_ eq 'all' ? scalar @rows : scalar @{$groups{$_} // []},
            url => $c->uri_for('/status', { %scopeQuery, view => $view, state => $_ }),
        } } ('all', @states)
    ];
    return $self->status_ok($c, entity => { rows => $visible, unavailable => $unavailable });
}


sub status_GET {
    my ($self, $c) = @_;
    return $self->_gatewayStatus($c) if $c->stash->{jobsetGatewayOnly};
    $self->status_ok(
        $c,
        entity => [$c->model('DB::Builds')->search(
            { "buildsteps.busy" => { '!=', 0 } },
            { order_by => ["globalpriority DESC", "id"],
              join => "buildsteps",
              columns => [@buildListColumns, 'buildsteps.drvpath', 'buildsteps.type']
            })]
    );
}


sub _gatewayRunner {
    my ($self, $c) = @_;
    my $ops = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->operations });
    my %overview = map { $_ => $ops->{$_} } qw(mode topology evaluationSlots realizationSlots);
    $overview{resources} = $ops->{resources} if exists $ops->{resources};
    my $jobsets = $ops->{jobsets};
    $overview{configured} = scalar @$jobsets;
    $overview{enabled} = 0 + grep { $_->{enabled} } @$jobsets;
    $overview{withoutRun} = 0 + grep { !defined $_->{runId} } @$jobsets;
    my @activity = map { $_->{activity} // () } @$jobsets;
    $overview{observed} = 0 + @activity;
    $overview{unavailable} = @$jobsets - $overview{withoutRun} - @activity;
    my %counts;
    for my $run (@activity) {
        $counts{$run->{evaluation}}{evaluations}++;
        $counts{$_->{status}}{builds}++ for @{$run->{builds}};
    }
    $overview{rows} = [map { +{ status => $_, evaluations => $counts{$_}{evaluations} // 0,
                               builds => $counts{$_}{builds} // 0 } }
                      qw(running pending failed cancelled unconfirmed succeeded)] if @activity;
    $c->stash->{template} = 'jobset-gateway-runner.tt';
    $c->stash->{runner} = \%overview;
    return $self->status_ok($c, entity => \%overview);
}


sub queue_runner_status :Local :Path('queue-runner-status') :Args(0) :ActionClass('REST') { }

sub queue_runner_status_GET {
    my ($self, $c) = @_;

    return $self->_gatewayRunner($c) if $c->stash->{jobsetGatewayOnly};
    my $endpoint = $c->config->{'queue_runner_endpoint'};
    my $status;
    if (!$endpoint) {
        $status = { status => "unknown" };
    } else {
        my $ua = LWP::UserAgent->new();
        my $resp = $ua->get($endpoint . "/status");
        if ($resp->is_success) {
            $status = decode_json($resp->decoded_content);
        } else {
            $status = { status => "unreachable" };
        }
    }
    my $json = JSON->new->pretty()->canonical();

    $c->stash->{template} = 'queue-runner-status.tt';
    $c->stash->{status} = $json->encode($status);
    $self->status_ok($c, entity => $status);
}


# Worker labels belong to build observations. They are not route identifiers.
sub _workerActivity {
    my ($jobsets) = @_;
    my %labels;
    my %missing;
    my $observed = 0;
    my $withoutRun = 0;
    for my $jobset (@$jobsets) {
        ++$withoutRun unless defined $jobset->{runId};
        my $run = $jobset->{activity} // next;
        ++$observed;
        for my $build (@{$run->{builds}}) {
            my $worker = $build->{worker};
            my $counts = defined $worker ? ($labels{$worker} //= {}) : \%missing;
            ++$counts->{$build->{status}};
        }
    }
    my $activity = {observed => $observed, withoutRun => $withoutRun,
                    unavailable => @$jobsets - $withoutRun - $observed};
    if ($observed) {
        my @workers = sort keys %labels;
        push @workers, undef if %missing;
        $activity->{rows} = [map {
            my $worker = $_;
            my $counts = defined $worker ? $labels{$worker} : \%missing;
            +{worker => $worker, map { $_ => $counts->{$_} // 0 } qw(running pending failed cancelled unconfirmed succeeded)}
        } @workers];
    }
    return $activity;
}


sub machines :Local Args(0) {
    my ($self, $c) = @_;
    if ($c->stash->{jobsetGatewayOnly}) {
        my $ops = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->operations });
        my @roles = map {
            my $machine = $_;
            +{ map { $_ => $machine->{$_} } qw(role name systems profiles slots inUse) }
        } @{$ops->{machines}};
        my $result = {mode => $ops->{mode}, topology => $ops->{topology}, machines => \@roles};
        $result->{resources} = $ops->{resources} if exists $ops->{resources};
        $result->{realizationRoutes} = $ops->{realizationRoutes} if exists $ops->{realizationRoutes};
        $result->{realizationLoads} = $ops->{realizationLoads} if defined $ops->{realizationLoads};
        $result->{realizationHolds} = $ops->{realizationHolds} if defined $ops->{realizationHolds};
        $result->{realizationChecks} = $ops->{realizationChecks} if defined $ops->{realizationChecks};
        my @poolBlocks;
        if (defined $ops->{resources}) {
            for my $r (@{$ops->{resources}}) {
                push @poolBlocks, { kind => 'resourceSaturated', name => $r->{name}, capacity => $r->{capacity} }
                    if defined $r->{free} && $r->{free} == 0;
            }
        }
        for my $machine (@roles) {
            push @poolBlocks, { kind => 'machinePoolSaturated', role => $machine->{role},
                                name => $machine->{name}, slots => $machine->{slots} }
                if defined $machine->{slots} && defined $machine->{inUse} && $machine->{inUse} >= $machine->{slots};
        }
        $result->{poolBlockingReasons} = \@poolBlocks if @poolBlocks;
        if (defined $ops->{realizationRoutes}) {
            my @routeBlocks;
            for my $i (0 .. $#{$ops->{realizationRoutes}}) {
                my $claimant = $ops->{realizationRoutes}[$i];
                my @reasons;
                if (defined $ops->{realizationChecks}) {
                    my $resp = $ops->{realizationChecks}[$i]{response};
                    push @reasons, { kind => 'probeUnconfirmed' } if $resp eq 'unconfirmed';
                    push @reasons, { kind => 'probeSkipped' } if $resp eq 'skipped';
                }
                if (defined $ops->{realizationHolds}) {
                    my $held = $ops->{realizationHolds}[$i]{held};
                    push @reasons, { kind => 'holdsActive', held => $held } if $held > 0;
                }
                if (defined $ops->{realizationLoads}) {
                    my $sample = $ops->{realizationLoads}[$i]{sample};
                    push @reasons, { kind => 'loadUnavailable' } if $sample->{status} eq 'unavailable';
                    push @reasons, { kind => 'loadRejected' } if $sample->{status} eq 'rejected';
                    push @reasons, { kind => 'loadStale', lastAtMs => $sample->{lastAtMs} }
                        if $sample->{status} eq 'stale';
                }
                push @routeBlocks, {
                    claimant => $claimant,
                    ready => @reasons ? JSON::MaybeXS::false : JSON::MaybeXS::true,
                    blockingReasons => \@reasons,
                };
            }
            $result->{routeBlockingSummaries} = \@routeBlocks;
        }
        $result->{workerActivity} = _workerActivity($ops->{jobsets});
        my %columns;
        for my $role (@roles) {
            $columns{systems} = 1 if @{$role->{systems}};
            $columns{noFixedProfiles} = 1 if $role->{role} eq 'realization'
                && defined $role->{profiles} && $role->{profiles} == 0;
            $columns{$_} = 1 for grep { defined $role->{$_} } qw(profiles slots inUse);
        }
        $c->stash->{machineColumns} = \%columns;
        $c->stash->{template} = 'jobset-gateway-machines.tt';
        $c->stash->{inventory} = $result;
        return $self->status_ok($c, entity => $result);
    }
    my $machines = getMachines;

    $c->stash->{machines} = $machines;
    $c->stash->{steps} = dbh($c)->selectall_arrayref(
        "select build, stepnr, s.system as system, s.drvpath as drvpath, machine, s.starttime as starttime, jobsets.project as project, jobsets.name as jobset, job, s.busy as busy " .
        "from BuildSteps s " .
        "join Builds b on s.build = b.id " .
        "join Jobsets jobsets on jobsets.id = b.jobset_id " .
        "where busy != 0 order by machine, s.starttime asc",
        { Slice => {} });
    $c->stash->{template} = 'machine-status.tt';
    $c->stash->{human_bytes} = sub {
        my ($bytes) = @_;
        return format_bytes($bytes, si => 1);
    };
    $c->stash->{pretty_load} = sub {
        my ($load) = @_;
        return sprintf('%.2f', $load);
    };
    $c->stash->{pretty_percent} = sub {
        my ($percent) = @_;
        my $ret = sprintf('%.2f', $percent);
        return ('&nbsp;' x (6 - length($ret))) . encode_entities($ret);
    };
    $self->status_ok($c, entity => $c->stash->{machines});
}

sub prometheus :Local Args(0) {
    my ($self, $c) = @_;
    my $machines = getMachines;

    my $client = Net::Prometheus->new;
    my $duration = $client->new_histogram(
        name => "hydra_machine_build_duration",
        help => "How long builds are taking per server. Note: counts are gauges, NOT counters.",
        labels => [ "machine" ],
        buckets => [
            60,
            600,
            1800,
            3600,
            7200,
            21600,
            43200,
            86400,
            172800,
            259200,
            345600,
            518400,
            604800,
            691200
        ]
    );

    my $steps = dbh($c)->selectall_arrayref(
        "select machine, s.starttime as starttime " .
        "from BuildSteps s join Builds b on s.build = b.id " .
        "where busy != 0 order by machine, stepnr",
        { Slice => {} });

    foreach my $step (@$steps) {
        my $name = $step->{machine} ? Hydra::View::TT->stripSSHUser(undef, $step->{machine}) : "";
        $name = "localhost" unless $name;
        $duration->labels($name)->observe(time - $step->{starttime});
    }

    $c->stash->{'plain'} = { data => $client->render };
    $c->forward('Hydra::View::Plain');
}


# Hydra::Base::Controller::ListBuilds needs this.
sub get_builds : Chained('/') PathPart('') CaptureArgs(0) {
    my ($self, $c) = @_;
    $c->stash->{allBuilds} = $c->model('DB::Builds');
    $c->stash->{latestSucceeded} = $c->model('DB')->resultset('LatestSucceeded');
    $c->stash->{channelBaseName} = "everything";
    $c->stash->{total} = $c->model('DB::NrBuilds')->find('finished')->count;
}


sub robots_txt : Path('robots.txt') {
    my ($self, $c) = @_;
    $c->stash->{'plain'} = { data => "User-agent: *\nDisallow: /*\n" };
    $c->forward('Hydra::View::Plain');
}


sub default :Path {
    my ($self, $c) = @_;
    notFound($c, "Page not found.");
}


sub end : ActionClass('RenderView') {
    my ($self, $c) = @_;

    if (defined $c->stash->{json}) {
        if (scalar @{$c->error}) {
            # FIXME: dunno why we need to do decode_utf8 here.
            $c->stash->{json}->{error} = join "\n", map { decode_utf8($_); } @{$c->error};
            $c->clear_errors;
        }
        $c->forward('View::JSON');
    }

    elsif (scalar @{$c->error}) {
        $c->stash->{resource} = { error => join "\n", @{$c->error} };
        if ($c->stash->{lazy}) {
            $c->response->headers->header('X-Hydra-Lazy', 'Yes');
            $c->stash->{template} = 'lazy_error.tt';
        }
        else {
            $c->stash->{template} = 'error.tt';
        }
        $c->stash->{errors} = $c->error;
        $c->response->status(500) if $c->response->status == 200;
        if ($c->response->status >= 300) {
            $c->stash->{httpStatus} =
                $c->response->status . " " . HTTP::Status::status_message($c->response->status);
        }
        $c->clear_errors;
    }

    $c->forward('serialize') if defined $c->stash->{resource};
}


sub serialize : ActionClass('Serialize') { }


sub nar :Local :Args(1) {
    my ($self, $c, $path) = @_;

    die if $path =~ /\//;

    if ($c->stash->{jobsetGatewayOnly}) {
        unless ($path =~ /\A([0-9abcdfghijklmnpqrsvwxyz]{32})-/) {
            notFound($c, 'Invalid store path.');
        }
        my $hash = $1;
        my $info = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->narinfo($hash) });
        error($c, 'Binary cache is unavailable on this gateway backend.', 501)
            if ref $info eq 'HASH' && $info->{unsupported};
        notFound($c, 'Store path not found.') unless defined $info;
        error($c, 'There is no colocated binary cache here.', 501) unless isLocalStore;
        my $cache = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->cache_info });
        error($c, 'Binary cache store directory does not match this host.', 501)
            unless ref $cache eq 'HASH' && !$cache->{unsupported}
            && ($cache->{storeDir} // '') eq machineLocalStore()->storeDir;
        my $base = basename($info->{storePath});
        notFound($c, 'Store path not found.') unless $base eq $path;
        my $store_path = Nix::StorePath->new($path);
        gone($c, "Path $store_path is no longer available.") unless machineLocalStore()->isValidPath($store_path);
        $c->stash->{current_view} = 'NixNAR';
        $c->stash->{storePath} = $store_path;
        return;
    }

    if (!isLocalStore) {
        notFound($c, "There is no binary cache here.");
    }

    else {
        $path = Nix::StorePath->new($path);

        gone($c, "Path " . $path . " is no longer available.") unless machineLocalStore()->isValidPath($path);

        $c->stash->{current_view} = 'NixNAR';
        $c->stash->{storePath} = $path;
    }
}


sub nix_cache_info :Path('nix-cache-info') :Args(0) {
    my ($self, $c) = @_;

    if ($c->stash->{jobsetGatewayOnly}) {
        my $info = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->cache_info });
        notFound($c, 'There is no binary cache here.') unless defined $info && !$info->{unsupported};
        error($c, 'Malformed storeDir from gateway.', 502)
            if !defined $info->{storeDir} || ref $info->{storeDir} || $info->{storeDir} =~ /[\r\n]/;
        $c->response->content_type('text/plain');
        $c->stash->{plain}->{data} =
            'StoreDir: ' . $info->{storeDir} . "\n" .
            'WantMassQuery: ' . ($info->{wantMassQuery} ? '1' : '0') . "\n" .
            'Priority: ' . $info->{priority} . "\n";
        $c->forward('Hydra::View::Plain');
        return;
    }

    if (!isLocalStore) {
        notFound($c, "There is no binary cache here.");
    }

    else {
        $c->response->content_type('text/plain');
        $c->stash->{plain}->{data} =
            "StoreDir: " . machineLocalStore()->storeDir . "\n" .
            "WantMassQuery: 0\n" .
            # Give Hydra binary caches a very low priority (lower than the
            # static binary cache http://nixos.org/binary-cache).
            "Priority: 100\n";
        setCacheHeaders($c, 24 * 60 * 60);
        $c->forward('Hydra::View::Plain');
    }
}


# Which output path a derivation's output resolved to. `BuildStepOutputs`, with
# `BuildSteps.drvPath`, records exactly that. We just need to make sure we
# handle derivation resolution.
#
# TODO this duplicates a very similar SQL query in hydra queue runner:
# `resolve_drv_output_chains` in `crates/db/src/connection.rs` joins the same
# two tables and takes the same resolution hop, spelling it as a `LEFT JOIN`
# on the resolved step and a `COALESCE`. It also admits a Resolved step
# (status 13) as the outer step, where we split the two cases apart; that is
# the difference to reconcile if these are ever merged.
sub lookupBuildTrace {
    my ($c, $drvPath, $outputName) = @_;
    my $storeDir = machineLocalStore()->storeDir;

    my $drvPathInStore = "$storeDir/$drvPath";

    my $output = $c->model('DB::BuildStepOutputs')->search(
        { "me.name" => $outputName
        , "me.path" => { "!=" => undef }
        , "buildstep.status" => 0
        # Either the derivation asked about was built directly, or -- being
        # content-addressed -- it was resolved first and built under the
        # resolved name, which is the step the outputs hang off. The Resolved
        # step records that name, without a store directory.
        , -or =>
            [ "buildstep.drvpath" => $drvPathInStore
            , "buildstep.drvpath" => { -in => \[
                "select ? || '/' || resolveddrvpath from buildsteps"
                . " where drvpath = ? and status = 13",
                $storeDir, $drvPathInStore ] }
            ]
        },
        { join => "buildstep"
        # A derivation may have been built more than once; any successful
        # attempt is as good an answer as another, so take the newest.
        , order_by => { -desc => "buildstep.stoptime" }
        , rows => 1
        })->single;

    return defined $output ? $output->path : undef;
}


sub build_trace :Path('build-trace-v2') :Args(StrMatch[BUILD_TRACE_DRV_REGEX], StrMatch[BUILD_TRACE_OUTPUT_REGEX]) {
    my ($self, $c, $drvPath, $outputFile) = @_;

    if (!isLocalStore) {
        notFound($c, "There is no binary cache here.");
    }

    else {
        my ($outputName) = $outputFile =~ BUILD_TRACE_OUTPUT_REGEX;
        my $outPath = lookupBuildTrace($c, $drvPath, $outputName);

        if (!defined $outPath) {
            $c->response->status(404);
            $c->response->content_type('text/plain');
            $c->stash->{plain}->{data} = "does not exist\n";
            $c->forward('Hydra::View::Plain');
            setCacheHeaders($c, 60 * 60);
            return;
        }

        # A build trace entry, as described in the Nix manual:
        # https://nix.dev/manual/nix/2.35/protocols/json/build-trace-entry
        # Only the value is written, the key being the URL itself.
        #
        # TODO: sign these. `require-sigs` defaults on, so a client rejects an
        # unsigned build trace, which makes this correct but not yet
        # substitutable. See the note on BuildStepOutputs.
        $c->response->content_type('application/json');
        $c->stash->{plain}->{data} = encode_json(
            { outPath => $outPath->to_string, signatures => [] });
        $c->forward('Hydra::View::Plain');
    }
}


sub narinfo :Path :Args(StrMatch[NARINFO_REGEX]) {
    my ($self, $c, $narinfo) = @_;

    if ($c->stash->{jobsetGatewayOnly}) {
        my ($hash) = $narinfo =~ NARINFO_REGEX;
        unless ($hash =~ /\A[0-9abcdfghijklmnpqrsvwxyz]{32}\z/) {
            $c->response->status(404);
            $c->response->content_type('text/plain');
            $c->stash->{plain}->{data} = "does not exist\n";
            $c->forward('Hydra::View::Plain');
            return;
        }
        my $info = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->narinfo($hash) });
        if (ref $info eq 'HASH' && $info->{unsupported}) {
            error($c, 'Binary cache metadata is unavailable on this gateway backend.', 501);
        }
        if (!defined $info) {
            $c->response->status(404);
            $c->response->content_type('text/plain');
            $c->stash->{plain}->{data} = "does not exist\n";
            $c->forward('Hydra::View::Plain');
            return;
        }
        my @refs = @{$info->{references} // []};
        my @fields = ($info->{storePath}, $info->{compression} // 'none', $info->{narHash}, @refs);
        push @fields, $info->{deriver} if defined $info->{deriver};
        for my $val (@fields) {
            error($c, 'Malformed narinfo field from gateway.', 502)
                if !defined $val || ref $val || $val =~ /[\r\n]/;
        }
        my $base = basename($info->{storePath});
        my $refs = join ' ', @refs;
        my $text = 'StorePath: ' . $info->{storePath} . "\n";
        $text .= "URL: nar/$base\n" if isLocalStore;
        $text .=
            'Compression: ' . ($info->{compression} // 'none') . "\n" .
            'NarHash: ' . $info->{narHash} . "\n" .
            'NarSize: ' . ($info->{narSize} // 0) . "\n" .
            "References: $refs\n";
        $text .= 'Deriver: ' . $info->{deriver} . "\n" if defined $info->{deriver};
        $c->response->content_type('text/x-nix-narinfo');
        $c->stash->{plain}->{data} = $text;
        $c->forward('Hydra::View::Plain');
        return;
    }

    if (!isLocalStore) {
        notFound($c, "There is no binary cache here.");
    }

    else {
        my ($hash) = $narinfo =~ NARINFO_REGEX;

        die("Hash length was not 32") if length($hash) != 32;
        my $path = machineLocalStore()->queryPathFromHashPart($hash);

        if (!$path) {
            $c->response->status(404);
            $c->response->content_type('text/plain');
            $c->stash->{plain}->{data} = "does not exist\n";
            $c->forward('Hydra::View::Plain');
            setCacheHeaders($c, 60 * 60);
            return;
        }

        $c->stash->{storePath} = $path;
        $c->forward('Hydra::View::NARInfo');
    }
}


sub logo :Local {
    my ($self, $c) = @_;
    my $path = $c->config->{hydra_logo} // die("Logo not set!");
    $c->serve_static_file($path);
}


sub evals :Local Args(0) {
    my ($self, $c) = @_;

    $c->stash->{template} = 'evals.tt';

    my $page = int(requestParams($c, { page => Str }, from => $c->req->params)->{page} || "1") || 1;

    my $resultsPerPage = 20;

    my $evals = $c->model('DB::JobsetEvals');

    $c->stash->{page} = $page;
    $c->stash->{resultsPerPage} = $resultsPerPage;
    $c->stash->{total} = $evals->search({hasnewbuilds => 1})->count;
    $c->stash->{evals} = getEvals($c, $evals, ($page - 1) * $resultsPerPage, $resultsPerPage);

    $self->status_ok($c, entity => $c->stash->{evals});
}


sub steps :Local Args(0) {
    my ($self, $c) = @_;

    if ($c->stash->{jobsetGatewayOnly}) {
        my $rows = $c->controller('Jobset')->gatewayRequest($c, sub { $_[0]->latest_steps });
        $c->stash->{template} = 'jobset-gateway-latest-steps.tt';
        $c->stash->{gatewayJobName} = \&Hydra::Controller::Jobset::gatewayJobName;
        $c->stash->{gatewaySteps} = $rows;
        return $self->status_ok($c, entity => { steps => $rows });
    }

    $c->stash->{template} = 'steps.tt';

    my $page = int(requestParams($c, { page => Str }, from => $c->req->params)->{page} || "1") || 1;

    my $resultsPerPage = 20;

    $c->stash->{page} = $page;
    $c->stash->{resultsPerPage} = $resultsPerPage;
    $c->stash->{steps} = [ $c->model('DB::BuildSteps')->search(
        { starttime => { '!=', undef },
          stoptime => { '!=', undef }
        },
        { order_by => [ "stoptime desc" ],
          rows => $resultsPerPage,
          offset => ($page - 1) * $resultsPerPage
        }) ];

    $c->stash->{total} = approxTableSize($c, "IndexBuildStepsOnStopTime");
}


sub search :Local Args(0) {
    my ($self, $c) = @_;

    if (not ($c->config->{search_enable} // "1" ne "0")) {
        badRequest($c, "Search is disabled in this Hydra instance");
    }

    return Hydra::Helper::JobsetSearch::search($c) if $c->stash->{jobsetGatewayOnly};
    $c->stash->{template} = 'search.tt';

    my $p = requestParams($c, {
        query => Str,
        limit => Str,
    }, from => $c->request->params);
    my $query = trim $p->{query};

    error($c, "Query is empty.") if $query eq "";
    error($c, "Invalid character in query.")
        unless $query =~ /^[a-zA-Z0-9_\-\/.]+$/;

    my $limit = int(trim ($p->{limit} || "10"));
    $c->stash->{limit} = min(50, max(1, $limit));

    $c->model('DB')->schema->txn_do(sub {
        $c->model('DB')->schema->storage->dbh->do("SET LOCAL statement_timeout = 20000");
        $c->stash->{projects} = [ $c->model('DB::Projects')->search(
            { -and =>
                [ { -or => [ name => { ilike => "%$query%" }, displayName => { ilike => "%$query%" }, description => { ilike => "%$query%" } ] }
                , { hidden => 0 }
                ]
            },
            { order_by => ["name"] } ) ];

        $c->stash->{jobsets} = [ $c->model('DB::Jobsets')->search(
            { -and =>
                [ { -or => [ "me.name" => { ilike => "%$query%" }, "me.description" => { ilike => "%$query%" } ] }
                , { "project.hidden" => 0, "me.hidden" => 0 }
                ]
            },
            { order_by => ["project", "name"], join => ["project"] } ) ];

        $c->stash->{jobs} = [ $c->model('DB::Builds')->search(
            { "job" => { ilike => "%$query%" }
            , "project.hidden" => 0
            , "jobset.hidden" => 0
            , iscurrent => 1
            },
            {
                order_by => ["jobset.project", "jobset.name", "job"],
                join => { "jobset" => "project" },
                rows => $c->stash->{limit} + 1
            } )
        ];

        # Perform build search in separate queries to prevent seq scan on buildoutputs table.
        $c->stash->{builds} = [ $c->model('DB::Builds')->search(
            { "buildoutputs.path" => { ilike => "%$query%" } },
            { order_by => ["id desc"], join => ["buildoutputs"]
            , rows => $c->stash->{limit}
            } ) ];

        $c->stash->{buildsdrv} = [ $c->model('DB::Builds')->search(
            { "drvpath" => { ilike => "%$query%" } },
            { order_by => ["id desc"]
            , rows => $c->stash->{limit}
            } ) ];

        $c->stash->{resource} = { projects => $c->stash->{projects},
                                jobsets  => $c->stash->{jobsets},
                                builds  => $c->stash->{builds},
                                buildsdrv  => $c->stash->{buildsdrv} };
    });
}

sub serveLogFile {
    my ($c, $logPath, $tail) = @_;
    $c->stash->{logPath} = $logPath;
    $c->stash->{tail} = $tail;
    $c->forward('Hydra::View::NixLog');
}

sub log :Local :Args(1) {
    my ($self, $c, $drvPath) = @_;

    # The URL names a store path, which is what the log lookup wants: no
    # store directory involved either way.
    $drvPath = eval { Nix::StorePath->new($drvPath) } // notFound($c, "Not a valid store path.");

    my $tail = requestParams($c, { tail => Str }, from => $c->request->params)->{tail};

    die if defined $tail && $tail !~ /^[0-9]+$/;

    my $logFile = findLog($c, $drvPath);

    if (defined $logFile) {
        serveLogFile($c, $logFile, $tail);
        return;
    }

    my $logPrefix = $c->config->{log_prefix};

    if (defined $logPrefix) {
        $c->res->redirect($logPrefix . "log/"
            . WWW::Form::UrlEncoded::PP::url_encode($drvPath->to_string));
    } else {
        notFound($c, "The build log of $drvPath is not available.");
    }
}

sub runcommandlog :Local :Args(1) {
    my ($self, $c, $uuid) = @_;

    my $tail = requestParams($c, { tail => Str }, from => $c->request->params)->{tail};

    die if defined $tail && $tail !~ /^[0-9]+$/;

    my $runlog = $c->model('DB')->resultset('RunCommandLogs')->find({ uuid => $uuid })
        or notFound($c, "The RunCommand log is not available.");

    my $logFile = constructRunCommandLogPath($runlog);
    if (-f $logFile) {
        serveLogFile($c, $logFile, $tail);
        return;
    } else {
        notFound($c, "The RunCommand log is not available.");
    }
}

1;
