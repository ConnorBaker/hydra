package Hydra::Controller::GatewayParity;

use utf8;
use strict;
use warnings;
use base 'Hydra::Base::Controller::REST';
use Hydra::Helper::CatalystUtils;
use Hydra::Helper::JobsetGateway;
use Hydra::Helper::RequestParams qw(requestParams);
use Types::Standard qw(Str);
use JSON::MaybeXS ();

sub _require_gateway {
    my ($self, $c) = @_;
    notFound($c, 'This page is available only in jobset gateway mode.')
        unless $c->stash->{jobsetGatewayOnly};
    return 1;
}

sub _gw {
    my ($self, $c, $code) = @_;
    return $c->controller('Jobset')->gatewayRequest($c, $code);
}

sub _gw_supported {
    my ($self, $c, $code, $msg) = @_;
    my $res = $self->_gw($c, $code);
    error($c, $msg // 'Operation unsupported by this jobset backend.', 501)
        if ref $res eq 'HASH' && $res->{unsupported};
    return $res;
}

sub _gw_optional_list {
    my ($self, $c, $code) = @_;
    my $res = $self->_gw($c, $code);
    return [] if !defined $res || (ref $res eq 'HASH' && $res->{unsupported});
    return $res;
}

sub _render {
    my ($self, $c, $title, $data, $section) = @_;
    $c->stash->{gatewayParityTitle} = $title;
    $c->stash->{gatewayParitySection} = $section // 'generic';
    $c->stash->{gatewayParityJson} = JSON::MaybeXS->new(canonical => 1, pretty => 1)->encode($data);
    $c->stash->{gatewayParityData} = $data;
    $c->stash->{template} = 'jobset-gateway-parity.tt';
    return $self->status_ok($c, entity => $data);
}

sub _control_reply {
    my ($self, $c, $outcome) = @_;
    return error($c, $outcome->{error}, 400) if $outcome->{status} eq 'invalid';
    return notFound($c, $outcome->{error}) if $outcome->{status} eq 'not_found';
    return error($c, $outcome->{error}, 409) if $outcome->{status} eq 'conflict';
    return error($c, $outcome->{error}, 501) if $outcome->{status} eq 'unsupported';
    return $self->status_ok($c, entity => $outcome);
}

sub _decode_selection {
    my ($self, $c, $token) = @_;
    my $parts = $c->controller('Jobset')->gatewayDecodeToken($token);
    notFound($c, 'Invalid selection token.') unless $parts && @$parts == 2;
    my $sel = { name => $parts->[0], output => $parts->[1] };
    notFound($c, 'Invalid selection.') unless Hydra::Helper::JobsetGateway::valid_selection($sel);
    return $sel;
}

sub _decode_json_hash {
    my ($self, $c) = @_;
    my $ct = $c->req->content_type // '';
    badRequest($c, 'Expected an application/json object body.')
        unless $ct =~ m{\Aapplication/json(?:\s*;|\z)}i;
    my $fh = $c->req->body;
    badRequest($c, 'Expected an application/json object body.') unless defined $fh;
    my $raw = do { local $/ = undef; <$fh> };
    my $data = eval { JSON::MaybeXS->new(utf8 => 1)->decode($raw // '') };
    return $data if ref $data eq 'HASH';
    badRequest($c, 'Expected an application/json object body.');
}

sub _valid_homepage {
    my ($hp) = @_;
    return 1 if !defined $hp || !length $hp;
    return !ref $hp && $hp =~ /\Ahttps?:\/\/[^\s"'<>]+\z/;
}

sub _valid_run_query {
    my ($p, $n, $e, $id) = @_;
    return Hydra::Helper::JobsetGateway::valid_route_name($p)
        && Hydra::Helper::JobsetGateway::valid_route_name($n)
        && defined $e && !ref $e && $e =~ /\A[1-9][0-9]{0,39}\z/
        && defined $id && !ref $id && $id =~ /\A(?:0|[1-9][0-9]*)\z/;
}

sub projects :Path('/gateway/projects') :Args(0) :ActionClass('REST::ForBrowsers') { }

sub projects_GET {
    my ($self, $c) = @_;
    $self->_require_gateway($c);
    my $items = $self->_gw_supported($c, sub { $_[0]->list_projects }, 'Projects unavailable.');
    return $self->_render($c, 'Projects', { projects => $items // [] }, 'projects');
}

sub project :Path('/gateway/projects') :Args(1) :ActionClass('REST::ForBrowsers') { }

sub project_GET {
    my ($self, $c, $name) = @_;
    $self->_require_gateway($c);
    my $proj = $self->_gw_supported($c, sub { $_[0]->read_project($name) }, 'Project view unavailable.');
    notFound($c, 'Unknown project.') unless defined $proj;
    my $channels = $self->_gw_optional_list($c, sub { $_[0]->project_channels($name) });
    return $self->_render($c, "Project $name", { project => $proj, channels => $channels }, 'project');
}

sub project_POST {
    my ($self, $c, $name) = @_;
    $self->_require_gateway($c);
    my $body = $self->_decode_json_hash($c);
    if (($body->{action} // '') eq 'delete') {
        return $self->_control_reply($c, $self->_gw($c, sub { $_[0]->delete_project($name) }));
    }
    my $hp = $body->{homepage};
    badRequest($c, 'Homepage must be an http:// or https:// URL.') unless _valid_homepage($hp);
    $hp = undef if defined $hp && !length $hp;
    my $payload = {
        name => $name,
        displayName => $body->{displayName} // $name,
        description => $body->{description} // '',
        homepage => $hp,
        owner => $body->{owner} // '',
        visible => ($body->{visible} // 1) ? JSON::MaybeXS::true : JSON::MaybeXS::false,
        enabled => ($body->{enabled} // 1) ? JSON::MaybeXS::true : JSON::MaybeXS::false,
    };
    return $self->_control_reply($c, $self->_gw($c, sub { $_[0]->upsert_project($payload) }));
}

sub jobset_config :Path('/gateway/jobsets') :Args(3) :ActionClass('REST::ForBrowsers') { }

sub jobset_config_GET {
    my ($self, $c, $project, $name, $leaf) = @_;
    $self->_require_gateway($c);
    notFound($c, 'Unknown parity route.') unless $leaf eq 'config';
    my $cfg = $self->_gw_supported($c, sub { $_[0]->read_jobset_config($project, $name) }, 'Jobset config unavailable.');
    notFound($c, 'Unknown jobset.') unless defined $cfg;
    my $jobs = $self->_gw_optional_list($c, sub { $_[0]->evaluated_jobs($project, $name) });
    my $channels = $self->_gw_optional_list($c, sub { $_[0]->jobset_channels($project, $name) });
    return $self->_render($c, "Jobset config $project/$name", {
        config => $cfg, evaluatedJobs => $jobs, channels => $channels,
    }, 'jobset_config');
}

sub jobset_config_POST {
    my ($self, $c, $project, $name, $leaf) = @_;
    $self->_require_gateway($c);
    notFound($c, 'Unknown parity route.') unless $leaf eq 'config';
    my $body = $self->_decode_json_hash($c);
    my $action = $body->{action} // 'update';
    if ($action eq 'delete') {
        return $self->_control_reply($c, $self->_gw($c, sub { $_[0]->delete_jobset($project, $name) }));
    }
    if ($action eq 'clone') {
        my $target = $body->{targetName} // '';
        badRequest($c, 'Invalid clone target name.')
            unless Hydra::Helper::JobsetGateway::valid_route_name($target) && $target ne $name;
        return $self->_control_reply($c, $self->_gw($c, sub { $_[0]->clone_jobset($project, $name, $target) }));
    }
    my $cfg = { %$body, project => $project, name => $name };
    delete $cfg->{action};
    return $self->_control_reply($c, $self->_gw($c, sub { $_[0]->update_jobset_config($cfg) }));
}

sub job_insights :Path('/gateway/jobsets') :Args(4) :ActionClass('REST::ForBrowsers') { }

sub job_insights_GET {
    my ($self, $c, $project, $name, $mid, $token) = @_;
    $self->_require_gateway($c);
    notFound($c, 'Unknown parity route.') unless $mid eq 'jobs';
    my $job = $c->controller('Jobset')->gatewayDecodeToken($token);
    notFound($c, 'Invalid job token.') unless Hydra::Helper::JobsetGateway::valid_segmented_name($job);
    my $constituents = $self->_gw_supported($c, sub { $_[0]->job_constituents($project, $name, $job) }, 'Constituents unavailable.');
    my $analytics = $self->_gw_supported($c, sub { $_[0]->job_analytics($project, $name, $job) }, 'Analytics unavailable.');
    return $self->_render($c, "Job insights $project/$name", {
        constituents => $constituents, analytics => $analytics,
    }, 'job_insights');
}

sub run_diagnostics :Path('/gateway/runs') :Args(5) :ActionClass('REST::ForBrowsers') { }

sub run_diagnostics_GET {
    my ($self, $c, $project, $name, $epoch, $id, $leaf) = @_;
    $self->_require_gateway($c);
    notFound($c, 'Unknown parity route.') unless $leaf eq 'diagnostics';
    badRequest($c, 'Invalid run reference.') unless _valid_run_query($project, $name, $epoch, $id);
    my $diag = $self->_gw_supported($c, sub { $_[0]->run_diagnostics($project, $name, $epoch, $id) }, 'Diagnostics unavailable.');
    notFound($c, 'Unknown run.') unless defined $diag;
    my @reason_labels = map { ref($_) ? JSON::MaybeXS->new(canonical => 1)->encode($_) : "$_" }
        @{$diag->{pendingReasons} || []};
    return $self->_render($c, "Run diagnostics $project/$name/$epoch/$id", {
        diagnostics => $diag, pendingReasonLabels => \@reason_labels,
    }, 'diagnostics');
}

sub compare_runs :Path('/gateway/compare/runs') :Args(0) :ActionClass('REST::ForBrowsers') { }

sub compare_runs_GET {
    my ($self, $c) = @_;
    $self->_require_gateway($c);
    my $q = requestParams($c, {
        baseProject => Str, baseJobset => Str, baseEpoch => Str, baseId => Str,
        targetProject => Str, targetJobset => Str, targetEpoch => Str, targetId => Str,
    }, from => $c->req->query_parameters);
    badRequest($c, 'Missing or invalid comparison parameters.')
        unless _valid_run_query($q->{baseProject}, $q->{baseJobset}, $q->{baseEpoch}, $q->{baseId})
        && _valid_run_query($q->{targetProject}, $q->{targetJobset}, $q->{targetEpoch}, $q->{targetId});
    my $cmp = $self->_gw_supported($c, sub {
        $_[0]->compare_runs_across(
            $q->{baseProject}, $q->{baseJobset}, $q->{baseEpoch}, $q->{baseId},
            $q->{targetProject}, $q->{targetJobset}, $q->{targetEpoch}, $q->{targetId},
        )
    }, 'Run comparison unavailable.');
    notFound($c, 'One or both runs are unavailable.') unless defined $cmp;
    return $self->_render($c, 'Compare runs', { comparison => $cmp }, 'compare_runs');
}

sub compare_steps :Path('/gateway/compare/steps') :Args(0) :ActionClass('REST::ForBrowsers') { }

sub compare_steps_GET {
    my ($self, $c) = @_;
    $self->_require_gateway($c);
    my $q = requestParams($c, {
        baseProject => Str, baseJobset => Str, baseEpoch => Str, baseId => Str, baseSel => Str,
        targetProject => Str, targetJobset => Str, targetEpoch => Str, targetId => Str, targetSel => Str,
    }, from => $c->req->query_parameters);
    badRequest($c, 'Missing or invalid step comparison parameters.')
        unless _valid_run_query($q->{baseProject}, $q->{baseJobset}, $q->{baseEpoch}, $q->{baseId})
        && _valid_run_query($q->{targetProject}, $q->{targetJobset}, $q->{targetEpoch}, $q->{targetId})
        && defined $q->{baseSel} && defined $q->{targetSel};
    my $bs = $self->_decode_selection($c, $q->{baseSel});
    my $ts = $self->_decode_selection($c, $q->{targetSel});
    my $cmp = $self->_gw_supported($c, sub {
        $_[0]->compare_steps_across(
            $q->{baseProject}, $q->{baseJobset}, $q->{baseEpoch}, $q->{baseId}, $bs,
            $q->{targetProject}, $q->{targetJobset}, $q->{targetEpoch}, $q->{targetId}, $ts,
        )
    }, 'Step comparison unavailable.');
    notFound($c, 'One or both builds are unavailable.') unless defined $cmp;
    return $self->_render($c, 'Compare steps', { stepComparison => $cmp }, 'compare_steps');
}

sub build_parity :Path('/gateway/builds') :Args(5) :ActionClass('REST::ForBrowsers') { }

sub build_parity_GET {
    my ($self, $c, $project, $name, $epoch, $id, $token) = @_;
    $self->_require_gateway($c);
    badRequest($c, 'Invalid build reference.') unless _valid_run_query($project, $name, $epoch, $id);
    my $sel = $self->_decode_selection($c, $token);
    my $steps = $self->_gw_supported($c, sub { $_[0]->step_progress($project, $name, $epoch, $id, $sel) }, 'Step progress unavailable.');
    notFound($c, 'Unknown build.') unless defined $steps;
    my $deps = $self->_gw_supported($c, sub { $_[0]->build_dependencies($project, $name, $epoch, $id, $sel) }, 'Dependencies unavailable.');
    my $repro = $self->_gw_supported($c, sub { $_[0]->build_reproduction($project, $name, $epoch, $id, $sel) }, 'Reproduction unavailable.');
    my $products = $self->_gw_optional_list($c, sub { $_[0]->build_products($project, $name, $epoch, $id, $sel) });
    return $self->_render($c, "Build parity $project/$name/$epoch/$id", {
        stepProgress => $steps, dependencies => $deps,
        reproduction => $repro, products => $products,
    }, 'build');
}

sub build_parity_POST {
    my ($self, $c, $project, $name, $epoch, $id, $token) = @_;
    $self->_require_gateway($c);
    badRequest($c, 'Invalid build reference.') unless _valid_run_query($project, $name, $epoch, $id);
    my $sel = $self->_decode_selection($c, $token);
    my $body = $self->_decode_json_hash($c);
    my $action = $body->{action} // '';
    my $payload;
    if ($action eq 'cancel') {
        $payload = { action => 'cancel' };
    } elsif ($action eq 'restart') {
        $payload = { action => 'restart' };
    } elsif ($action eq 'reprioritize') {
        my $prio = $body->{priority};
        badRequest($c, 'Priority must be an integer.')
            unless defined $prio && !ref $prio && $prio =~ /\A-?(?:0|[1-9][0-9]*)\z/;
        $payload = { action => 'reprioritize', priority => 0 + $prio };
    } else {
        return error($c, 'Invalid build control action.', 400);
    }
    return $self->_control_reply($c, $self->_gw($c, sub {
        $_[0]->control_build($project, $name, $epoch, $id, $sel, $payload)
    }));
}

sub queue :Path('/gateway/queue') :Args(0) :ActionClass('REST::ForBrowsers') { }

sub queue_GET {
    my ($self, $c) = @_;
    $self->_require_gateway($c);
    my $q = $self->_gw_supported($c, sub { $_[0]->global_queue }, 'Queue unavailable.');
    return $self->_render($c, 'Global queue', { globalQueue => $q }, 'queue');
}

sub admin :Path('/gateway/admin') :Args(0) :ActionClass('REST::ForBrowsers') { }

sub admin_GET {
    my ($self, $c) = @_;
    $self->_require_gateway($c);
    my $st = $self->_gw_supported($c, sub { $_[0]->admin_status }, 'Admin unavailable.');
    return $self->_render($c, 'Administration', { admin => $st }, 'admin');
}

sub admin_POST {
    my ($self, $c) = @_;
    $self->_require_gateway($c);
    my $body = $self->_decode_json_hash($c);
    my $action = $body->{action} // '';
    if ($action eq 'pause') {
        return $self->_control_reply($c, $self->_gw($c, sub { $_[0]->set_evaluations_paused($body->{paused} ? 1 : 0) }));
    }
    if ($action eq 'clear_queue') {
        return $self->_control_reply($c, $self->_gw($c, sub { $_[0]->clear_non_current_queue }));
    }
    if ($action eq 'upsert_account') {
        badRequest($c, 'Expected account object.') unless ref $body->{account} eq 'HASH';
        badRequest($c, 'Invalid account username.')
            unless Hydra::Helper::JobsetGateway::valid_route_name($body->{account}{username});
        return $self->_control_reply($c, $self->_gw($c, sub { $_[0]->upsert_account($body->{account}) }));
    }
    if ($action eq 'delete_account') {
        badRequest($c, 'Invalid account username.')
            unless Hydra::Helper::JobsetGateway::valid_route_name($body->{username});
        return $self->_control_reply($c, $self->_gw($c, sub { $_[0]->delete_account($body->{username}) }));
    }
    return error($c, 'Invalid admin action.', 400);
}

1;
