package Hydra::Controller::Jobset;

use utf8;
use strict;
use warnings;
use base 'Hydra::Base::Controller::ListBuilds';
use Hydra::Helper::Nix;
use Hydra::Helper::CatalystUtils;
use Hydra::Helper::JobsetGateway;
use Hydra::Helper::JobsetComparison qw(compare_runs);
use Hydra::Helper::RequestParams qw(requestParams Flag Integer matching oneOf positiveInteger record mapOf);
use Types::Standard qw(Str);
use Hydra::Config;
use JSON::MaybeXS ();
use JSON::PP ();
use MIME::Base64 qw(encode_base64url decode_base64url);
use URI::Escape qw(uri_escape_utf8);
use UUID::URandom qw(create_uuid_string);


sub gatewayRequest {
    my ($self, $c, $request) = @_;
    $c->stash->{gatewayTime} = \&Hydra::Helper::JobsetGateway::format_observed_time;
    $c->stash->{gatewayElapsed} = \&Hydra::Helper::JobsetGateway::format_elapsed;
    my $result = eval { $request->(Hydra::Helper::JobsetGateway::for_config($c->config)) };
    if ($@) {
        $c->log->warn("Jobset gateway request failed: $@");
        error($c, "The jobset service could not answer this request.", 502);
    }
    return $result;
}


sub gatewayJobsetUrl {
    my ($self, $c, @name) = @_;
    return $c->uri_for('/jobset', map { uri_escape_utf8($_) } @name);
}


sub gatewayJobName {
    my ($segments) = @_;
    my $json = JSON::MaybeXS->new(allow_nonref => 1);
    return join '.', map { /\A[A-Za-z_][A-Za-z0-9_'-]*\z/ ? $_ : $json->encode($_) } @$segments;
}


sub jobsetChain :Chained('/') :PathPart('jobset') :CaptureArgs(2) {
    my ($self, $c, $projectName, $jobsetName) = @_;

    my $detail = $c->action->name =~ /\Agateway_(?:runs?|build|inputs|step|log|step_log|attempt_log|attempt_result)\z/;
    if ($c->stash->{jobsetGatewayOnly}) {
        notFound($c, "This jobset page is unavailable.") unless $detail || $c->action->name eq 'jobset';
        my $method = $c->request->method;
        if ($method ne 'GET' && $method ne 'HEAD' && ($detail || $method ne 'POST')) {
            $c->response->header('Allow', $detail ? 'GET, HEAD' : 'GET, HEAD, POST');
            error($c, "This method is unavailable for the jobset.", 405);
        }
        $c->stash->{gatewayJobsetName} = [$projectName, $jobsetName];
        return;
    }

    notFound($c, "This jobset page is unavailable.") if $detail;
    my $project = $c->model('DB::Projects')->find($projectName);

    notFound($c, "Project ‘$projectName’ doesn't exist.") if !$project;

    $c->stash->{project} = $project;

    $c->stash->{jobset} = $project->jobsets->find({ name => $jobsetName });

    if (!$c->stash->{jobset} && !($c->action->name eq "jobset" and $c->request->method eq "PUT")) {
        my $rename = $project->jobsetrenames->find({ from_ => $jobsetName });
        notFound($c, "Jobset ‘$jobsetName’ doesn't exist.") unless defined $rename;

        # Return a permanent redirect to the new jobset name.
        my @captures = @{$c->req->captures};
        $captures[1] = $rename->to_;
        $c->res->redirect($c->uri_for($c->action, \@captures, $c->req->params), 301);
        $c->detach;
    }

    $c->stash->{jobsetName} = $jobsetName;
}


sub jobset :Chained('jobsetChain') :PathPart('') :Args(0) :ActionClass('REST::ForBrowsers') { }

# A selection identifies one output of one segmented attribute path. Compare
# the canonical token from the service instead of parsing the rendered label.
sub gatewayToken {
    my ($self, $array) = @_;
    return encode_base64url(JSON::MaybeXS::encode_json($array));
}


sub gatewayDecodeToken {
    my ($self, $token) = @_;
    my $value = eval { JSON::PP->new->utf8->allow_bignum->decode(decode_base64url($token)) };
    return undef unless ref $value eq 'ARRAY' && eval { $self->gatewayToken($value) eq $token };
    return $value;
}


sub _selectionToken {
    my ($selection) = @_;
    return __PACKAGE__->gatewayToken([$selection->{name}, $selection->{output}]);
}


sub gatewayBuildUrl {
    my ($self, $c, $project, $name, $epoch, $id, $selection) = @_;
    return $self->gatewayJobsetUrl($c, $project, $name, 'build', $epoch, $id, _selectionToken($selection));
}


sub gatewayBuildCounts {
    my ($self, $builds) = @_;
    my %counts;
    $counts{$_->{status}}++ for @$builds;
    return \%counts;
}


sub _gatewayView {
    my ($self, $c, $epoch, $run) = @_;
    my $stash = $c->stash;
    my $name = $stash->{gatewayJobsetName};
    $stash->{gatewayJobName} = \&gatewayJobName;
    $stash->{gatewayJobsetUrl} = $self->gatewayJobsetUrl($c, @$name);

    $stash->{gatewayHistoryUrl} = $self->gatewayJobsetUrl($c, @$name, 'runs');
    return unless $run;
    my @handle = ($epoch, $run->{id});
    $stash->{gatewayRun} = $run;
    $stash->{gatewayCounts} = $self->gatewayBuildCounts($run->{builds});
    # Legacy observations without a service epoch have no stable links.
    return unless length $epoch;
    $stash->{gatewayRunUrl} = $self->gatewayJobsetUrl($c, @$name, 'run', @handle);
    my %links;
    for my $build (@{$run->{builds}}) {
        my $token = _selectionToken($build->{selection});
        $links{$token} = $self->gatewayJobsetUrl($c, @$name, 'build', @handle, $token);
    }
    $stash->{gatewayBuildUrl} = sub { $links{_selectionToken($_[0])} };
}


sub _historyHandle {
    my ($c, $value) = @_;
    badRequest($c, 'Choose a run from the evaluation history.')
        unless defined $value && !ref $value && $value =~ /\A([1-9][0-9]{0,39})-(0|[1-9][0-9]*)\z/;
    return { epoch => $1, id => $2 };
}


sub _gatewayCompare {
    my ($self, $c, $query) = @_;
    badRequest($c, 'Choose two runs without a page cursor.')
        if defined $query->{cursor} || defined $query->{keep};
    my @pair = map { _historyHandle($c, $query->{$_}) } qw(base target);
    badRequest($c, 'Choose two different runs.') if $query->{base} eq $query->{target};

    # Membership in the current page says nothing about a choice made on
    # another page. Resolve each exact handle in this jobset independently.
    my $name = $c->stash->{gatewayJobsetName};
    my @details;
    for my $handle (@pair) {
        my $detail = $self->gatewayRequest($c, sub {
            $_[0]->read_run(@$name, @$handle{qw(epoch id)})
        });
        notFound($c, 'A selected run is no longer available.') unless defined $detail;
        push @details, $detail;
    }
    my $comparison = compare_runs(@details);
    $c->stash->{gatewayComparison} = $comparison;
    # Match diagnostics and publications within each historical read.
    # The same path can have different outcomes in the two runs.
    my %runs = (base => $details[0]{run}, target => $details[1]{run});
    for my $side (keys %runs) {
        my $run = $runs{$side};
        $c->stash->{gatewayComparedRuns}{$side} = {
            message => $run->{message}, evaluation => $run->{evaluation},
            builds => {map { _selectionToken($_->{selection}) => $_ } @{$run->{builds}}},
        };
    }
    $c->stash->{gatewaySelectionToken} = \&_selectionToken;
    $c->stash->{template} = 'jobset-gateway-compare.tt';
    return $self->status_ok($c, entity => $comparison);
}


sub gatewayHistoryCursor {
    my ($self, $c, $value) = @_;
    badRequest($c, 'Invalid history page.')
        unless defined $value && !ref $value
            && $value =~ /\A([1-9][0-9]*)-([1-9][0-9]*)-(0|[1-9][0-9]{0,39})\z/;
    my $cursor = { after => $1, through => { id => $2, epoch => $3 || undef } };
    badRequest($c, 'Invalid history page.')
        unless Hydra::Helper::JobsetGateway::compare_ids($cursor->{after}, $cursor->{through}->{id}) < 0;
    return $cursor;
}


sub gatewayHistoryPageUrl {
    my ($self, $url, $cursor, $keep) = @_;
    my $page = $url->clone;
    # Stringify copies so the original cursor stays numeric in JSON.
    my $after = $cursor->{after};
    my ($id, $epoch) = @{$cursor->{through}}{qw(id epoch)};
    # Epoch zero is reserved here for an unaddressable legacy upper bound.
    my $token = join '-', $after, $id, $epoch // '0';
    $page->query_form(cursor => $token, defined $keep ? (keep => $keep) : ());
    return $page;
}


sub gateway_runs :Chained('jobsetChain') :PathPart('runs') :Args(0) {
    my ($self, $c) = @_;
    my $stash = $c->stash;
    my $name = $stash->{gatewayJobsetName};
    my $query = requestParams($c, {
        base => Str,
        target => Str,
        cursor => Str,
        keep => Str,
    }, from => $c->req->query_parameters);
    $self->_gatewayView($c);
    return $self->_gatewayCompare($c, $query) if defined $query->{base} || defined $query->{target};

    my ($cursor, $kept);
    if (defined $query->{cursor}) {
        $cursor = $self->gatewayHistoryCursor($c, $query->{cursor});
        if (defined $query->{keep}) {
            $kept = _historyHandle($c, $query->{keep});
            badRequest($c, 'Choose a run from an earlier page.')
                unless Hydra::Helper::JobsetGateway::compare_ids($kept->{id}, $cursor->{after}) <= 0;
        }
    } elsif (defined $query->{keep}) {
        badRequest($c, 'Choose a run before continuing to the next page.');
    }

    my $history = $self->gatewayRequest($c, sub { $_[0]->read_history_page(@$name, $cursor) });
    notFound($c, "This jobset doesn't exist.") unless defined $history;
    notFound($c, 'This history page has expired. Reopen evaluation history from the jobset.')
        if ($history->{code} // '') eq 'expired_history';

    my $url = $stash->{gatewayHistoryUrl};
    my $next = $history->{next};
    my $through = $history->{through};
    $stash->{gatewayHistoryFirst} = $url if $cursor;
    $stash->{gatewayHistoryNext} = $self->gatewayHistoryPageUrl($url, $next, $query->{keep}) if $next;
    if ($through && defined $through->{epoch}) {
        $stash->{gatewayLatestUrl} = $self->gatewayJobsetUrl($c, @$name, 'run', @$through{qw(epoch id)});
    }
    $stash->{gatewayHistoryThrough} = $through;

    my (@rows, @choices);
    for my $row (@{$history->{runs}}) {
        my ($epoch, $id) = @$row{qw(epoch id)};
        my $entry = { id => $id, epoch => $epoch };
        push @rows, $entry;
        next unless defined $epoch;
        $entry->{url} = $self->gatewayJobsetUrl($c, @$name, 'run', $epoch, $id);
        $entry->{keepUrl} = $self->gatewayHistoryPageUrl($url, $next, "$epoch-$id") if $next;
        push @choices, $entry;
    }
    if ($kept) {
        $stash->{gatewayKept} = $kept;
        $stash->{gatewayClearUrl} = $self->gatewayHistoryPageUrl($url, $cursor);
        unshift @choices, $kept;
    }
    $stash->{gatewayHistoryRows} = \@rows;
    $stash->{gatewayCompareChoices} = [reverse @choices];
    $stash->{template} = 'jobset-gateway-runs.tt';
    $self->status_ok($c, entity => $history);
}


sub _gatewayRun {
    my ($self, $c, $epoch, $id) = @_;
    notFound($c, 'This run is unavailable.')
        unless $epoch =~ /\A[1-9][0-9]{0,39}\z/ && $id =~ /\A(?:0|[1-9][0-9]*)\z/;
    my $name = $c->stash->{gatewayJobsetName};
    my $detail = $self->gatewayRequest($c, sub { $_[0]->read_run(@$name, $epoch, $id) });
    notFound($c, 'This run is unavailable.') unless defined $detail;
    $self->_gatewayView($c, $detail->{epoch}, $detail->{run});
    $c->stash->{gatewaySelections} = $detail->{selections};
    $c->stash->{gatewayLogsEnabled} = $detail->{logsEnabled};
    if (my $parent = $detail->{parent}) {
        $c->stash->{gatewayParent} = {
            id => $parent->{id},
            url => $self->gatewayJobsetUrl($c, @$name, 'run', @$parent{qw(epoch id)}),
        };
    }
    return $detail->{run};
}


# Follow the REST serializer's first supported type and HTML fallback.
sub _gatewayHtmlGet {
    my ($self, $c) = @_;
    return 0 unless $c->req->method eq 'GET';
    my ($type) = grep { $self->{map}{$_} } @{$c->req->accepted_content_types}, $self->{default};
    return $type eq 'text/html';
}


sub _gatewayRestartForm {
    my ($self, $c, $jobset, $parent) = @_;
    return unless $jobset && $jobset->{enabled} && $jobset->{restartEnabled}
        && Hydra::Helper::JobsetGateway::valid_restart_parent($parent);
    $c->stash->{gatewayRestartHandle} = "$parent->{epoch}-$parent->{id}";
    $c->stash->{gatewayRestartId} = create_uuid_string();
}


sub _gatewayHistoricalRestart {
    my ($self, $c, $epoch, $id) = @_;
    return unless $self->_gatewayHtmlGet($c);
    my $parent = {epoch => $epoch, id => $id};
    return unless Hydra::Helper::JobsetGateway::valid_restart_parent($parent);
    # The run supplies the parent. Only the current jobset advertises
    # restart support. Failure of this second read leaves history intact.
    my $stash = $c->stash;
    my $jobset = eval {
        Hydra::Helper::JobsetGateway::for_config($c->config)->read_jobset(@{$stash->{gatewayJobsetName}})
    };
    if ($@) {
        $c->log->warn("Restart capability read failed: $@");
        return;
    }
    return unless $jobset && $jobset->{source} eq $stash->{gatewayRun}{source};
    my ($now, $then) = ($jobset->{selections}, $stash->{gatewaySelections});
    return unless @$now == @$then;
    for my $i (0 .. $#$then) {
        return unless _selectionToken($now->[$i]) eq _selectionToken($then->[$i]);
    }
    $self->_gatewayRestartForm($c, $jobset, $parent);
}


sub gateway_run :Chained('jobsetChain') :PathPart('run') :Args(2) {
    my ($self, $c, $epoch, $id) = @_;
    my $run = $self->_gatewayRun($c, $epoch, $id);
    $self->_gatewayHistoricalRestart($c, $epoch, $id);
    my $restart = $c->flash->{gatewayRestart};
    my $parent = $c->stash->{gatewayParent};
    if ($restart && $parent && $restart->{target} eq $c->stash->{gatewayRunUrl}
        && $parent->{url} eq $restart->{url}) {
        $c->stash->{gatewayRestart} = $restart;
    }
    # Only this page pairs the original selections with builds from the same read.
    my %statuses = map { _selectionToken($_->{selection}) => $_->{status} } @{$run->{builds}};
    $c->stash->{gatewayRunBuildStatus} = sub { $statuses{_selectionToken($_[0])} };
    my $diag = eval {
        Hydra::Helper::JobsetGateway::for_config($c->config)->run_diagnostics(
            @{$c->stash->{gatewayJobsetName}}, $epoch, $id
        )
    };
    if ($diag && !$@) {
        $c->stash->{gatewayRunDiagnostics} = $diag;
        $c->stash->{gatewayPendingReasonLabels} = [
            map { ref($_) ? JSON::MaybeXS->new(canonical => 1)->encode($_) : "$_" }
                @{$diag->{pendingReasons} || []}
        ];
        $c->stash->{gatewayDiagnosticsUrl} = $c->uri_for(
            '/gateway/runs', @{$c->stash->{gatewayJobsetName}}, $epoch, $id, 'diagnostics'
        );
    }
    $c->stash->{template} = 'jobset-gateway-run.tt';
    $self->status_ok($c, entity => $run);
}


sub gateway_build_key :Chained('jobsetChain') :PathPart('build') :CaptureArgs(3) {
    my ($self, $c, $epoch, $id, $token) = @_;
    my $parts = $self->gatewayDecodeToken($token);
    notFound($c, 'Invalid build reference.')
        unless $epoch =~ /\A[1-9][0-9]{0,39}\z/ && $id =~ /\A(?:0|[1-9][0-9]*)\z/
            && $parts && @$parts == 2;
    my $selection = { name => $parts->[0], output => $parts->[1] };
    notFound($c, 'Invalid build selection.') unless Hydra::Helper::JobsetGateway::valid_selection($selection);
    my $stash = $c->stash;
    $stash->{gatewayBuildKey} = [$epoch, $id, $selection];
    $stash->{gatewayBuildLink} = $self->gatewayBuildUrl($c, @{$stash->{gatewayJobsetName}}, $epoch, $id, $selection);
}


sub _gatewayBuild {
    my ($self, $c) = @_;
    my ($epoch, $id, $selection) = @{$c->stash->{gatewayBuildKey}};
    my $run = $self->_gatewayRun($c, $epoch, $id);
    my $token = _selectionToken($selection);
    my ($build) = grep { _selectionToken($_->{selection}) eq $token } @{$run->{builds}};
    notFound($c, 'This build is unavailable.') unless $build;
    $c->stash->{gatewayBuild} = $build;
    return $build;
}


sub _inputsEnabled {
    return ($ENV{HYDRA_JOBSET_BUILD_INPUTS} // '') eq '1';
}


sub _hasResult {
    my ($build) = @_;
    return $build->{status} eq 'succeeded' && defined $build->{outputPath} && $build->{derivationPath} =~ /\S/;
}


sub gateway_inputs :Chained('gateway_build_key') :PathPart('inputs') :Args(0) {
    my ($self, $c) = @_;
    my $missing = 'Declared inputs are unavailable for this build.';
    notFound($c, $missing) unless _inputsEnabled();
    badRequest($c, 'An input link takes no query parameters.') if length($c->req->uri->query // '');
    my $build = $self->_gatewayBuild($c);
    notFound($c, $missing) unless _hasResult($build);
    my $stash = $c->stash;
    my ($epoch, $id) = @{$stash->{gatewayBuildKey}};
    my $reply = $self->gatewayRequest($c, sub {
        $_[0]->read_build_inputs(@{$stash->{gatewayJobsetName}}, $epoch, $id, $build)
    });
    notFound($c, $missing) unless defined $reply;
    $stash->{gatewayInputs} = $reply->{inputs};
    $stash->{template} = 'jobset-gateway-inputs.tt';
    $self->status_ok($c, entity => $reply);
}


sub gateway_build :Chained('gateway_build_key') :PathPart('') :Args(0) {
    my ($self, $c) = @_;
    my $build = $self->_gatewayBuild($c);
    $c->stash->{gatewayInputsEnabled} = _inputsEnabled() && _hasResult($build);
    $c->stash->{template} = 'jobset-gateway-build.tt';
    $self->status_ok($c, entity => $build);
}


sub gateway_step_number :Chained('gateway_build_key') :PathPart('step') :CaptureArgs(1) {
    my ($self, $c, $number) = @_;
    # Display numbers start at one. Check exact integer conversion before indexing.
    notFound($c, 'Invalid step number.')
        unless $number =~ /\A[1-9][0-9]*\z/ && JSON::MaybeXS::encode_json([0 + $number]) eq "[$number]";
    $c->stash->{gatewayStepNumber} = $number;
}


sub _gatewayAttemptBindings {
    my ($self, $c, $step, $number) = @_;
    return unless $step->{kind} eq 'build' && $step->{subject} =~ /\S/ && $self->_gatewayHtmlGet($c);

    $c->stash->{gatewayAttemptLogsEnabled} = _attemptLogsEnabled();
    $c->stash->{gatewayAttemptSelector} = \&Hydra::Helper::JobsetGateway::attempt_selector;
    # A separate archive failure must leave the observed step readable.
    my $stash = $c->stash;
    $stash->{gatewayAttemptBindings} = eval {
        my $gateway = Hydra::Helper::JobsetGateway::for_config($c->config);
        $gateway->attempt_log_bindings(@{$stash->{gatewayJobsetName}}, @{$stash->{gatewayBuildKey}},
            {ordinal => $number - 1, subject => $step->{subject}});
    };
    if ($@) {
        $c->log->warn("Attempt discovery failed: $@");
        $stash->{gatewayAttemptsUnavailable} = 1;
    }
}


sub _gatewayStep {
    my ($self, $c) = @_;
    my $build = $self->_gatewayBuild($c);
    my $number = $c->stash->{gatewayStepNumber};
    notFound($c, 'This step is unavailable.') unless $build->{activities} && $number <= @{$build->{activities}};
    return $build->{activities}->[$number - 1];
}


sub gateway_step :Chained('gateway_step_number') :PathPart('') :Args(0) {
    my ($self, $c) = @_;
    my $step = $self->_gatewayStep($c);
    $self->_gatewayAttemptBindings($c, $step, $c->stash->{gatewayStepNumber});
    $c->stash->{gatewayStep} = $step;
    $c->stash->{template} = 'jobset-gateway-step.tt';
    $self->status_ok($c, entity => $step);
}


sub _attemptLogsEnabled {
    return ($ENV{HYDRA_JOBSET_ATTEMPT_LOGS} // '') eq '1';
}


sub _gatewayAttempt {
    my ($self, $c, $selector, $read) = @_;
    my $missing = 'This archived attempt observation is unavailable.';
    notFound($c, $missing) unless _attemptLogsEnabled() && $selector =~ /\A[0-9a-f]{64}\z/;
    badRequest($c, 'An attempt link takes no query parameters.') if length($c->req->uri->query // '');
    my $step = $self->_gatewayStep($c);
    notFound($c, $missing) unless $step->{kind} eq 'build' && $step->{subject} =~ /\S/;
    my $stash = $c->stash;
    my $reply = $self->gatewayRequest($c, sub {
        $_[0]->$read($selector, @{$stash->{gatewayJobsetName}}, @{$stash->{gatewayBuildKey}},
            {ordinal => $stash->{gatewayStepNumber} - 1, subject => $step->{subject}})
    });
    notFound($c, $missing) unless defined $reply;
    return $reply;
}


sub gateway_attempt_result :Chained('gateway_step_number') :PathPart('attempt-result') :Args(1) {
    my ($self, $c, $selector) = @_;
    my $reply = $self->_gatewayAttempt($c, $selector, \&Hydra::Helper::JobsetGateway::read_attempt_result);
    error($c, 'This archive does not support command results.', 501) if $reply->{unsupported};
    $c->stash->{gatewayAttemptResult} = $reply;
    $c->stash->{template} = 'jobset-gateway-attempt-result.tt';
    $self->status_ok($c, entity => $reply);
}


sub gateway_attempt_log :Chained('gateway_step_number') :PathPart('attempt-log') :Args(1) {
    my ($self, $c, $selector) = @_;
    my $reply = $self->_gatewayAttempt($c, $selector, \&Hydra::Helper::JobsetGateway::read_attempt_log);
    my $stash = $c->stash;
    $stash->{gatewayAttempt} = $reply->{logScope}{attempt};
    $stash->{gatewayLog} = $reply->{log};
    $stash->{template} = 'jobset-gateway-log.tt';
    $self->status_ok($c, entity => $reply);
}


sub gateway_log :Chained('gateway_build_key') :PathPart('log') :Args(0) {
    my ($self, $c) = @_;
    $self->_gatewayLog($c, undef);
}


sub gateway_step_log :Chained('gateway_step_number') :PathPart('log') :Args(1) {
    my ($self, $c, $token) = @_;
    my $expected = $self->gatewayDecodeToken($token);
    notFound($c, 'Invalid step reference.') unless $expected && @$expected == 1;
    # The service checks the expected subject against the recorded build step.
    my $step = {ordinal => $c->stash->{gatewayStepNumber} - 1, subject => $expected->[0]};
    notFound($c, 'Invalid step reference.') unless Hydra::Helper::JobsetGateway::valid_log_step($step);
    $self->_gatewayLog($c, $step);
}


sub _gatewayLog {
    my ($self, $c, $step) = @_;
    badRequest($c, 'A log link takes no query parameters.') if length($c->req->uri->query // '');
    my $stash = $c->stash;
    my $log = $self->gatewayRequest($c, sub {
        $_[0]->read_build_log(@{$stash->{gatewayJobsetName}}, @{$stash->{gatewayBuildKey}}, $step)
    });
    notFound($c, 'No log is available. The recorded build or step may have changed, or log access may be disabled.')
        unless defined $log;
    $stash->{gatewayJobName} = \&gatewayJobName;
    $stash->{gatewayLog} = $log;
    $stash->{template} = 'jobset-gateway-log.tt';
    $self->status_ok($c, entity => $log);
}


sub jobset_GET {
    my ($self, $c) = @_;

    if (my $name = $c->stash->{gatewayJobsetName}) {
        my $jobset = $self->gatewayRequest($c, sub { $_[0]->read_jobset(@$name) });
        notFound($c, "This jobset doesn't exist.") unless defined $jobset;
        $c->stash->{template} = 'jobset-gateway.tt';
        $c->stash->{gatewayJobset} = $jobset;
        $self->_gatewayView($c, $jobset->{epoch}, $jobset->{latest});
        $c->stash->{gatewayTriggerId} = create_uuid_string() if $jobset->{enabled};
        if ($jobset->{epoch} && $jobset->{latest} && $self->_gatewayHtmlGet($c)) {
            $self->_gatewayRestartForm($c, $jobset, {
                epoch => $jobset->{epoch}, id => "$jobset->{latest}{id}",
            });
        }
        return $self->status_ok($c, entity => $jobset);
    }

    $c->stash->{template} = 'jobset.tt';

    $c->stash->{evals} = getEvals($c, scalar $c->stash->{jobset}->jobsetevals, 0, 10);

    $c->stash->{latestEval} = $c->stash->{jobset}->jobsetevals->search({ hasnewbuilds => 1 }, { rows => 1, order_by => ["id desc"] })->single;

    $c->stash->{totalShares} = getTotalShares($c->model('DB')->schema);

    $c->stash->{buildEmailNotification} = buildEmailNotificationEnabled($c->config);

    $self->status_ok($c, entity => $c->stash->{jobset});
}

sub jobset_POST {
    my ($self, $c) = @_;

    my $name = $c->stash->{gatewayJobsetName};
    unless ($name) {
        $c->response->header('Allow', 'GET, HEAD, PUT, DELETE');
        error($c, "This method is unavailable for the jobset.", 405);
    }

    my $body = requestParams($c, {
        triggerId => Str,
        restart => Str,
        restartId => Str,
    }, from => $c->req->body_parameters);
    my $query = requestParams($c, {
        restart => Str,
        restartId => Str,
    }, from => $c->req->query_parameters);
    my $hasQuery = length($c->req->uri->query // '');
    my $triggerId = $body->{triggerId};
    my $parent;
    # Never turn an incomplete restart into an ordinary evaluation.
    if (defined $body->{restart} || defined $body->{restartId}
        || defined $query->{restart} || defined $query->{restartId}) {
        $parent = _historyHandle($c, $body->{restart});
        badRequest($c, 'Use the restart form on the jobset or run page.')
            unless !$hasQuery && !defined $triggerId && defined $body->{restartId}
            && Hydra::Helper::JobsetGateway::valid_restart_parent($parent);
        $triggerId = $body->{restartId};
    }
    badRequest($c, 'This evaluation request has an invalid trigger identity.')
        if defined $triggerId && (ref $triggerId
            || $triggerId !~ /\A[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}\z/i);
    my $outcome = $self->gatewayRequest($c, sub { $_[0]->trigger_jobset(@$name, 0, $triggerId, $parent) });
    notFound($c, "This jobset doesn't exist.") if $outcome->{status} eq 'unknown';
    error($c, 'Evaluation is disabled for this jobset.', 409) if $outcome->{status} eq 'disabled';
    error($c, 'This restart is unavailable. Check the original run and current jobset configuration.', 409)
        if $parent && $outcome->{status} eq 'conflict';
    error($c, 'This trigger identity already belongs to a different evaluation request.', 409)
        if $outcome->{status} eq 'conflict';
    badRequest($c, 'Open the jobset page and submit its evaluation form.') if $outcome->{status} eq 'invalid_id';
    error($c, 'The jobset service has exhausted its run identifiers.', 503) if $outcome->{status} eq 'exhausted';
    my $run = $outcome->{runId};
    if ($parent) {
        my $target = $self->gatewayJobsetUrl($c, @$name, 'run', $outcome->{epoch}, $run);
        $c->flash->{gatewayRestart} = {
            target => "$target", id => $parent->{id}, replayed => $outcome->{replayed} ? 1 : 0,
            url => $self->gatewayJobsetUrl($c, @$name, 'run', @$parent{qw(epoch id)})->as_string,
        };
        return $c->response->redirect($target, 303);
    }
    if ($outcome->{status} eq 'registered') {
        $c->flash->{successMsg} = $outcome->{replayed}
            ? "This request was already registered as run $run."
            : "Evaluation request registered as run $run.";
        # Catalyst expires unchanged flash values when two replays precede the GET.
        $c->keep_flash('successMsg') if $outcome->{replayed};
    } else {
        $c->flash->{successMsg} = $outcome->{reused}
            ? "Request joined run $run."
            : "Evaluation requested as run $run.";
    }
    $c->response->redirect($self->gatewayJobsetUrl($c, @$name), 303);
}

sub jobset_PUT {
    my ($self, $c) = @_;

    requireProjectOwner($c, $c->stash->{project});

    if (length($c->stash->{project}->declfile)) {
        error($c, "can't modify jobset of declarative project", 403);
    }

    if (defined $c->stash->{jobset}) {
        $c->model('DB')->schema->txn_do(sub {
            updateJobset($c, $c->stash->{jobset});
        });

        my $uri = $c->uri_for($self->action_for("jobset"), [$c->stash->{project}->name, $c->stash->{jobset}->name]) . "#tabs-configuration";
        $self->status_ok($c, entity => { redirect => "$uri" });

        $c->flash->{successMsg} = "The jobset configuration has been updated.";
    }

    else {
        my $jobset;
        $c->model('DB')->schema->txn_do(sub {
            # Note: $jobsetName is validated in updateProject, which will
            # abort the transaction if the name isn't valid.
            $jobset = $c->stash->{project}->jobsets->create(
                {name => ".tmp", nixexprinput => "", nixexprpath => "", emailoverride => ""});
            updateJobset($c, $jobset);
        });

        my $uri = $c->uri_for($self->action_for("jobset"), [$c->stash->{project}->name, $jobset->name]);
        $self->status_created($c,
            location => "$uri",
            entity => { name => $jobset->name, uri => "$uri", redirect => "$uri", type => "jobset" });
    }
}

sub jobset_DELETE {
    my ($self, $c) = @_;

    #requireProjectOwner($c, $c->stash->{project});

    requireAdmin($c);

    if (length($c->stash->{project}->declfile)) {
        error($c, "can't modify jobset of declarative project", 403);
    }

    $c->model('DB')->schema->txn_do(sub {
        $c->stash->{jobset}->jobsetevals->delete;
        $c->stash->{jobset}->builds->delete;
        $c->stash->{jobset}->delete;
    });

    my $uri = $c->uri_for($c->controller('Project')->action_for("project"), [$c->stash->{project}->name]);
    $self->status_ok($c, entity => { redirect => "$uri" });

    $c->flash->{successMsg} = "The jobset has been deleted.";
}


sub jobs_tab : Chained('jobsetChain') PathPart('jobs-tab') Args(0) {
    my ($self, $c) = @_;
    $c->stash->{template} = 'jobset-jobs-tab.tt';

    my $p = requestParams($c, {
        filter => Str,
        showInactive => Flag,
    });
    $c->stash->{filter} = $p->{filter} // "";
    my $filter = "%" . $c->stash->{filter} . "%";

    my ($evals, $builds) = searchBuildsAndEvalsForJobset(
        $c->stash->{jobset},
        { job => { ilike => $filter }, ischannel => 0 },
        10000
    );

    if ($p->{showInactive}) {
        $c->stash->{showInactive} = 1;
        foreach my $job ($c->stash->{jobset}->jobs->search({ name => { ilike => $filter } })) {
            next if defined $builds->{$job->name};
            $c->stash->{inactiveJobs}->{$job->name} = $builds->{$job->name} = 1;
        }
    }

    $c->stash->{evals} = $evals;
    my @jobs = sort (keys %$builds);
    $c->stash->{nrJobs} = scalar @jobs;
    splice @jobs, 250 if $c->stash->{filter} eq "";
    $c->stash->{jobs} = [@jobs];
}


sub channels_tab : Chained('jobsetChain') PathPart('channels-tab') Args(0) {
    my ($self, $c) = @_;
    $c->stash->{template} = 'jobset-channels-tab.tt';

    my ($evals, $builds) = searchBuildsAndEvalsForJobset(
        $c->stash->{jobset},
        { ischannel => 1 }
    );

    $c->stash->{evals} = $evals;
    my @channels = sort (keys %$builds);
    $c->stash->{channels} = [@channels];
}


# Hydra::Base::Controller::ListBuilds needs this.
sub get_builds : Chained('jobsetChain') PathPart('') CaptureArgs(0) {
    my ($self, $c) = @_;
    $c->stash->{allBuilds} = $c->stash->{jobset}->builds;
    $c->stash->{latestSucceeded} = $c->model('DB')->resultset('LatestSucceededForJobset')
        ->search({}, {bind => [$c->stash->{jobset}->id]});
    $c->stash->{channelBaseName} =
        $c->stash->{project}->name . "-" . $c->stash->{jobset}->name;
}


sub edit : Chained('jobsetChain') PathPart Args(0) {
    my ($self, $c) = @_;

    requireProjectOwner($c, $c->stash->{project});

    $c->stash->{template} = 'edit-jobset.tt';
    my $cloneJobset = requestParams($c, { cloneJobset => Str })->{cloneJobset};
    $c->stash->{edit} = !defined $cloneJobset;
    $c->stash->{cloneJobset} = defined $cloneJobset;
    $c->stash->{totalShares} = getTotalShares($c->model('DB')->schema);
    $c->stash->{buildEmailNotification} = buildEmailNotificationEnabled($c->config);
}


sub checkInputValue {
    my ($c, $name, $type, $value) = @_;
    $value = trim $value unless $type eq "string";

    error($c, "The value ‘$value’ of input ‘$name’ is not a Boolean (‘true’ or ‘false’).") if
        $type eq "boolean" && !($value eq "true" || $value eq "false");

    error($c, "The value ‘$value’ of input ‘$name’ does not specify a Hydra evaluation.  "
          . "It should be either the number of a specific evaluation, the name of "
          . "a jobset (given as <project>:<jobset>), or the name of a job (<project>:<jobset>:<job>).")
        if $type eq "eval" && $value !~ /^\d+$/
            && $value !~ /^$projectNameRE:$jobsetNameRE$/
            && $value !~ /^$projectNameRE:$jobsetNameRE:$jobNameRE$/;

    return $value;
}


sub knownInputTypes {
    my ($c) = @_;

    my @keys = keys %{$c->stash->{inputTypes}};
    my $types = "";
    my $counter = 0;

    foreach my $key (@keys) {
        $types = $types . "and ‘$key’" if ++$counter == scalar(@keys);
        $types = $types . "‘$key’, " if $counter != scalar(@keys);
    }

    return $types;
}


sub updateJobset {
    my ($c, $jobset) = @_;

    # The input types depend on the plugins.
    my $types = knownInputTypes($c);
    my $inputType = oneOf([ sort keys %{$c->stash->{inputTypes}} ],
        sub { "Invalid input type ‘" . ($_ // "") . "’; valid types: $types." });

    # Which of these a jobset needs depends on its type, so they are optional
    # here, and required again below, according to the type.
    my %typeSpecific = (
        # Must be relative, and can't contain ".." elements.
        nixexprpath => sub { matching($relPathRE, sub { "Invalid Nix expression path ‘$_’." }, @_) },
        nixexprinput => sub { matching(qr/[[:alpha:]][\w-]*/, sub { "Invalid Nix expression input name ‘$_’." }, @_) },
        flake => sub { matching(qr/[a-zA-Z].*/s, sub { "Invalid flake URI ‘$_’." }, @_) },
    );

    my $p = requestParams($c, {
        name => matching($jobsetNameRE, sub { "Invalid jobset identifier ‘$_’." }),
        description => Str,
        type => oneOf([0, 1], "Invalid jobset type."),
        nixexprpath => $typeSpecific{nixexprpath}->(),
        nixexprinput => $typeSpecific{nixexprinput}->(),
        flake => $typeSpecific{flake}->(),
        enabled => oneOf([0, 1, 2, 3], sub { "Invalid jobset state ‘$_’." }),
        schedulingshares => positiveInteger("The number of scheduling shares must be positive."),
        checkinterval => Integer,
        keepnr => Integer,
        enable_dynamic_run_command => Flag,
        enableemail => Flag,
        emailoverride => Str,
        visible => Flag,
        inputs => mapOf(
            matching(qr/[[:alpha:]][\w-]*/, sub { "Invalid input name ‘$_’." }),
            record(
                required => {
                    type => $inputType,
                },
                optional => {
                    value => Str,
                    emailresponsible => Flag,
                },
            ),
        ),
    }, defaults => {
        name => $c->stash->{jobsetName},
        type => 0,
        enabled => 0,
        schedulingshares => 1,
        checkinterval => 0,
        keepnr => 0,
    }, ignore => [
        # Read-only, in what a GET returns.
        "project",
        "errormsg",
        "errortime",
        "fetcherrormsg",
        "lastcheckedtime",
        "starttime",
        "triggertime",
    ]);

    my $oldName = $jobset->name;
    my $jobsetName = $p->{name};

    error($c, "Cannot rename jobset to ‘$jobsetName’ since that identifier is already taken.")
        if $jobsetName ne $oldName && defined $c->stash->{project}->jobsets->find({ name => $jobsetName });

    my $type = $p->{type};

    # By the type of jobset, the columns it sets, from its fields checked
    # again, now as required.
    my %typeColumns = (
        # A Nix expression.
        0 => sub {
            my $q = requestParams($c, {
                nixexprpath => $typeSpecific{nixexprpath}->(required => 1),
                nixexprinput => $typeSpecific{nixexprinput}->(required => 1),
            }, from => $p, quiet => 1);
            return (nixexprpath => $q->{nixexprpath}, nixexprinput => $q->{nixexprinput});
        },
        # A flake.
        1 => sub {
            my $q = requestParams($c, {
                flake => $typeSpecific{flake}->(required => 1),
            }, from => $p, quiet => 1);
            return (flake => $q->{flake});
        },
    );

    my $enabled = $p->{enabled};
    my $checkinterval = $p->{checkinterval};

    my $enable_dynamic_run_command = $p->{enable_dynamic_run_command};
    if ($enable_dynamic_run_command
        && !($c->config->{dynamicruncommand}->{enable}
            && $jobset->project->enable_dynamic_run_command))
    {
        badRequest($c, "Dynamic RunCommand is not enabled by the server or the parent project.");
    }

    $jobset->update(
        { name => $jobsetName
        , description => trim($p->{description})
        , enabled => $enabled
        , enableemail => $p->{enableemail}
        , enable_dynamic_run_command => $enable_dynamic_run_command
        , emailoverride => trim($p->{emailoverride}) || ""
        , hidden => $p->{visible} ? 0 : 1
        , keepnr => $p->{keepnr}
        , checkinterval => $checkinterval
        , triggertime => ($enabled && $checkinterval > 0) ? $jobset->triggertime // time() : undef
        , schedulingshares => $p->{schedulingshares}
        , type => $type
        # Clear the columns of every type, then set this type's.
        , nixexprpath => undef
        , nixexprinput => undef
        , flake => undef
        , $typeColumns{$type}->()
        });

    $jobset->project->jobsetrenames->search({ from_ => $jobsetName })->delete;
    $jobset->project->jobsetrenames->create({ from_ => $oldName, to_ => $jobsetName })
        if $oldName ne ".tmp" && $jobsetName ne $oldName;

    # Set the inputs of this jobset.
    $jobset->jobsetinputs->delete;

    if ($type == 0) {
        foreach my $name (keys %{$p->{inputs} // {}}) {
            my $inputData = $p->{inputs}->{$name};
            my $type = $inputData->{type};
            my $value = $inputData->{value};
            my $emailresponsible = $inputData->{emailresponsible} // 0;

            my $input = $jobset->jobsetinputs->create(
                { name => $name,
                  type => $type,
                  emailresponsible => $emailresponsible
                });

            $value = checkInputValue($c, $name, $type, $value);
            $input->jobsetinputalts->create({altnr => 0, value => $value});
        }
    }
}


sub clone : Chained('jobsetChain') PathPart('clone') Args(0) {
    my ($self, $c) = @_;

    requireProjectOwner($c, $c->stash->{project});

    $c->stash->{template} = 'edit-jobset.tt';
    $c->stash->{cloneJobset} = 1;
    $c->stash->{totalShares} = getTotalShares($c->model('DB')->schema);
}


sub evals :Chained('jobsetChain') :PathPart('evals') :Args(0) :ActionClass('REST') { }

sub evals_GET {
    my ($self, $c) = @_;

    $c->stash->{template} = 'evals.tt';

    my $page = int(requestParams($c, { page => Str })->{page} || "1") || 1;

    my $resultsPerPage = 20;

    my $evals = $c->stash->{jobset}->jobsetevals;

    $c->stash->{page} = $page;
    $c->stash->{resultsPerPage} = $resultsPerPage;
    $c->stash->{total} = $evals->search({hasnewbuilds => 1})->count;
    my $offset = ($page - 1) * $resultsPerPage;
    $c->stash->{evals} = getEvals($c, $evals, $offset, $resultsPerPage);
    my %entity = (
        evals => [ map { $_->{eval} } @{$c->stash->{evals}} ],
        first => "?page=1",
        last => "?page=" . POSIX::ceil($c->stash->{total}/$resultsPerPage)
    );
    if ($page > 1) {
        $entity{previous} = "?page=" . ($page - 1);
    }
    if ($page < POSIX::ceil($c->stash->{total}/$resultsPerPage)) {
        $entity{next} = "?page=" . ($page + 1);
    }
    $self->status_ok(
        $c,
        entity => \%entity
    );
}

sub errors :Chained('jobsetChain') :PathPart('errors') :Args(0) :ActionClass('REST') { }

sub errors_GET {
    my ($self, $c) = @_;

    $c->stash->{template} = 'eval-error.tt';

    my $jobsetName = $c->stash->{jobsetName};
    # Another jobset's name, as `?name=`, shows that jobset's errors instead.
    my $otherName = requestParams($c, { name => Str })->{name};
    if (defined $otherName && $otherName ne $jobsetName) {
        $c->log->warn("Deprecated: ?name= on " . $c->req->path . "; use the other jobset's own errors page instead.");
        $jobsetName = $otherName;
    }
    $c->stash->{jobset} = $c->stash->{project}->jobsets->find(
        { name => $jobsetName },
        { '+columns' => { 'errormsg' => 'errormsg' } }
    );

    $self->status_ok($c, entity => $c->stash->{jobset});
}

# Redirect to the latest finished evaluation of this jobset.
sub latest_eval : Chained('jobsetChain') PathPart('latest-eval') {
    my ($self, $c, @args) = @_;
    my $eval = getLatestFinishedEval($c->stash->{jobset})
        or notFound($c, "No evaluation found.");
    $c->res->redirect($c->uri_for($c->controller('JobsetEval')->action_for("view"), [$eval->id], @args, $c->req->params));
}


1;
