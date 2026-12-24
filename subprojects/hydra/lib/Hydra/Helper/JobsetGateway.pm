package Hydra::Helper::JobsetGateway;

use strict;
use warnings;
use Encode qw(encode_utf8);
use Digest::SHA qw(sha256_hex);
use HTTP::Request;
use JSON::MaybeXS qw(encode_json is_bool);
use JSON::PP ();
use LWP::UserAgent;
use URI;
use URI::Escape qw(uri_escape uri_escape_utf8);

sub only {
    my ($config) = @_;
    return ($ENV{HYDRA_JOBSET_GATEWAY_ONLY} // $config->{jobset_gateway_only} // '') eq '1';
}

sub for_config {
    my ($config) = @_;
    my $endpoint = $ENV{HYDRA_JOBSET_GATEWAY_ENDPOINT} // $config->{jobset_gateway_endpoint};
    return __PACKAGE__->new($endpoint);
}

sub new {
    my ($class, $endpoint) = @_;
    my $invalid = "Jobset gateway endpoint must be an HTTP or HTTPS origin\n";
    die $invalid if !defined $endpoint || ref $endpoint || $endpoint =~ /[\x00-\x20\x7f]/;
    my $origin = URI->new($endpoint)->canonical;
    my $scheme = $origin->scheme // '';
    die $invalid unless $scheme eq 'http' || $scheme eq 'https';
    die $invalid unless $origin->host && !defined $origin->userinfo
        && !defined $origin->query && !defined $origin->fragment
        && ($origin->path eq '' || $origin->path eq '/');
    $origin->path('');
    return bless {
        origin => $origin->as_string,
        ua => LWP::UserAgent->new(
            timeout => 5,
            env_proxy => 0,
            requests_redirectable => [],
            protocols_allowed => [qw(http https)],
        ),
    }, $class;
}

sub valid_route_name {
    my ($name) = @_;
    return defined $name && !ref $name && $name =~ /[^\t\n\r ]/
        && $name ne '.' && $name ne '..' && index($name, '/') == -1;
}

sub _jobset_path {
    my ($project, $name, $version) = @_;
    for my $segment ($project, $name) {
        die "Invalid jobset identity\n"
            unless valid_route_name($segment);
    }
    return '/api/' . ($version // 'v1') . '/jobsets/' . uri_escape_utf8($project) . '/' . uri_escape_utf8($name);
}

sub _request {
    my ($self, $method, $path, $body, $limit) = @_;
    my $request = HTTP::Request->new($method, $self->{origin} . $path);
    $request->header(Accept => 'application/json');
    if (defined $body) {
        $request->content_type('application/json');
        $request->content(encode_json($body));
    }
    return $self->{ua}->request($request) unless defined $limit;
    my $ua = $self->{ua}->clone;
    $ua->max_size($limit);
    return $ua->request($request);
}

sub _json_object {
    my ($response) = @_;
    # Keep the upstream response body out of errors returned to the web client.
    # JSON::XS can turn an oversized integer into a string, indistinguishable
    # from a quoted epoch. Keep such numbers distinct from strings.
    my $result = eval { JSON::PP->new->utf8->allow_bignum->decode($response->content) };
    die "Jobset gateway returned an invalid JSON object\n" unless ref $result eq 'HASH';
    # Each reply selects one operation result or a tagged error.
    my @tags = grep { exists $result->{$_} } qw(jobset jobsets runs run job log inputs attemptBindings binding steps operations accepted code);
    die "Jobset gateway returned an ambiguous reply\n"
        unless @tags == 1 && ($tags[0] eq 'code' || !exists $result->{error});
    return $result;
}

sub _unexpected_status {
    my ($response) = @_;
    my $status = $response->code;
    # LWP represents timeouts and other local failures as responses. An
    # HTTP peer can send the same header, so also check for a wire protocol.
    die "LWP internal response (status $status)\n"
        if !defined $response->protocol && ($response->header('Client-Warning') // '') eq 'Internal response';
    die "Jobset gateway returned HTTP $status\n";
}

sub _json_reply {
    my ($response) = @_;
    _unexpected_status($response) unless $response->code == 200;
    return _json_object($response);
}

sub _nat {
    my ($id) = @_;
    return defined $id && !ref $id && encode_json([$id]) =~ /\A\[(?:0|[1-9][0-9]*)\]\z/;
}

# Check JSON types before Perl stringifies a number for display.
sub _string {
    my ($value) = @_;
    return defined $value && !ref $value && encode_json([$value]) =~ /\A\["/;
}

sub _optional_strings {
    my ($row, @fields) = @_;
    return !grep { defined $row->{$_} && !_string($row->{$_}) } @fields;
}

sub _status {
    my ($value) = @_;
    return ref $value eq 'HASH' && _optional_strings($value, 'message')
        && ($value->{status} // '') =~ /\A(?:pending|running|succeeded|failed|cancelled|unconfirmed)\z/;
}

sub valid_segmented_name {
    my ($segments) = @_;
    return ref $segments eq 'ARRAY' && @$segments && !grep { !_string($_) || !length $_ } @$segments;
}

sub _valid_output {
    my ($output) = @_;
    return _string($output) && $output =~ /[^\t\n\r ]/ && $output ne '*' && $output !~ /[,^#]/;
}

# The log command accepts only a name and output, never a store path or worker.
sub valid_selection {
    my ($selection) = @_;
    return ref $selection eq 'HASH' && keys %$selection == 2
        && valid_segmented_name($selection->{name}) && _valid_output($selection->{output});
}

sub _check_selections {
    my ($selections) = @_;
    my %seen;
    for my $selection (@$selections) {
        die "Jobset gateway returned an invalid selection\n"
            unless ref $selection eq 'HASH' && valid_segmented_name($selection->{name})
            && _valid_output($selection->{output});
        # Preserve segment boundaries, including dots inside a segment.
        my $key = encode_json([$selection->{name}, $selection->{output}]);
        die "Jobset gateway returned a duplicate selection\n" if $seen{$key}++;
    }
    return \%seen;
}

sub _integer {
    my ($value) = @_;
    return defined $value && !ref $value && encode_json([$value]) =~ /\A\[-?(?:0|[1-9][0-9]*)\]\z/;
}

sub _timing {
    my ($sample) = @_;
    return 1 unless defined $sample;
    return 0 unless _record($sample, qw(startedAtMs finishedAtMs elapsedMs))
        && _integer($sample->{startedAtMs});
    my ($finish, $elapsed) = @$sample{qw(finishedAtMs elapsedMs)};
    # The wall clock can move backwards. Only a separate monotonic sample
    # establishes elapsed time, and it may be unavailable on a closed interval.
    return !defined $elapsed unless defined $finish;
    return _integer($finish) && (!defined $elapsed || _nat($elapsed));
}

sub format_observed_time {
    my ($ms) = @_;
    return undef unless defined $ms;
    # Limit calendar conversion to years 0001 through 9999.
    return "$ms ms since Unix epoch" if $ms < -62135596800000 || $ms >= 253402300800000;
    my $fraction = $ms % 1000;
    my @utc = gmtime(($ms - $fraction) / 1000);
    return sprintf '%04d-%02d-%02d %02d:%02d:%02d.%03d UTC',
        $utc[5] + 1900, $utc[4] + 1, @utc[3,2,1,0], $fraction;
}

sub format_elapsed {
    my ($ms) = @_;
    return undef unless defined $ms;
    return "$ms ms" if $ms < 1000;
    # Keep milliseconds exact before doing integer division on whole seconds.
    my $seconds = substr($ms, 0, -3);
    my $fraction = substr($ms, -3);
    use integer;
    my $duration = '';
    $duration .= ($seconds / 86400) . 'd ' if $seconds >= 86400;
    $duration .= ($seconds / 3600 % 24) . 'h ' if $seconds >= 3600;
    $duration .= ($seconds / 60 % 60) . 'm ' if $seconds >= 60;
    return $duration . ($seconds % 60) . ".${fraction}s";
}

sub _check_activities {
    my ($activities) = @_;
    return unless defined $activities; # An empty array is an observed empty trace.
    die "Jobset gateway returned invalid activities\n" unless ref $activities eq 'ARRAY';
    for my $step (@$activities) {
        die "Jobset gateway returned an invalid activity\n"
            unless ref $step eq 'HASH' && ($step->{kind} // '') =~ /\A(?:build|substitute|copy)\z/
            && _string($step->{subject}) && is_bool($step->{closed})
            && _optional_strings($step, 'provider')
            && (!defined $step->{status} || $step->{status} =~ /\A(?:succeeded|failed)\z/)
            && (!defined $step->{elapsedMs} || _nat($step->{elapsedMs}))
            && (!defined $step->{observedElapsedMs} || ($step->{closed} && _nat($step->{observedElapsedMs})));
    }
}

sub _epoch {
    my ($epoch) = @_;
    return _string($epoch) && $epoch =~ /\A[1-9][0-9]{0,39}\z/;
}

# Require a nonblank JSON string. Leave store-specific path checks to the adapter.
sub _nonblank_string {
    my ($value) = @_;
    return _string($value) && $value =~ /\S/;
}

sub _check_run {
    my ($run) = @_;
    die "Jobset gateway returned an invalid run\n"
        unless _status($run) && _nat($run->{id}) && _status($run->{evaluation})
        && _timing($run->{timing}) && _timing($run->{evaluationTiming})
        && _string($run->{source}) && ref $run->{builds} eq 'ARRAY';
    for my $build (@{$run->{builds}}) {
        die "Jobset gateway returned an invalid build\n"
            unless _status($build) && _timing($build->{timing})
            && _string($build->{derivationPath}) && _optional_strings($build, 'worker');
        _check_activities($build->{activities});
        # A successful build can outlive both its result and its publication.
        for my $field (qw(outputPath reportedPath)) {
            my $path = $build->{$field};
            next unless defined $path;
            die "Jobset gateway returned an invalid output path\n"
                unless $build->{status} eq 'succeeded' && _nonblank_string($path);
        }
        my $publication = $build->{publication};
        next unless defined $publication;
        die "Jobset gateway returned an invalid publication\n"
            unless $build->{status} eq 'succeeded' && ref $publication eq 'HASH'
            && _optional_strings($publication, 'message') && _nonblank_string($publication->{destination})
            && is_bool($publication->{retained})
            && $publication->{retained} == defined $build->{outputPath};
    }
    return _check_selections([map { $_->{selection} } @{$run->{builds}}]);
}

sub _jobset {
    my ($value) = @_;
    die "Jobset gateway returned an invalid jobset\n"
        unless ref $value eq 'HASH'
        && _string($value->{project}) && valid_route_name($value->{project})
        && _string($value->{name}) && valid_route_name($value->{name})
        && is_bool($value->{enabled});
    return $value;
}

sub _check_run_handle {
    my ($row) = @_;
    die "Jobset gateway returned an invalid summary\n"
        unless exists $row->{runId} && (!defined $row->{runId} || _nat($row->{runId}))
        && (!defined $row->{epoch} || (defined $row->{runId} && _epoch($row->{epoch})));
}

# Older peers can omit activity. A registry entry alone says nothing
# about a run's progress, even if it already has an epoch.
sub _check_summary {
    my ($row) = @_;
    my $activity = $row->{activity};
    return unless defined $activity;
    die "Jobset gateway returned invalid run activity\n"
        unless defined $row->{epoch} && _status($activity)
        && _status({status => $activity->{evaluation}}) && ref $activity->{builds} eq 'ARRAY';
    for my $build (@{$activity->{builds}}) {
        die "Jobset gateway returned invalid build activity\n"
            unless _status($build) && _optional_strings($build, 'worker');
    }
    _check_selections([map { $_->{selection} } @{$activity->{builds}}]);
}

sub _check_jobsets {
    my ($rows, $check) = @_;
    $check //= \&_check_summary;
    die "Jobset gateway returned an invalid jobset list\n" unless ref $rows eq 'ARRAY';
    my %seen;
    for my $row (@$rows) {
        _jobset($row);
        my $key = encode_json([$row->{project}, $row->{name}]);
        die "Jobset gateway returned a duplicate jobset\n" if $seen{$key}++;
        _check_run_handle($row);
        $check->($row);
    }
    return $rows;
}

sub list_jobsets {
    my ($self) = @_;
    my $result = _json_reply($self->_request('GET', '/api/v1/jobsets'));
    return _check_jobsets($result->{jobsets});
}

# A registration can be visible before any build observation. A present
# array, even an empty one, requires the exact run handle.
sub _check_steps {
    my ($row) = @_;
    die "Jobset gateway returned an incomplete steps row\n"
        unless exists $row->{epoch} && exists $row->{builds};
    return unless defined $row->{builds};
    die "Jobset gateway returned steps without a run\n"
        unless defined $row->{epoch} && ref $row->{builds} eq 'ARRAY';
    for my $build (@{$row->{builds}}) {
        die "Jobset gateway returned incomplete build steps\n"
            unless ref $build eq 'HASH' && exists $build->{activities};
        _check_activities($build->{activities});
    }
    _check_selections([map { $_->{selection} } @{$row->{builds}}]);
}

sub latest_steps {
    my ($self) = @_;
    my $result = _json_reply($self->_request('GET', '/api/v1/steps'));
    return _check_jobsets($result->{steps}, \&_check_steps);
}

sub read_jobset {
    my ($self, $project, $name) = @_;
    my $response = $self->_request('GET', _jobset_path($project, $name));
    return undef if $response->code == 404 && (_json_object($response)->{code} // '') eq 'unknown_jobset';
    my $result = _json_reply($response);
    my $jobset = _jobset($result->{jobset});
    die "Jobset gateway returned a different jobset\n"
        unless $jobset->{project} eq $project && $jobset->{name} eq $name;
    die "Jobset gateway returned an incomplete jobset\n"
        unless exists $jobset->{latest} && _string($jobset->{source})
        && (!exists $jobset->{logsEnabled} || is_bool($jobset->{logsEnabled}))
        && (!exists $jobset->{restartEnabled} || is_bool($jobset->{restartEnabled}))
        && (!defined $jobset->{epoch} || _epoch($jobset->{epoch}))
        && ref $jobset->{selections} eq 'ARRAY';
    _check_selections($jobset->{selections});
    _check_run($jobset->{latest}) if defined $jobset->{latest};
    return $jobset;
}

sub _history_reply {
    my ($self, $project, $name, $suffix, $absent, $continuation) = @_;
    my $path = _jobset_path($project, $name) . $suffix;
    my $response = $self->_request('GET', $path);
    if ($response->code == 404) {
        my $code = _json_object($response)->{code} // '';
        return undef if $code eq $absent;
        return {code => $code} if $continuation && $code eq 'expired_history';
    }
    my $result = _json_reply($response);
    my $scope = exists $result->{job} ? $result->{history} : $result;
    die "Jobset gateway returned a different jobset\n"
        unless !exists $result->{code} && ref $scope eq 'HASH'
        && _string($scope->{project}) && _string($scope->{name})
        && $scope->{project} eq $project && $scope->{name} eq $name;
    return $result;
}

# Compare canonical decimal IDs without rounding large URL parameters or
# stringifying the original JSON numbers returned to the caller.
sub compare_ids {
    my ($left, $right) = @_;
    return length($left) <=> length($right) || $left cmp $right;
}

sub _handle {
    my ($row, $paged) = @_;
    return ref $row eq 'HASH' && _nat($row->{id})
        && (!$paged || (exists $row->{epoch} && keys %$row == 2))
        && (!defined $row->{epoch} || _epoch($row->{epoch}));
}

sub _check_runs {
    my ($runs, $previous) = @_;
    die "Jobset gateway returned an invalid history\n" unless ref $runs eq 'ARRAY';
    my $paged = defined $previous;
    for my $handle (@$runs) {
        die "Jobset gateway returned an invalid run handle\n" unless _handle($handle, $paged);
        die "Jobset gateway returned an unordered history\n"
            if defined $previous && compare_ids($handle->{id}, $previous) <= 0;
        $previous = $handle->{id};
    }
}

sub read_history {
    my ($self, $project, $name) = @_;
    my $history = $self->_history_reply($project, $name, '/runs', 'unknown_jobset') // return undef;
    _check_runs($history->{runs});
    # Legacy full replies omit the page fields. Never accept a partial list.
    die "Jobset gateway returned a partial history\n"
        if defined $history->{through} || defined $history->{next}
        || (exists $history->{after} && (!_nat($history->{after}) || $history->{after} != 0));
    return $history;
}

sub _same_handle {
    my ($row, $through) = @_;
    return _handle($row, 1) && compare_ids($row->{id}, $through->{id}) == 0
        && ($row->{epoch} // '') eq ($through->{epoch} // '');
}

sub _check_outputs {
    my ($outputs) = @_;
    die "Jobset gateway returned invalid outputs\n" unless ref $outputs eq 'ARRAY';
    my %selected;
    for my $output (@$outputs) {
        die "Jobset gateway returned an invalid job output\n"
            unless _valid_output($output) && !$selected{$output}++;
    }
    return \%selected;
}

sub _check_job_rows {
    my ($result, $job, $handles) = @_;
    my $invalid = "Jobset gateway returned an invalid job page\n";
    my $rows = $result->{rows};
    die $invalid unless keys %$result == 4 && valid_segmented_name($result->{job})
        && encode_json($result->{job}) eq encode_json($job)
        && ref $rows eq 'ARRAY' && @$rows == @$handles;
    _check_outputs($result->{configured});

    # A row exists for each run, even if the job was not selected.
    # Current configuration can differ from any of those earlier selections.
    for my $i (0 .. $#$rows) {
        my $row = $rows->[$i];
        die $invalid unless ref $row eq 'HASH' && keys %$row == 3
            && _same_handle($row->{handle}, $handles->[$i]) && exists $row->{observation};
        my $selected = _check_outputs($row->{outputs});
        my $obs = $row->{observation};
        next unless defined $obs;
        die $invalid unless _status($obs)
            && keys %$obs == 3 + exists($obs->{timing}) + exists($obs->{evaluationTiming})
            && _timing($obs->{timing}) && _timing($obs->{evaluationTiming})
            && _status({status => $obs->{evaluation}}) && ref $obs->{builds} eq 'ARRAY';
        for my $build (@{$obs->{builds}}) {
            # Each reported build consumes one selection. Others may have no report.
            die $invalid unless _status($build) && keys %$build == 2 + exists($build->{timing})
                && _timing($build->{timing})
                && _string($build->{output}) && delete $selected->{$build->{output}};
        }
    }
}

sub read_job_page {
    my ($self, $project, $name, $job, $cursor) = @_;
    die "Invalid segmented job name\n" unless valid_segmented_name($job);
    return $self->_read_page($project, $name, $cursor, $job);
}

sub read_history_page {
    my ($self, $project, $name, $cursor) = @_;
    return $self->_read_page($project, $name, $cursor, undef);
}

sub _read_page {
    my ($self, $project, $name, $cursor, $job) = @_;
    my $limit = 32;
    my ($after, $path) = (0, "/page/$limit/first");
    if (defined $cursor) {
        die "Invalid history cursor\n" unless ref $cursor eq 'HASH' && ref $cursor->{through} eq 'HASH';
        $after = $cursor->{after};
        my ($id, $epoch) = @{$cursor->{through}}{qw(id epoch)};
        # URL parameters are strings. Check them before constructing the path.
        die "Invalid history cursor\n"
            unless defined $after && !ref $after && $after =~ /\A[1-9][0-9]*\z/
            && defined $id && !ref $id && $id =~ /\A[1-9][0-9]*\z/
            && compare_ids($after, $id) < 0 && (!defined $epoch || _epoch($epoch));
        $path = "/page/$limit/$after/$id" . (defined $epoch ? "/$epoch" : '');
    }
    my $prefix = defined $job ? '/jobs/' . uri_escape(encode_json($job)) : '/runs';
    my $result = $self->_history_reply($project, $name, $prefix . $path, 'unknown_jobset', defined $cursor)
        // return undef;
    return $result if exists $result->{code};
    my $page = defined $job ? $result->{history} : $result;
    _check_history_page($page, $cursor, $limit, $after);
    _check_job_rows($result, $job, $page->{runs}) if defined $job;
    return $result;
}

sub _check_history_page {
    my ($page, $cursor, $limit, $after) = @_;
    die "Jobset gateway returned no history page\n" unless ref $page eq 'HASH';
    my $invalid = "Jobset gateway returned an invalid history page\n";
    my ($runs, $through, $next) = @{$page}{qw(runs through next)};
    die $invalid unless keys %$page == 6 && _nat($page->{after}) && compare_ids($page->{after}, $after) == 0
        && ref $runs eq 'ARRAY' && @$runs <= $limit
        && exists $page->{through} && exists $page->{next};
    _check_runs($runs, $after);
    return if !$after && !@$runs && !defined $through && !defined $next;
    die $invalid unless @$runs && _handle($through, 1)
        && (!$cursor || _same_handle($through, $cursor->{through}));

    # Gaps are legal. Continue from exactly the last row, or finish on the pinned handle.
    my $last = $runs->[-1];
    if (defined $next) {
        die $invalid unless @$runs == $limit && $last->{id} < $through->{id}
            && ref $next eq 'HASH' && keys %$next == 2
            && _nat($next->{after}) && $next->{after} == $last->{id}
            && _same_handle($next->{through}, $through);
    } else {
        die $invalid unless _same_handle($last, $through);
    }
}

sub valid_log_step {
    my ($step) = @_;
    return ref $step eq 'HASH' && keys %$step == 2 && _nat($step->{ordinal})
        && _string($step->{subject}) && length $step->{subject};
}

sub _same_build_key {
    my ($key, $project, $name, $epoch, $id, $token, $json) = @_;
    return _string($key->{project}) && $key->{project} eq $project
        && _string($key->{name}) && $key->{name} eq $name
        && _epoch($key->{epoch}) && $key->{epoch} eq $epoch
        && _nat($key->{id}) && compare_ids($key->{id}, $id) == 0
        && valid_selection($key->{selection}) && $json->encode($key->{selection}) eq $token;
}

sub _same_log_key {
    my ($key, $project, $name, $epoch, $id, $token, $step, $json) = @_;
    return ref $key eq 'HASH' && keys %$key == 6
        && _same_build_key($key, $project, $name, $epoch, $id, $token, $json)
        && exists $key->{step} && (defined $step
            ? valid_log_step($key->{step}) && compare_ids($key->{step}{ordinal}, $step->{ordinal}) == 0
                && $key->{step}{subject} eq $step->{subject}
            : !defined $key->{step});
}

sub attempt_log_bindings {
    my ($self, $project, $name, $epoch, $id, $selection, $step) = @_;
    die "Invalid jobset attempt step\n"
        unless _epoch($epoch) && defined $id && !ref $id && $id =~ /\A(?:0|[1-9][0-9]*)\z/
        && valid_selection($selection) && valid_log_step($step) && _nonblank_string($step->{subject});
    my $json = JSON::MaybeXS->new(utf8 => 1, canonical => 1);
    my $token = $json->encode($selection);
    my $path = _jobset_path($project, $name, 'v2') . "/attempt-logs/$epoch/$id/"
        . uri_escape($token) . '/' . uri_escape($json->encode($step));
    my $response = $self->_request('GET', $path);
    return undef if $response->code == 501 && (_json_object($response)->{code} // '') eq 'unsupported_attempt_logs';
    my $result = _json_reply($response)->{attemptBindings};
    my $invalid = "Jobset gateway returned invalid attempt bindings\n";
    my @key = ($project, $name, $epoch, $id, $token, $step, $json);
    die $invalid unless ref $result eq 'HASH' && keys %$result == 2 && ref $result->{bindings} eq 'ARRAY'
        && _same_log_key($result->{key}, @key);
    my %seen;
    for my $binding (@{$result->{bindings}}) {
        die $invalid unless ref $binding eq 'HASH' && keys %$binding == 3
            && _same_log_key($binding->{key}, @key)
            && _string($binding->{derivationPath}) && $binding->{derivationPath} eq $step->{subject};
        my $identity = $binding->{identity};
        die $invalid unless ref $identity eq 'HASH' && keys %$identity == 3
            && _nonblank_string($identity->{authority}) && _nonblank_string($identity->{attempt})
            && _nonblank_string($identity->{stream}) && !$seen{$json->encode($identity)}++;
    }
    return $result->{bindings};
}

# Select one previously advertised binding without putting the names of
# private streams in URLs. The v2 listener accepts at most 4096 body bytes.
sub attempt_selector {
    my ($binding) = @_;
    my $bytes = JSON::MaybeXS->new(utf8 => 1, canonical => 1)->encode($binding);
    return length($bytes) <= 4096 ? sha256_hex($bytes) : undef;
}

sub _checked_log {
    my ($reply) = @_;
    my $log = $reply->{log};
    die "Jobset gateway returned an invalid log\n"
        unless ref $log eq 'HASH' && keys %$log == 5
        && _string($log->{source}) && $log->{source} =~ /[^\t\n\r ]/
        && _string($log->{derivationPath}) && length $log->{derivationPath}
        && _string($log->{text}) && length(encode_utf8($log->{text})) <= 65536
        && is_bool($log->{truncated});
    return $log;
}

sub _attempt_binding {
    my ($self, $selector, @request) = @_;
    # Always rediscover at the visible step. A URL is never a provider request.
    my $rows = $self->attempt_log_bindings(@request) // return undef;
    my @matches = grep {
        my $digest = attempt_selector($_);
        defined $digest && $digest eq $selector;
    } @$rows;
    return undef unless @matches == 1;
    return $matches[0];
}

sub read_attempt_result {
    my ($self, @request) = @_;
    my $binding = $self->_attempt_binding(@request) // return undef;
    my $response = $self->_request('POST', '/api/v2/jobsets/attempt-result', $binding);
    return undef if $response->code == 404 && (_json_object($response)->{code} // '') eq 'unknown_attempt_result';
    return {unsupported => 1} if $response->code == 501
        && (_json_object($response)->{code} // '') eq 'unsupported_attempt_result';
    my $reply = _json_reply($response);
    my $json = JSON::MaybeXS->new(utf8 => 1, canonical => 1);
    die "Jobset gateway returned an invalid attempt result\n"
        unless _record($reply, qw(binding exitCode status))
        && $json->encode($reply->{binding}) eq $json->encode($binding)
        && _nat($reply->{exitCode}) && $reply->{exitCode} <= 4294967295
        && _string($reply->{status}) && $reply->{status} =~ /\A(?:succeeded|failed|cancelled|unconfirmed)\z/;
    return $reply;
}

sub read_attempt_log {
    my ($self, @request) = @_;
    my $binding = $self->_attempt_binding(@request) // return undef;
    my $response = $self->_request('POST', '/api/v2/jobsets/attempt-logs', $binding);
    return undef if $response->code == 404 && (_json_object($response)->{code} // '') eq 'unknown_attempt_log';
    return undef if $response->code == 501 && (_json_object($response)->{code} // '') eq 'unsupported_attempt_logs';
    my $reply = _json_reply($response);
    my $log = _checked_log($reply);
    my $json = JSON::MaybeXS->new(utf8 => 1, canonical => 1);
    die "Jobset gateway returned a different attempt log\n"
        unless _record($reply, qw(log logScope)) && _record($reply->{logScope}, 'attempt')
        && $json->encode($reply->{logScope}{attempt}) eq $json->encode($binding->{identity})
        && $json->encode($log->{key}) eq $json->encode($binding->{key})
        && $log->{derivationPath} eq $binding->{derivationPath};
    return $reply;
}

sub read_build_log {
    my ($self, $project, $name, $epoch, $id, $selection, $step) = @_;
    die "Invalid jobset log request\n"
        unless _epoch($epoch) && defined $id && !ref $id && $id =~ /\A(?:0|[1-9][0-9]*)\z/
        && valid_selection($selection)
        && (!defined $step || valid_log_step($step));
    my $json = JSON::MaybeXS->new(utf8 => 1, canonical => 1);
    my $token = $json->encode($selection);
    my $path = _jobset_path($project, $name) . "/logs/$epoch/$id/" . uri_escape($token);
    # The subject checks that the ordinal still refers to the same recorded step.
    # Only the service may choose a store path from its own record.
    $path .= '/' . uri_escape($json->encode($step)) if defined $step;
    my $response = $self->_request('GET', $path);
    return undef if $response->code == 404 && (_json_object($response)->{code} // '') eq 'unknown_log';
    my $reply = _json_reply($response);
    # Older gateways returned only the current derivation log. This route
    # has no retained attempt identity against which to verify a stronger claim.
    die "Jobset gateway returned an unsupported log scope\n"
        if exists $reply->{logScope} && !(_string($reply->{logScope}) && $reply->{logScope} eq 'derivation');
    my $log = _checked_log($reply);
    die "Jobset gateway returned a different log key\n"
        unless _same_log_key($log->{key}, $project, $name, $epoch, $id, $token, $step, $json)
        && (!defined $step || $log->{derivationPath} eq $step->{subject});
    return $log;
}

sub read_run {
    my ($self, $project, $name, $epoch, $id) = @_;
    die "Invalid run identity\n"
        unless defined $epoch && !ref $epoch && $epoch =~ /\A[1-9][0-9]{0,39}\z/
        && defined $id && !ref $id && $id =~ /\A(?:0|[1-9][0-9]*)\z/;
    my $detail = $self->_history_reply($project, $name, "/runs/$epoch/$id", 'unknown_run') // return undef;
    die "Jobset gateway returned a different run\n"
        unless _epoch($detail->{epoch}) && $detail->{epoch} eq $epoch
        && (!exists $detail->{logsEnabled} || is_bool($detail->{logsEnabled}))
        && ref $detail->{run} eq 'HASH'
        && ref $detail->{selections} eq 'ARRAY';
    my $selected = _check_selections($detail->{selections});
    my $builds = _check_run($detail->{run});
    my $observed = $detail->{run}->{id};
    die "Jobset gateway returned a different run\n" unless $observed eq $id;
    if (exists $detail->{parent}) {
        my $parent = $detail->{parent};
        die "Jobset gateway returned an invalid restart parent\n"
            unless _handle($parent, 1) && defined $parent->{epoch} && $parent->{epoch} ne $epoch
            && $parent->{id} > 0 && compare_ids($parent->{id}, $id) < 0;
    }
    # A historical reply carries the selections at submission. The ordinary
    # jobset page can instead show current settings beside an older run.
    die "Jobset gateway returned an unselected build\n" if grep { !$selected->{$_} } keys %$builds;
    return $detail;
}

# Require exactly the declared fields, including explicit nulls.
sub _record {
    my $row = shift;
    return ref $row eq 'HASH' && keys %$row == @_ && !grep { !exists $row->{$_} } @_;
}

# The inputs and the successful build are separate historical reads.
sub read_build_inputs {
    my ($self, $project, $name, $epoch, $id, $build) = @_;
    die "Invalid input request\n" unless _epoch($epoch) && defined $id && !ref $id
        && $id =~ /\A(?:0|[1-9][0-9]*)\z/ && valid_selection($build->{selection})
        && $build->{status} eq 'succeeded' && _nonblank_string($build->{derivationPath})
        && _nonblank_string($build->{outputPath});
    my $json = JSON::MaybeXS->new(utf8 => 1, canonical => 1);
    my $token = $json->encode($build->{selection});
    my $path = _jobset_path($project, $name) . "/inputs/$epoch/$id/" . uri_escape($token);
    my $limit = 1024 * 1024;
    my $response = $self->_request('GET', $path, undef, $limit);
    die "Oversized input response\n"
        if defined $response->header('Client-Aborted') || length($response->content) > $limit;
    if ($response->code == 404) {
        my $code = _json_object($response)->{code} // '';
        return undef if $code eq 'unknown_run' || $code eq 'unknown_build';
    }
    my $reply = _json_reply($response);
    my $invalid = "Jobset gateway returned invalid build inputs\n";
    die $invalid unless _record($reply, 'inputs');
    my $inputs = $reply->{inputs};
    return $reply unless defined $inputs;
    die $invalid unless _record($inputs, qw(key derivationPath outputPath sources derivations))
        && _record($inputs->{key}, qw(project name epoch id selection))
        && _same_build_key($inputs->{key}, $project, $name, $epoch, $id, $token, $json)
        && _string($inputs->{derivationPath}) && $inputs->{derivationPath} eq $build->{derivationPath}
        && _string($inputs->{outputPath}) && $inputs->{outputPath} eq $build->{outputPath}
        && ref $inputs->{sources} eq 'ARRAY' && ref $inputs->{derivations} eq 'ARRAY';
    my $count = @{$inputs->{sources}} + @{$inputs->{derivations}};
    die $invalid if $count > 4096 || grep { !_nonblank_string($_) } @{$inputs->{sources}};
    for my $row (@{$inputs->{derivations}}) {
        die $invalid unless _record($row, qw(path outputs)) && _nonblank_string($row->{path})
            && ref $row->{outputs} eq 'ARRAY';
        $count += @{$row->{outputs}};
        die $invalid if $count > 4096 || grep { !_nonblank_string($_) } @{$row->{outputs}};
    }
    return $reply;
}

sub valid_catalog_cursor {
    my ($cursor) = @_;
    return 0 unless _record($cursor, qw(scope id)) && _epoch($cursor->{scope});
    # A browser cursor has decimal text. Service replies must carry a JSON Nat.
    my $id = $cursor->{id};
    return defined $id && !ref $id && $id =~ /\A[1-9][0-9]*\z/;
}

sub _decimal_string {
    my ($value) = @_;
    return _string($value) && $value =~ /\A(?:0|[1-9][0-9]*)\z/;
}

sub _uint64_string {
    my ($value) = @_;
    return _decimal_string($value) && compare_ids($value, '18446744073709551615') <= 0;
}

sub valid_restart_parent {
    my ($parent) = @_;
    return _record($parent, qw(epoch id)) && _epoch($parent->{epoch})
        && _uint64_string($parent->{id}) && $parent->{id} ne '0';
}

sub _catalog_work {
    my ($work, $source) = @_;
    my $has_proposal = $source eq 'scheduled' && _record($work, qw(status assigned request grant proposal));
    if ($has_proposal) {
        my $p = $work->{proposal};
        return 0 unless _record($p, qw(batch position))
            && _string($p->{batch}) && $p->{batch} =~ /\A[0-9a-f]{32}\z/
            && _nat($p->{position}) && $p->{position} > 0 && $p->{position} <= 1024;
    }
    my $has_grant = $has_proposal || ($source eq 'scheduled' && _record($work, qw(status assigned request grant)));
    return 0 unless $has_grant || _record($work, qw(status assigned request));
    my ($status, $assigned, $key) = @$work{qw(status assigned request)};
    if ($source eq 'direct') {
        return !defined $key && !defined $assigned && _status($work);
    }
    if ($source eq 'registry') {
        return !defined $key && !defined $assigned && !defined $status;
    }
    # In a scheduled service, assignment is evidence about a pending
    # request. It never establishes that a worker is running.
    return 0 if defined $key && !(_record($key, qw(request generation))
        && _nat($key->{request}) && _nat($key->{generation}));
    return 0 if defined $status && (!defined $key
        || $status !~ /\A(?:pending|succeeded|failed|cancelled|unconfirmed)\z/);
    return 0 if defined $assigned && !(is_bool($assigned) && ($status // '') eq 'pending');
    return 1 unless $has_grant;

    # Pending grants require a current assignment. A retained terminal grant
    # records the decision's placement. Neither establishes worker activity.
    return 0 unless defined $status && ($status eq 'pending' ? $assigned
        : $status =~ /\A(?:succeeded|failed|cancelled)\z/);
    my $grant = $work->{grant};
    return _record($grant, qw(operation claimant assignment held))
        && _uint64_string($grant->{operation}) && _uint64_string($grant->{claimant})
        && _decimal_string($grant->{assignment}) && is_bool($grant->{held});
}

sub _check_catalog_run {
    my ($row, $source) = @_;
    my $invalid = "Jobset gateway returned an invalid catalog run\n";
    die $invalid unless _record($row, qw(project name handle attempt evaluation builds))
        && _string($row->{project}) && valid_route_name($row->{project})
        && _string($row->{name}) && valid_route_name($row->{name})
        && _handle($row->{handle}, 1) && $row->{handle}{id} > 0
        && (!defined $row->{attempt} || ($source ne 'direct' && _nat($row->{attempt})))
        && _catalog_work($row->{evaluation}, $source) && ref $row->{builds} eq 'ARRAY';
    # Preserve every registration. Distinct ordinals can select the same output.
    for my $build (@{$row->{builds}}) {
        die $invalid unless _record($build, qw(selection ordinal work))
            && valid_selection($build->{selection})
            && (!defined $build->{ordinal} || ($source ne 'direct' && _nat($build->{ordinal})))
            && _catalog_work($build->{work}, $source);
    }
}

sub catalog {
    my ($self, $cursor) = @_;
    my $limit = 32;
    my $path = "/api/v1/catalog/page/$limit";
    die "Invalid catalog cursor\n" if defined $cursor && !valid_catalog_cursor($cursor);
    my ($before, $scope) = $cursor ? @$cursor{qw(id scope)} : ();
    my $response = $self->_request('GET', $path . ($cursor ? "/$before/$scope" : '/first'));
    if ($response->code == 501 || ($cursor && $response->code == 404)) {
        my $code = $response->code == 501 ? 'unsupported_catalog' : 'expired_catalog';
        return {code => $code} if (_json_object($response)->{code} // '') eq $code;
    }
    my $page = _json_reply($response);
    my $invalid = "Jobset gateway returned an invalid catalog page\n";
    die $invalid unless _record($page, qw(source scope runs next))
        && ($page->{source} // '') =~ /\A(?:direct|scheduled|registry)\z/
        && _epoch($page->{scope}) && (!$cursor || $scope eq $page->{scope})
        && ref $page->{runs} eq 'ARRAY' && @{$page->{runs}} <= $limit;
    my ($batch, @positions);
    for my $row (@{$page->{runs}}) {
        _check_catalog_run($row, $page->{source});
        for my $work ($row->{evaluation}, map { $_->{work} } @{$row->{builds}}) {
            my $proposal = $work->{proposal} // next;
            $batch //= $proposal->{batch};
            die $invalid unless $batch eq $proposal->{batch};
            push @positions, $proposal->{position};
        }
        my $id = $row->{handle}{id};
        die $invalid if defined $before && compare_ids($id, $before) >= 0;
        $before = $id;
    }
    my $rank = 0;
    for my $position (sort { $a <=> $b } @positions) {
        die $invalid unless $position == ++$rank;
    }
    my $next = $page->{next};
    die $invalid if defined $next && !(@{$page->{runs}} == $limit
        && valid_catalog_cursor($next) && _nat($next->{id})
        && $next->{scope} eq $page->{scope} && compare_ids($next->{id}, $before) == 0);
    return $page;
}

sub _scheduled_list {
    my ($ops, $field) = @_;
    my $list = $ops->{$field};
    return undef unless defined $list;
    die "Invalid scheduled inventory\n"
        unless $ops->{mode} eq 'scheduled' && ref $list eq 'ARRAY';
    my $topology = $ops->{topology};
    die "Scheduled inventory conflicts with execution topology\n"
        if $topology && grep { $topology->{$_} ne 'scheduled' } qw(evaluation realization placement);
    return $list;
}

# The API serializes counters and times as decimal strings. Keep their
# precision through validation, HTML rendering and JSON forwarding.
sub _valid_route_load {
    my ($row, $id) = @_;
    return undef unless _record($row, qw(claimant population domain cutMs sample))
        && _uint64_string($row->{claimant}) && $row->{claimant} eq $id
        && _string($row->{population}) && $row->{population} =~ /[^\t\n\r ]/
        && _string($row->{domain}) && $row->{domain} =~ /\A(?:process|ownedProcesses|resourceGroup)\z/
        && (!defined $row->{cutMs} || _decimal_string($row->{cutMs}));
    my $sample = $row->{sample};
    return undef unless ref $sample eq 'HASH' && _string($sample->{status});
    return _record($sample, 'status') if $sample->{status} eq 'unavailable';
    return undef unless defined $row->{cutMs};
    return _record($sample, 'status') if $sample->{status} eq 'rejected';
    return undef unless _decimal_string($sample->{lastAtMs})
        && compare_ids($sample->{lastAtMs}, $row->{cutMs}) <= 0;
    return _record($sample, qw(status lastAtMs)) if $sample->{status} eq 'stale';
    return undef unless $sample->{status} eq 'recent'
        && _record($sample, qw(status lastAtMs elapsedUsec cpuUsec cpuMilli memory))
        && _decimal_string($sample->{elapsedUsec}) && $sample->{elapsedUsec} ne '0'
        && _decimal_string($sample->{cpuUsec}) && _decimal_string($sample->{cpuMilli});
    my $memory = $sample->{memory};
    return !defined $memory || (_record($memory, qw(basis bytes))
        && _string($memory->{basis}) && $memory->{basis} =~ /\A(?:charged|physicalFootprint)\z/
        && _decimal_string($memory->{bytes}));
}

sub _check_realization_routes {
    my ($ops) = @_;
    my $checks = _scheduled_list($ops, 'realizationChecks');
    my $loads = _scheduled_list($ops, 'realizationLoads');
    my $holds = _scheduled_list($ops, 'realizationHolds');
    my $routes = _scheduled_list($ops, 'realizationRoutes');
    if ($checks) {
        die "Route checks require a matching roster\n" unless $routes && @$routes == @$checks;
    }
    if ($loads) {
        die "Route loads require a matching roster\n" unless $routes && @$routes == @$loads;
    }
    if ($holds) {
        die "Route holds require a matching roster\n" unless $routes && @$routes == @$holds;
    }
    return unless $routes;
    # Keep claimant IDs in configured order as decimal strings, independent
    # of executor labels and observed assignments.
    my %seen;
    for my $i (0 .. $#$routes) {
        my $id = $routes->[$i];
        die "Invalid realization route\n"
            unless _uint64_string($id) && !$seen{$id}++;
        if ($loads) {
            die "Invalid route measurement\n" unless _valid_route_load($loads->[$i], $id)
                && ($loads->[$i]{cutMs} // '') eq ($loads->[0]{cutMs} // '');
        }
        if ($holds) {
            my $row = $holds->[$i];
            die "Invalid realization hold count\n"
                unless _record($row, qw(claimant held)) && _uint64_string($row->{claimant})
                && $row->{claimant} eq $id && _nat($row->{held}) && $row->{held} <= 9223372036854775807;
        }
        next unless $checks;
        my $row = $checks->[$i];
        die "Invalid realization route check\n"
            unless _record($row, qw(claimant response)) && _uint64_string($row->{claimant})
            && $row->{claimant} eq $id && _string($row->{response})
            && $row->{response} =~ /\A(?:answered|unconfirmed|skipped)\z/;
    }
}

sub _check_resources {
    my ($ops) = @_;
    my $resources = _scheduled_list($ops, 'resources') // return;
    my %seen;
    for my $row (@$resources) {
        die "Invalid shared resource\n"
            unless _record($row, qw(name capacity charged free))
            && _string($row->{name}) && $row->{name} =~ /[^\t\n\r ]/
            && !$seen{$row->{name}}++;
        for my $field (qw(capacity charged free)) {
            die "Invalid resource quantity\n"
                unless _nat($row->{$field}) && $row->{$field} <= 9223372036854775807;
        }
        # Subtract after checking the order to stay in the signed integer range.
        die "Inconsistent resource balance\n"
            unless $row->{charged} <= $row->{capacity}
            && $row->{free} == $row->{capacity} - $row->{charged};
    }
}

sub operations {
    my ($self) = @_;
    my $ops = _json_reply($self->_request('GET', '/api/v1/operations'))->{operations};
    die "Jobset gateway returned invalid operations\n"
        unless ref $ops eq 'HASH' && ($ops->{mode} // '') =~ /\A(?:local|remote|headless|scheduled)\z/
        && ref $ops->{machines} eq 'ARRAY';
    _check_jobsets($ops->{jobsets});
    for my $field (qw(evaluationSlots realizationSlots)) {
        die "Invalid operation limit\n"
            unless exists $ops->{$field} && (!defined $ops->{$field} || _nat($ops->{$field}));
    }
    my $topology = $ops->{topology};
    if (defined $topology) {
        die "Invalid execution topology\n"
            unless ref $topology eq 'HASH'
            && ($topology->{evaluation} // '') =~ /\A(?:tool|service|scheduled)\z/
            && ($topology->{realization} // '') =~ /\A(?:store|pool|worker|scheduled)\z/
            && ($topology->{placement} // '') =~ /\A(?:direct|reference|advisory|scheduled)\z/;
        $ops->{topology} = { map { $_ => $topology->{$_} } qw(evaluation realization placement) };
    }
    my %seen;
    for my $machine (@{$ops->{machines}}) {
        die "Invalid machine description\n"
            unless ref $machine eq 'HASH' && ($machine->{role} // '') =~ /\A(?:evaluation|realization)\z/
            && _nonblank_string($machine->{name}) && ref $machine->{systems} eq 'ARRAY'
            && !grep { !_nonblank_string($_) } @{$machine->{systems}};
        if ($topology) {
            die "Executor route conflicts with execution topology\n"
                if $machine->{role} eq 'evaluation' ? $topology->{evaluation} eq 'tool'
                    : $topology->{realization} =~ /\A(?:store|scheduled)\z/;
        }
        die "Duplicate machine name within a role\n" if $seen{$machine->{role}}{$machine->{name}}++;
        for my $field (qw(profiles slots inUse)) {
            die "Invalid machine capacity\n"
                unless exists $machine->{$field} && (!defined $machine->{$field} || _nat($machine->{$field}));
        }
    }
    _check_resources($ops);
    _check_realization_routes($ops);
    # Older peers mixed local tools with executor routes in the same array.
    # Their display names cannot tell us which entries represent executors.
    $ops->{machines} = [] unless $topology;
    return $ops;
}

sub trigger_jobset {
    my ($self, $project, $name, $force, $trigger_id, $parent) = @_;
    # A transport error can leave the trigger's outcome unconfirmed.
    my $body = {
        force => ($force ? JSON::MaybeXS::true : JSON::MaybeXS::false),
    };
    $body->{triggerId} = $trigger_id if defined $trigger_id;
    my $command = '/trigger';
    if (defined $parent) {
        die "Invalid restart request\n" unless !$force && _nonblank_string($trigger_id)
            && valid_restart_parent($parent);
        $command = '/restart';
        $body->{epoch} = $parent->{epoch};
        $body->{runId} = 0 + $parent->{id};
    }
    my $response = $self->_request('POST', _jobset_path($project, $name) . $command, $body);
    my $status = $response->code;
    if ($status == 400 || $status == 404 || $status == 409 || $status == 503) {
        my $error = _json_object($response);
        my $code = $error->{code} // '';
        return {status => 'unknown'} if $status == 404 && $code eq 'unknown_jobset';
        return {status => 'invalid_id'} if $status == 400
            && ($code eq 'trigger_id_required' || $code eq 'invalid_trigger_id');
        return {status => 'conflict'} if $status == 409 && $code eq 'trigger_conflict';
        return {status => 'disabled'} if $status == 409 && $code eq 'jobset_disabled';
        return {status => 'exhausted'} if $status == 503 && $code eq 'run_identity_exhausted';
    }
    _unexpected_status($response) unless $status == 202;
    my $result = _json_object($response);
    die "Jobset gateway returned an invalid trigger receipt\n"
        unless is_bool($result->{accepted}) && $result->{accepted}
        && _nat($result->{runId})
        && (!exists $result->{epoch} || (exists $result->{durable} && _epoch($result->{epoch})));
    die "Jobset gateway returned an invalid restart receipt\n"
        if defined $parent && (!exists $result->{durable} || !exists $result->{epoch} || !_epoch($result->{epoch})
            || $result->{epoch} eq $parent->{epoch} || compare_ids($result->{runId}, $parent->{id}) <= 0);
    if (exists $result->{durable}) {
        die "Jobset gateway returned an invalid durable trigger receipt\n"
            unless defined $trigger_id && !ref $trigger_id && $trigger_id =~ /[^\t\n\r ]/
            && !exists $result->{reused}
            && is_bool($result->{durable}) && $result->{durable} && is_bool($result->{replayed})
            && (!exists $result->{epoch} || _epoch($result->{epoch}));
        return {status => 'registered', runId => $result->{runId}, replayed => $result->{replayed},
            (exists $result->{epoch} ? (epoch => $result->{epoch}) : ())};
    }
    die "Jobset gateway returned an invalid local trigger receipt\n"
        unless !exists $result->{replayed} && is_bool($result->{reused}) && !exists $result->{epoch};
    return {status => 'accepted', runId => $result->{runId}, reused => $result->{reused}};
}

1;
