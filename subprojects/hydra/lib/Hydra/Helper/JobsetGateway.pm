package Hydra::Helper::JobsetGateway;

use strict;
use warnings;
use HTTP::Request;
use JSON::MaybeXS qw(encode_json is_bool);
use JSON::PP ();
use LWP::UserAgent;
use URI;
use URI::Escape qw(uri_escape_utf8);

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

sub _route_name {
    my ($name) = @_;
    return defined $name && !ref $name && $name =~ /[^\t\n\r ]/
        && $name ne '.' && $name ne '..' && index($name, '/') == -1;
}

sub _jobset_path {
    my ($project, $name) = @_;
    for my $segment ($project, $name) {
        die "Invalid jobset identity\n"
            unless _route_name($segment);
    }
    return '/api/v1/jobsets/' . uri_escape_utf8($project) . '/' . uri_escape_utf8($name);
}

sub _request {
    my ($self, $method, $path, $body) = @_;
    my $request = HTTP::Request->new($method, $self->{origin} . $path);
    $request->header(Accept => 'application/json');
    if (defined $body) {
        $request->content_type('application/json');
        $request->content(encode_json($body));
    }
    return $self->{ua}->request($request);
}

sub _json_object {
    my ($response) = @_;
    # Keep the upstream response body out of errors returned to the web client.
    # JSON::XS can turn an oversized integer into a string, indistinguishable
    # from a quoted epoch. Keep such numbers distinct from strings.
    my $result = eval { JSON::PP->new->utf8->allow_bignum->decode($response->content) };
    die "Jobset gateway returned an invalid JSON object\n" unless ref $result eq 'HASH';
    # Each reply selects one operation result or a tagged error.
    my @tags = grep { exists $result->{$_} } qw(jobset jobsets runs run accepted code);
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
        && ($value->{status} // '') =~ /\A(?:pending|running|succeeded|failed|unconfirmed)\z/;
}

sub _check_selections {
    my ($selections) = @_;
    my %seen;
    for my $selection (@$selections) {
        die "Jobset gateway returned an invalid selection\n"
            unless ref $selection eq 'HASH' && ref $selection->{name} eq 'ARRAY'
            && @{$selection->{name}} && !grep({ !_string($_) || !length $_ } @{$selection->{name}})
            && _string($selection->{output}) && $selection->{output} =~ /[^\t\n\r ]/
            && $selection->{output} ne '*' && $selection->{output} !~ /[,^#]/;
        # Preserve segment boundaries, including dots inside a segment.
        my $key = encode_json([$selection->{name}, $selection->{output}]);
        die "Jobset gateway returned a duplicate selection\n" if $seen{$key}++;
    }
    return \%seen;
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
            && (!defined $step->{elapsedMs} || _nat($step->{elapsedMs}));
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
        && _string($run->{source}) && ref $run->{builds} eq 'ARRAY';
    for my $build (@{$run->{builds}}) {
        die "Jobset gateway returned an invalid build\n"
            unless _status($build) && _string($build->{derivationPath}) && _optional_strings($build, 'worker');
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
        && _string($value->{project}) && _route_name($value->{project})
        && _string($value->{name}) && _route_name($value->{name})
        && is_bool($value->{enabled});
    return $value;
}

sub list_jobsets {
    my ($self) = @_;
    my $result = _json_reply($self->_request('GET', '/api/v1/jobsets'));
    die "Jobset gateway returned an invalid jobset list\n" unless ref $result->{jobsets} eq 'ARRAY';
    my %seen;
    for my $row (@{$result->{jobsets}}) {
        _jobset($row);
        my $key = encode_json([$row->{project}, $row->{name}]);
        die "Jobset gateway returned a duplicate jobset\n" if $seen{$key}++;
        die "Jobset gateway returned an invalid summary\n"
            unless exists $row->{runId} && (!defined $row->{runId} || _nat($row->{runId}));
    }
    return $result->{jobsets};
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
        && (!defined $jobset->{epoch} || _epoch($jobset->{epoch}))
        && ref $jobset->{selections} eq 'ARRAY';
    _check_selections($jobset->{selections});
    _check_run($jobset->{latest}) if defined $jobset->{latest};
    return $jobset;
}

sub _history_reply {
    my ($self, $project, $name, $suffix, $absent) = @_;
    my $path = _jobset_path($project, $name) . '/runs' . $suffix;
    my $response = $self->_request('GET', $path);
    return undef if $response->code == 404 && (_json_object($response)->{code} // '') eq $absent;
    my $result = _json_reply($response);
    die "Jobset gateway returned a different jobset\n"
        unless _string($result->{project}) && _string($result->{name})
        && $result->{project} eq $project && $result->{name} eq $name;
    return $result;
}

sub read_history {
    my ($self, $project, $name) = @_;
    my $history = $self->_history_reply($project, $name, '', 'unknown_jobset') // return undef;
    die "Jobset gateway returned an invalid history\n" unless ref $history->{runs} eq 'ARRAY';
    my $previous;
    for my $handle (@{$history->{runs}}) {
        die "Jobset gateway returned an invalid run handle\n"
            unless ref $handle eq 'HASH' && _nat($handle->{id})
            && (!defined $handle->{epoch} || _epoch($handle->{epoch}));
        die "Jobset gateway returned an unordered history\n"
            if defined $previous && $handle->{id} <= $previous;
        $previous = $handle->{id};
    }
    return $history;
}

sub read_run {
    my ($self, $project, $name, $epoch, $id) = @_;
    die "Invalid run identity\n"
        unless defined $epoch && !ref $epoch && $epoch =~ /\A[1-9][0-9]{0,39}\z/
        && defined $id && !ref $id && $id =~ /\A(?:0|[1-9][0-9]*)\z/;
    my $detail = $self->_history_reply($project, $name, "/$epoch/$id", 'unknown_run') // return undef;
    die "Jobset gateway returned a different run\n"
        unless _epoch($detail->{epoch}) && $detail->{epoch} eq $epoch
        && ref $detail->{run} eq 'HASH'
        && ref $detail->{selections} eq 'ARRAY';
    my $selected = _check_selections($detail->{selections});
    my $builds = _check_run($detail->{run});
    my $observed = $detail->{run}->{id};
    die "Jobset gateway returned a different run\n" unless $observed eq $id;
    # A historical reply carries the selections at submission. The ordinary
    # jobset page can instead show current settings beside an older run.
    die "Jobset gateway returned an unselected build\n" if grep { !$selected->{$_} } keys %$builds;
    return $detail;
}

sub trigger_jobset {
    my ($self, $project, $name, $force, $trigger_id) = @_;
    # A transport error can leave the trigger's outcome unconfirmed.
    my $body = {
        force => ($force ? JSON::MaybeXS::true : JSON::MaybeXS::false),
    };
    $body->{triggerId} = $trigger_id if defined $trigger_id;
    my $response = $self->_request('POST', _jobset_path($project, $name) . '/trigger', $body);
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
        && _nat($result->{runId});
    if (exists $result->{durable}) {
        die "Jobset gateway returned an invalid durable trigger receipt\n"
            unless defined $trigger_id && !ref $trigger_id && $trigger_id =~ /[^\t\n\r ]/
            && !exists $result->{reused}
            && is_bool($result->{durable}) && $result->{durable} && is_bool($result->{replayed});
        return {status => 'registered', runId => $result->{runId}, replayed => $result->{replayed}};
    }
    die "Jobset gateway returned an invalid local trigger receipt\n"
        unless !exists $result->{replayed} && is_bool($result->{reused});
    return {status => 'accepted', runId => $result->{runId}, reused => $result->{reused}};
}

1;
