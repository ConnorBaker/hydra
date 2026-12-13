package Hydra::Helper::JobsetGateway;

use strict;
use warnings;
use HTTP::Request;
use JSON::MaybeXS qw(decode_json encode_json is_bool);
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

sub _jobset_path {
    my ($project, $name) = @_;
    for my $segment ($project, $name) {
        die "Invalid jobset identity\n"
            if !defined $segment || ref $segment || $segment eq '' || $segment eq '.' || $segment eq '..';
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
    my $result = eval { decode_json($response->content) };
    die "Jobset gateway returned an invalid JSON object\n" unless ref $result eq 'HASH';
    # Each reply selects one operation result or a tagged error.
    my @tags = grep { exists $result->{$_} } qw(jobset jobsets accepted code);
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

sub _run_id {
    my ($id) = @_;
    return encode_json([$id]) =~ /\A\[(?:0|[1-9][0-9]*)\]\z/;
}

sub _status {
    my ($value) = @_;
    return ref $value eq 'HASH' && ($value->{status} // '') =~ /\A(?:pending|running|succeeded|failed|unconfirmed)\z/;
}

# Require a nonblank JSON string. Leave store-specific path checks to the adapter.
sub _nonblank_string {
    my ($value) = @_;
    return defined $value && !ref $value && encode_json([$value]) =~ /\A\["/ && $value =~ /\S/;
}

sub _check_run {
    my ($run) = @_;
    die "Jobset gateway returned an invalid run\n"
        unless _status($run) && _run_id($run->{id}) && _status($run->{evaluation})
        && defined $run->{source} && !ref $run->{source} && ref $run->{builds} eq 'ARRAY';
    for my $build (@{$run->{builds}}) {
        die "Jobset gateway returned an invalid build\n"
            unless _status($build) && ref $build->{selection} eq 'HASH'
            && ref $build->{selection}->{name} eq 'ARRAY' && defined $build->{selection}->{output};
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
            && _nonblank_string($publication->{destination})
            && is_bool($publication->{retained})
            && $publication->{retained} == defined $build->{outputPath};
    }
}

sub _jobset {
    my ($value) = @_;
    die "Jobset gateway returned an invalid jobset\n"
        unless ref $value eq 'HASH'
        && defined $value->{project} && !ref $value->{project} && length $value->{project}
        && defined $value->{name} && !ref $value->{name} && length $value->{name}
        && is_bool($value->{enabled});
    return $value;
}

sub list_jobsets {
    my ($self) = @_;
    my $result = _json_reply($self->_request('GET', '/api/v1/jobsets'));
    die "Jobset gateway returned an invalid jobset list\n" unless ref $result->{jobsets} eq 'ARRAY';
    for my $row (@{$result->{jobsets}}) {
        _jobset($row);
        die "Jobset gateway returned an invalid summary\n"
            unless exists $row->{runId} && (!defined $row->{runId} || _run_id($row->{runId}));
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
        unless exists $jobset->{latest} && defined $jobset->{source} && !ref $jobset->{source}
        && ref $jobset->{selections} eq 'ARRAY';
    _check_run($jobset->{latest}) if defined $jobset->{latest};
    return $jobset;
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
        && _run_id($result->{runId});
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
