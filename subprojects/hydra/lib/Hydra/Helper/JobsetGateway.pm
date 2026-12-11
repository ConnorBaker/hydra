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
    my ($self, $method, $path, $body, $allow_missing) = @_;
    my $request = HTTP::Request->new($method, $self->{origin} . $path);
    $request->header(Accept => 'application/json');
    if (defined $body) {
        $request->content_type('application/json');
        $request->content(encode_json($body));
    }
    my $response = $self->{ua}->request($request);
    return undef if $allow_missing && $response->code == 404;
    die "Jobset gateway returned HTTP " . $response->code . "\n" unless $response->is_success;
    # Keep the upstream response body out of errors returned to the web client.
    my $result = eval { decode_json($response->content) };
    die "Jobset gateway returned an invalid JSON object\n" unless ref $result eq 'HASH';
    return $result;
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
    my $result = $self->_request('GET', '/api/v1/jobsets', undef, 0);
    die "Jobset gateway returned an invalid jobset list\n" unless ref $result->{jobsets} eq 'ARRAY';
    return [map { _jobset($_) } @{$result->{jobsets}}];
}

sub read_jobset {
    my ($self, $project, $name) = @_;
    my $result = $self->_request('GET', _jobset_path($project, $name), undef, 1);
    return undef unless defined $result;
    my $jobset = _jobset($result->{jobset});
    die "Jobset gateway returned a different jobset\n"
        unless $jobset->{project} eq $project && $jobset->{name} eq $name;
    return $jobset;
}

sub trigger_jobset {
    my ($self, $project, $name, $force) = @_;
    # A transport error can leave the trigger's outcome unconfirmed.
    my $result = $self->_request('POST', _jobset_path($project, $name) . '/trigger', {
        force => ($force ? JSON::MaybeXS::true : JSON::MaybeXS::false),
    }, 0);
    die "Jobset gateway did not accept the trigger\n"
        unless is_bool($result->{accepted}) && $result->{accepted};
    return 1;
}

1;
