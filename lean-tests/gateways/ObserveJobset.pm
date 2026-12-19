package ObserveJobset;
use strict;
use warnings;
use Hydra::Helper::JobsetGateway;
use JSON::PP qw(encode_json);

# Fixture only. Let the real client request, decode and validate each reply.
my $new = \&Hydra::Helper::JobsetGateway::new;
no warnings 'redefine';
*Hydra::Helper::JobsetGateway::new = sub {
    my $client = $new->(@_);
    $client->{ua}->add_handler(response_done => sub {
        my ($response) = @_;
        my $request = $response->request;
        open my $log, '>>', "$ENV{HYDRA_DATA}/gateway.jsonl" or die $!;
        print $log encode_json([$request->method, $request->uri->as_string, $request->content,
                                0 + $response->code, $response->content]), "\n";
        close $log or die $!;
        return;
    });
    return $client;
};
1;
