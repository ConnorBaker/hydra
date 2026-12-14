package Hydra::Script::Server;
use Moose;
use Pod::Usage qw(pod2usage);
use namespace::autoclean;

extends 'CatalystX::Script::Server::Starman';

# Starman prints its own module documentation. Use the Hydra script's
# synopsis and keep Starman's help exit status.
sub print_usage_text {
    pod2usage(-verbose => 1, -exitval => 1);
}

# When systemd socket activation is in use, swap Starman's Net::Server
# personality to one that adopts the passed-in file descriptors.
# This is equivalent to https://github.com/miyagawa/Starman/pull/156;
# once that is merged and released, this block can be removed.
before 'run' => sub {
    if ($ENV{LISTEN_FDS}) {
        require Net::Server::Systemd::PreFork;
        @Starman::Server::ISA = qw(Net::Server::Systemd::PreFork);
    }
};

1;
