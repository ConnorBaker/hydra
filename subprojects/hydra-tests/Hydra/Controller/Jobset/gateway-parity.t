# HARNESS-NO-PRELOAD
use strict;
use warnings;
use File::Temp qw(tempdir);
use Test::More;
use HTTP::Request::Common qw(GET HEAD POST);
use HTTP::Response;
use JSON::MaybeXS qw(encode_json decode_json);
use MIME::Base64 qw(encode_base64url);

BEGIN {
    $ENV{HYDRA_DATA} = tempdir(CLEANUP => 1);
    mkdir "$ENV{HYDRA_DATA}/www" or die $!;
    delete $ENV{HYDRA_WEB_PUBLIC_ORIGIN};
    $ENV{HYDRA_JOBSET_GATEWAY_ONLY} = 1;
    $ENV{HYDRA_JOBSET_GATEWAY_ENDPOINT} = 'http://localhost';
}
use Catalyst::Test 'Hydra';

my $realized_hash = '0123456789abcdfghijklmnpqrsvwxyz';
my $missing_hash  = 'zyxwvsrqpnmlkjihgfdcba9876543210';
my $sel = { name => ['ci', 'job'], output => 'out' };
my $sel_tok = encode_base64url(encode_json([$sel->{name}, $sel->{output}]));
my $job_tok = encode_base64url(encode_json($sel->{name}));
my @requests;
our $force_unsupported = 0;
my %projects = (
    empty => {
        name => 'empty', displayName => 'Empty Project', description => 'Zero jobsets',
        homepage => 'https://example.invalid', owner => 'ops',
        visible => JSON::MaybeXS::true, enabled => JSON::MaybeXS::true, jobsets => [],
    },
);

no warnings 'redefine';
local *Hydra::Helper::JobsetGateway::_request = sub {
    my ($self, $method, $path, $body) = @_;
    push @requests, "$method $path";
    if ($force_unsupported) {
        return HTTP::Response->new(501, '', [], encode_json({ code => 'unsupported_parity', error => 'unsupported' }));
    }
    if ($method eq 'GET' && $path eq '/api/v1/jobsets') {
        return HTTP::Response->new(200, '', [], encode_json({
            jobsets => [{ project => 'demo', name => 'main', enabled => JSON::MaybeXS::true, runId => 1, epoch => '42' }],
        }));
    }
    if ($method eq 'GET' && $path eq '/api/v1/projects') {
        return HTTP::Response->new(200, '', [], encode_json({ projects => [values %projects] }));
    }
    if ($method eq 'GET' && $path =~ m{\A/api/v1/projects/([^/]+)\z}) {
        my $p = $projects{$1};
        return HTTP::Response->new(404, '', [], encode_json({ code => 'not_found', error => 'missing' })) unless $p;
        return HTTP::Response->new(200, '', [], encode_json({ projectInfo => $p }));
    }
    if ($method eq 'POST' && $path =~ m{\A/api/v1/projects/([^/]+)\z}) {
        return HTTP::Response->new(200, '', [], encode_json({ control => { message => "saved $1", affected => 1 } }));
    }
    if ($method eq 'POST' && $path =~ m{\A/api/v1/projects/([^/]+)/delete\z}) {
        return HTTP::Response->new(200, '', [], encode_json({ control => { message => "deleted $1", affected => 1 } }));
    }
    if ($method eq 'GET' && $path =~ m{\A/api/v1/projects/[^/]+/channels\z}) {
        return HTTP::Response->new(200, '', [], encode_json({ channels => [] }));
    }
    if ($method eq 'GET' && $path eq '/api/v1/jobsets/demo/main/config') {
        return HTTP::Response->new(200, '', [], encode_json({
            jobsetConfig => { project => 'demo', name => 'main', enabled => JSON::MaybeXS::true, source => '/src', selections => [$sel] },
        }));
    }
    if ($method eq 'POST' && $path =~ m{\A/api/v1/jobsets/demo/main/(?:config|clone|delete)\z}) {
        return HTTP::Response->new(200, '', [], encode_json({ control => { message => 'ok', affected => 1 } }));
    }
    if ($method eq 'GET' && $path eq '/api/v1/jobsets/demo/main/evaluated-jobs') {
        return HTTP::Response->new(200, '', [], encode_json({
            evaluatedJobs => [{ name => ['ci', 'extra'], outputs => ['out'], selected => JSON::MaybeXS::false }],
        }));
    }
    if ($method eq 'GET' && $path eq '/api/v1/jobsets/demo/main/channels') {
        return HTTP::Response->new(200, '', [], encode_json({ channels => [] }));
    }
    if ($method eq 'GET' && $path =~ m{\A/api/v1/jobsets/demo/main/jobs/[^/]+/constituents\z}) {
        return HTTP::Response->new(200, '', [], encode_json({
            constituents => { project => 'demo', name => 'main', aggregate => ['ci', 'job'], constituents => [] },
        }));
    }
    if ($method eq 'GET' && $path =~ m{\A/api/v1/jobsets/demo/main/jobs/[^/]+/analytics\z}) {
        return HTTP::Response->new(200, '', [], encode_json({
            analytics => { project => 'demo', name => 'main', job => ['ci', 'job'], points => [] },
        }));
    }
    if ($method eq 'GET' && $path eq '/api/v1/jobsets/demo/main/runs/42/1/diagnostics') {
        return HTTP::Response->new(200, '', [], encode_json({
            diagnostics => { project => 'demo', name => 'main', epoch => '42', id => 1, status => 'pending', pendingReasons => ['awaitingEvaluator'] },
        }));
    }
    if ($method eq 'GET' && $path =~ m{\A/api/v1/compare/runs/}) {
        return HTTP::Response->new(200, '', [], encode_json({
            comparison => {
                baseProject => 'demo', baseName => 'main', baseEpoch => '42', baseId => 1,
                targetProject => 'other', targetName => 'alt', targetEpoch => '42', targetId => 2,
                sameSource => JSON::MaybeXS::false, diffs => [],
            },
        }));
    }
    if ($method eq 'GET' && $path =~ m{\A/api/v1/compare/steps/}) {
        return HTTP::Response->new(200, '', [], encode_json({ stepComparison => { deltas => [] } }));
    }
    if ($method eq 'GET' && $path =~ m{\A/api/v1/jobsets/demo/main/steps/42/1/}) {
        return HTTP::Response->new(200, '', [], encode_json({
            stepProgress => { project => 'demo', name => 'main', epoch => '42', id => 1, selection => $sel, live => JSON::MaybeXS::true, activities => [] },
        }));
    }
    if ($method eq 'GET' && $path =~ m{\A/api/v1/jobsets/demo/main/dependencies/42/1/}) {
        return HTTP::Response->new(200, '', [], encode_json({
            dependencies => { project => 'demo', name => 'main', epoch => '42', runId => 1, selection => $sel, derivationPath => '/nix/store/a.drv', direct => [], transitive => [], dynamic => [], runtimeReferences => [], reverseLinks => [] },
        }));
    }
    if ($method eq 'GET' && $path =~ m{\A/api/v1/jobsets/demo/main/reproduction/42/1/}) {
        return HTTP::Response->new(200, '', [], encode_json({
            reproduction => { project => 'demo', name => 'main', epoch => '42', runId => 1, selection => $sel, derivationPath => '/nix/store/a.drv', command => 'nix-store --realise /nix/store/a.drv' },
        }));
    }
    if ($method eq 'GET' && $path =~ m{\A/api/v1/jobsets/demo/main/products/42/1/}) {
        return HTTP::Response->new(200, '', [], encode_json({ products => [] }));
    }
    if ($method eq 'POST' && $path =~ m{\A/api/v1/jobsets/demo/main/builds/42/1/.+/control\z}) {
        return HTTP::Response->new(200, '', [], encode_json({ control => { message => 'controlled', affected => 1 } }));
    }
    if ($method eq 'GET' && $path eq '/api/v1/queue') {
        return HTTP::Response->new(200, '', [], encode_json({
            globalQueue => { paused => JSON::MaybeXS::false, entries => [], workers => [] },
        }));
    }
    if ($method eq 'GET' && $path eq '/api/v1/cache/nix-cache-info') {
        return HTTP::Response->new(200, '', [], encode_json({
            cacheInfo => { storeDir => '/nix/store', wantMassQuery => JSON::MaybeXS::true, priority => 30 },
        }));
    }
    if ($method eq 'GET' && $path eq "/api/v1/cache/narinfo/$realized_hash") {
        return HTTP::Response->new(200, '', [], encode_json({
            narInfo => {
                storeHash => $realized_hash, storePath => "/nix/store/$realized_hash-out",
                narHash => 'sha256:0000000000000000000000000000000000000000000000000000',
                narSize => 42, compression => 'none', references => [], deriver => 'a.drv',
            },
        }));
    }
    if ($method eq 'GET' && $path eq "/api/v1/cache/narinfo/$missing_hash") {
        return HTTP::Response->new(404, '', [], encode_json({ code => 'not_found', error => 'missing' }));
    }
    if ($method eq 'GET' && $path eq '/api/v1/admin') {
        return HTTP::Response->new(200, '', [], encode_json({
            admin => { evaluationsPaused => JSON::MaybeXS::false, accounts => [], clearedQueueCount => 0 },
        }));
    }
    if ($method eq 'POST' && $path =~ m{\A/api/v1/admin/}) {
        return HTTP::Response->new(200, '', [], encode_json({ control => { message => 'admin ok', affected => 1 } }));
    }
    return HTTP::Response->new(404, '', [], encode_json({ code => 'not_found', error => "unhandled $method $path" }));
};

sub get_json {
    my ($path) = @_;
    my $res = request(GET("http://localhost$path", Accept => 'application/json'));
    is($res->code, 200, "GET $path -> 200");
    return decode_json($res->content);
}

sub post_json {
    my ($path, $body) = @_;
    my $req = POST("http://localhost$path",
        Referer => 'http://localhost/',
        Accept => 'application/json',
        Content_Type => 'application/json',
        Content => encode_json($body),
    );
    return request($req);
}

# Non-empty project uses single list_jobsets call; zero-jobset project falls back to read_project.
@requests = ();
is(request(GET('http://localhost/project/demo', Accept => 'text/html'))->code, 200, 'non-empty project ok');
is_deeply(\@requests, ['GET /api/v1/jobsets'], 'non-empty project performs single read');

@requests = ();
my $empty_html = request(GET('http://localhost/project/empty', Accept => 'text/html'))->decoded_content;
like($empty_html, qr/Empty Project/, 'zero-jobset project renders display name');
like($empty_html, qr/Zero jobsets/, 'zero-jobset project renders description');
like($empty_html, qr/no configured jobsets/, 'zero-jobset message shown');
is_deeply(\@requests, ['GET /api/v1/jobsets', 'GET /api/v1/projects/empty'], 'zero-jobset fallback');

# nix-cache-info and scoped narinfo (with URL: nar/...)
my $cache_info = request(GET('http://localhost/nix-cache-info'));
is($cache_info->code, 200, 'nix-cache-info 200');
like($cache_info->content, qr/StoreDir: \/nix\/store/, 'nix-cache-info store dir');
is(request(POST('http://localhost/nix-cache-info', Referer => 'http://localhost/'))->code, 405, 'nix-cache-info read-only');

my $nar_ok = request(GET("http://localhost/$realized_hash.narinfo"));
is($nar_ok->code, 200, 'realized narinfo 200');
like($nar_ok->content, qr/StorePath: \/nix\/store\/\Q$realized_hash\E-out/, 'narinfo store path');
like($nar_ok->content, qr/URL: nar\/\Q$realized_hash\E-out/, 'narinfo URL line');
like($nar_ok->content, qr/NarSize: 42/, 'narinfo size');
my $nar_miss = request(GET("http://localhost/$missing_hash.narinfo"));
is($nar_miss->code, 404, 'unrealized narinfo 404');

# XSRF and 405 read-only enforcement on parity routes
my $bad_origin = POST('http://localhost/gateway/admin',
    Referer => 'https://evil.invalid/',
    Content_Type => 'application/json',
    Content => encode_json({ action => 'pause', paused => JSON::MaybeXS::true }),
);
is(request($bad_origin)->code, 403, 'parity POST enforces same-origin');
is(post_json('/gateway/queue', {})->code, 405, 'read-only /gateway/queue rejects POST');
is(post_json('/gateway/projects', {})->code, 405, 'read-only /gateway/projects rejects POST');

# Input validation -> 400 (never 500 or XSS)
is(post_json('/gateway/projects/xss', { displayName => 'X', homepage => 'javascript:alert(1)' })->code, 400, 'reject javascript homepage');
is(request(GET('http://localhost/gateway/compare/runs', Accept => 'application/json'))->code, 400, 'missing compare params -> 400');
is(post_json("/gateway/builds/demo/main/42/1/$sel_tok", { action => 'reprioritize', priority => 'abc' })->code, 400, 'non-numeric priority -> 400');

# All parity GET views
is(scalar @{get_json('/gateway/projects')->{projects}}, 1, 'projects list');
is(get_json('/gateway/projects/empty')->{project}{name}, 'empty', 'project detail');
is(get_json('/gateway/jobsets/demo/main/config')->{config}{name}, 'main', 'jobset config');
is(get_json('/gateway/jobsets/demo/main/config')->{evaluatedJobs}[0]{selected}, JSON::MaybeXS::false, 'unselected evaluated job exposed');
is(get_json("/gateway/jobsets/demo/main/jobs/$job_tok")->{constituents}{name}, 'main', 'constituents');
is(get_json('/gateway/runs/demo/main/42/1/diagnostics')->{diagnostics}{status}, 'pending', 'diagnostics');
is(get_json('/gateway/compare/runs?baseProject=demo&baseJobset=main&baseEpoch=42&baseId=1&targetProject=other&targetJobset=alt&targetEpoch=42&targetId=2')->{comparison}{targetProject}, 'other', 'cross-jobset run compare');
is(get_json("/gateway/compare/steps?baseProject=demo&baseJobset=main&baseEpoch=42&baseId=1&baseSel=$sel_tok&targetProject=other&targetJobset=alt&targetEpoch=42&targetId=2&targetSel=$sel_tok")->{stepComparison}{deltas} ? 1 : 0, 1, 'step compare');
is(get_json("/gateway/builds/demo/main/42/1/$sel_tok")->{reproduction}{derivationPath}, '/nix/store/a.drv', 'build parity');
is(get_json('/gateway/queue')->{globalQueue}{paused}, JSON::MaybeXS::false, 'global queue');
is(get_json('/gateway/admin')->{admin}{clearedQueueCount}, 0, 'admin status');

# Unsupported backend mapped to 501 (never leaked inside 200)
{
    local $force_unsupported = 1;
    is(request(GET("http://localhost/gateway/jobsets/demo/main/jobs/$job_tok", Accept => 'application/json'))->code, 501, 'job_insights 501');
    is(request(GET("http://localhost/gateway/builds/demo/main/42/1/$sel_tok", Accept => 'application/json'))->code, 501, 'build_parity 501');
    is(request(GET("http://localhost/$realized_hash.narinfo"))->code, 501, 'narinfo 501 when unsupported');
}

# Parity POST controls
is(post_json('/gateway/projects/newproj', { displayName => 'New', homepage => 'https://example.invalid' })->code, 200, 'upsert project');
is(post_json('/gateway/projects/newproj', { action => 'delete' })->code, 200, 'delete project');
is(post_json('/gateway/jobsets/demo/main/config', { source => '/src', selections => [$sel] })->code, 200, 'update jobset config');
is(post_json('/gateway/jobsets/demo/main/config', { action => 'clone', targetName => 'copy' })->code, 200, 'clone jobset');
is(post_json('/gateway/jobsets/demo/main/config', { action => 'delete' })->code, 200, 'delete jobset');
is(post_json("/gateway/builds/demo/main/42/1/$sel_tok", { action => 'reprioritize', priority => 10 })->code, 200, 'reprioritize build');
is(post_json("/gateway/builds/demo/main/42/1/$sel_tok", { action => 'cancel' })->code, 200, 'cancel build');
is(post_json('/gateway/admin', { action => 'pause', paused => JSON::MaybeXS::true })->code, 200, 'pause evaluations');
is(post_json('/gateway/admin', { action => 'clear_queue' })->code, 200, 'clear queue');
is(post_json('/gateway/admin', { action => 'upsert_account', account => { username => 'alice', roles => ['admin'] } })->code, 200, 'upsert account');
is(post_json('/gateway/admin', { action => 'delete_account', username => 'alice' })->code, 200, 'delete account');

# Public-origin deployments require HYDRA_GATEWAY_ADMIN_TOKEN for mutating /gateway/* POSTs
{
    local $ENV{HYDRA_WEB_PUBLIC_ORIGIN} = 'http://localhost';
    local $ENV{HYDRA_GATEWAY_ADMIN_TOKEN} = 'secret-admin-token-42';
    is(request(POST('http://localhost/gateway/admin',
        Referer => 'http://localhost/',
        Content_Type => 'application/json',
        Content => encode_json({ action => 'pause', paused => JSON::MaybeXS::true }),
    ))->code, 403, 'public-origin parity POST rejects missing admin token');
    is(request(POST('http://localhost/gateway/admin',
        Referer => 'http://localhost/',
        'X-Hydra-Admin-Token' => 'wrong-token',
        Content_Type => 'application/json',
        Content => encode_json({ action => 'pause', paused => JSON::MaybeXS::true }),
    ))->code, 403, 'public-origin parity POST rejects wrong admin token');
    is(request(POST('http://localhost/gateway/admin',
        Referer => 'http://localhost/',
        'X-Hydra-Admin-Token' => 'secret-admin-token-42',
        Content_Type => 'application/json',
        Content => encode_json({ action => 'pause', paused => JSON::MaybeXS::true }),
    ))->code, 200, 'public-origin parity POST accepts matching admin token');
}

done_testing;
