# Disposable output publisher on each controller. A separate uploader follows
# signed upload URLs to RustFS on the controller. The receiver reads via the niks3 proxy.
{ niks3, cachePort }:
{
  config,
  lib,
  pkgs,
  ...
}:

let
  state = "/run/scheduled-niks3";
  endpoint = "${config.networking.primaryIPAddress}:9000";
  bucket = "scheduled-outputs";
in
{
  imports = [ niks3.nixosModules.niks3 ];

  systemd.services.scheduled-niks3-keys = {
    serviceConfig = {
      Type = "oneshot";
      RemainAfterExit = true;
      User = "niks3";
      RuntimeDirectory = "scheduled-niks3";
      RuntimeDirectoryMode = "0700";
      UMask = "0077";
    };
    script = ''
      set -o pipefail
      cd ${state}
      randomHex() { od -An -v -tx1 -N "$1" /dev/urandom | tr -d ' \n'; }
      randomHex 32 > token
      randomHex 10 > access
      randomHex 20 > secret
      printf 'RUSTFS_ACCESS_KEY=%s\nRUSTFS_SECRET_KEY=%s\n' "$(cat access)" "$(cat secret)" > storage.env
      ${pkgs.nix}/bin/nix key generate-secret --key-name outputs > signing
      ${pkgs.nix}/bin/nix key convert-secret-to-public < signing > public
    '';
  };

  networking.firewall.allowedTCPPorts = [ 9000 ];
  services.rustfs = {
    enable = true;
    environmentFile = "${state}/storage.env";
    settings = {
      RUSTFS_ADDRESS = endpoint;
      RUSTFS_CONSOLE_ENABLE = "false";
    };
  };
  systemd.services.rustfs = {
    wantedBy = lib.mkForce [ ];
    requires = [ "scheduled-niks3-keys.service" ];
    after = [ "scheduled-niks3-keys.service" ];
  };
  systemd.services.scheduled-niks3-bucket = {
    requires = [ "rustfs.service" ];
    after = [ "rustfs.service" ];
    serviceConfig = {
      Type = "oneshot";
      RemainAfterExit = true;
      User = "niks3";
    };
    environment.AWS_EC2_METADATA_DISABLED = "true";
    environment.S3_ENDPOINT_URL = "http://${endpoint}";
    script = ''
      export AWS_ACCESS_KEY_ID AWS_SECRET_ACCESS_KEY
      AWS_ACCESS_KEY_ID="$(cat ${state}/access)"
      AWS_SECRET_ACCESS_KEY="$(cat ${state}/secret)"
      ${pkgs.s5cmd}/bin/s5cmd mb s3://${bucket}
    '';
  };

  # Start on demand after the scheduled builds and their local GC checks.
  systemd.sockets.niks3.wantedBy = lib.mkForce [ ];
  systemd.services.niks3 = {
    wantedBy = lib.mkForce [ ];
    requires = [ "scheduled-niks3-bucket.service" ];
    after = [ "scheduled-niks3-bucket.service" ];
  };
  services.niks3 = {
    enable = true;
    httpAddr = "0.0.0.0:${toString cachePort}";
    database.createLocally = true;
    gc.enable = false;
    readProxy.enable = true;
    apiTokenFile = "${state}/token";
    signKeyFiles = [ "${state}/signing" ];
    s3 = {
      inherit endpoint bucket;
      useSSL = false;
      accessKeyFile = "${state}/access";
      secretKeyFile = "${state}/secret";
    };
  };
  environment.systemPackages = [ config.services.niks3.package ];
}
