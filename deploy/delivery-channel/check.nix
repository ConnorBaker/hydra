{
  pkgs,
  leanRuntime,
  worker,
  channel,
}:
let
  interpreter = leanRuntime.interpreterFor [
    "lean-tests/NamedDelivery.lean"
    "lean-tests/DeliveryRoutes.lean"
  ];
in
pkgs.runCommand "hydra-delivery-channel-check" { } ''
  export NIX_CONF_DIR="$TMPDIR/conf" NIX_USER_CONF_FILES= XDG_CACHE_HOME="$TMPDIR/cache"
  mkdir -p "$NIX_CONF_DIR"
  export NIX_CONFIG='experimental-features = nix-command daemon-trust-override
  plugin-files =
  build-users-group =
  substituters =
  require-sigs = true'
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 180s \
    ${pkgs.python3}/bin/python3 ${./check.py} ${pkgs.lib.getExe channel} \
    ${pkgs.lib.getExe worker} ${pkgs.lib.getExe interpreter} \
    ${../../lean-tests/NamedDelivery.lean} ${../../lean-tests/DeliveryRoutes.lean} \
    ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.openssl.bin}/bin/openssl
  touch "$out"
''
