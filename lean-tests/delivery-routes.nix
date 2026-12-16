{
  pkgs,
  leanRuntime,
  narTransfer,
}:

let
  interpreter = leanRuntime.interpreterFor [
    "lean-tests/NamedDelivery.lean"
    "lean-tests/DeliveryRoutes.lean"
  ];
in
pkgs.runCommand "hydra-delivery-routes" { } ''
  export NIX_CONF_DIR="$TMPDIR/conf" NIX_USER_CONF_FILES= XDG_CACHE_HOME="$TMPDIR/cache"
  mkdir -p "$NIX_CONF_DIR"
  export NIX_CONFIG='experimental-features = nix-command
  plugin-files =
  build-users-group =
  substituters =
  download-attempts = 1'
  for route in direct local; do
    ${pkgs.coreutils}/bin/timeout --kill-after=5s 240s \
      ${pkgs.python3}/bin/python3 ${./DeliveryRoutes.py} ${pkgs.lib.getExe interpreter} \
      ${./NamedDelivery.lean} ${./DeliveryRoutes.lean} ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store \
      ${pkgs.lib.getExe narTransfer} "$TMPDIR/$route" "$route"
  done
  cmp "$TMPDIR/direct/selection" "$TMPDIR/local/selection"
  touch "$out"
''
