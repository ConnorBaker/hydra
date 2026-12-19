{
  pkgs,
  leanRuntime,
}:
let
  locations = import ./ingress.nix "@gateway@";
  frontend = pkgs.writeText "hydra-cloud-locations.conf" (
    pkgs.lib.concatStringsSep "\n" (
      pkgs.lib.mapAttrsToList (
        path: rule:
        let
          directive = if rule ? proxyPass then "proxy_pass ${rule.proxyPass}" else "return ${rule.return}";
        in
        "location ${path} { ${directive}; }"
      ) locations
    )
  );
  bundle = import ./package.nix {
    inherit pkgs;
    writer = "db.example.invalid";
    executor = "10.12.0.4";
  };
in
pkgs.runCommand "hydra-managed-cloud-check"
  {
    nativeBuildInputs = [
      pkgs.haproxy
      pkgs.nginx
      pkgs.postgresql
      pkgs.python3
      pkgs.sqlite
    ];
  }
  ''
    python3 -I ${./check.py} \
      ${pkgs.lib.getExe leanRuntime.components.hydra-web-gateway} \
      ${pkgs.lib.getExe leanRuntime.components.hydra-lean-evaluator} \
      ${../../lean-tests/compute/PostgresPromotion.py} \
      ${bundle} ${frontend}
    touch "$out"
  ''
