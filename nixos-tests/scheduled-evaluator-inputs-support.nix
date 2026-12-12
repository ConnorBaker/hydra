# Only the origin receives templates. A replica starts with an empty cache.
{ pkgs, state }:

{
  inputCache = templates: {
    virtualisation.writableStore = true;
    nix.package = pkgs.nix;
    nix.settings.experimental-features = [ "nix-command" ];
    environment.etc = pkgs.lib.mapAttrs' (
      rev: path: pkgs.lib.nameValuePair "comparison/${rev}.nix" { source = path; }
    ) templates;
    networking.firewall.allowedTCPPorts = [ 8000 ];
    systemd.services.comparison-inputs.serviceConfig.ExecStart =
      "${pkgs.lib.getExe pkgs.python3} -m http.server 8000 --bind 0.0.0.0 --directory /var/cache/comparison";
  };

  # Both paths must exist when the wrapper starts. The driver stops
  # input HTTP and verifies the daemon's copy before allowing real exec.
  beforeExec = ''
    test -f "''${!#}"
    test -f "$(<${state}/payload)"
    test -p ${state}/start
    IFS= read -r -t 90 decision <> ${state}/start
    test "$decision" = start
  '';
}
