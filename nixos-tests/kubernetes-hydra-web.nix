{
  pkgs,
  web,
  pgTimeouts,
}:

let
  inherit (pkgs) lib;
  image = pkgs.dockerTools.buildLayeredImage {
    name = "hydra-cluster-web";
    tag = "fixture";
    contents = [
      web
      pkgs.curl
      pkgs.bash
      pkgs.socat
      pkgs.postgresql_17
      pkgs.dockerTools.fakeNss
    ];
  };
  imageRef = "${image.imageName}:${image.imageTag}";
  tools = {
    web = lib.getExe web;
    curl = lib.getExe pkgs.curl;
    bash = lib.getExe pkgs.bash;
    socat = lib.getExe pkgs.socat;
  };
  replacements = {
    webValues = builtins.toJSON {
      image = imageRef;
      inherit tools pgTimeouts;
    };
    inherit (tools) curl;
    psql = "${pkgs.postgresql_17}/bin/psql";
  };
in
{
  inherit image imageRef;
  python = builtins.replaceStrings (map (key: "@${key}@") (
    builtins.attrNames replacements
  )) (builtins.attrValues replacements) (builtins.readFile ./kubernetes-hydra-web.py);
}
