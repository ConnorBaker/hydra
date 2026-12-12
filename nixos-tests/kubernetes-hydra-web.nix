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
  replacements = {
    pgTimeouts = lib.concatStringsSep "\\\\n" pgTimeouts;
    web = lib.getExe web;
    curl = lib.getExe pkgs.curl;
    bash = lib.getExe pkgs.bash;
    psql = "${pkgs.postgresql_17}/bin/psql";
    socat = lib.getExe pkgs.socat;
    jq = lib.getExe pkgs.jq;
    imageRef = "${image.imageName}:${image.imageTag}";
  };
in
{
  inherit image;
  imageRef = "${image.imageName}:${image.imageTag}";
  python = builtins.replaceStrings (map (key: "@${key}@") (
    builtins.attrNames replacements
  )) (builtins.attrValues replacements) (builtins.readFile ./kubernetes-hydra-web.py);
}
