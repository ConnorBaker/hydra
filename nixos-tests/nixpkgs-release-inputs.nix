{ pkgs }:
let
  revision = rev: hash: {
    inherit rev;
    shortRev = builtins.substring 0 12 rev;
    source = pkgs.fetchFromGitHub {
      owner = "NixOS";
      repo = "nixpkgs";
      inherit rev hash;
    };
  };
in
{
  # The later release-26.11 merge has the earlier revision as its first parent.
  earlier = revision "cb426f0cdcffaae95cf5c64330371880c16b0243" "sha256-g8pqs+upAnphW2s/0BeNQDsbQIUzGcyo/u7b1imgDPE=";
  later = revision "c8885d2a398f53541d10ffc942829889bb43c941" "sha256-XLk/3XG8HewsCup96zvoSelliDgIY5J/uQJTBHFRLLk=";
}
