{
  pkgs,
  tribuchet,
  transfer,
}:

let
  source = file: builtins.path { path = "${tribuchet}/crates/tribuchet/src/${file}"; };
  # Keep the CLI, manifest, frame storage and Cargo lock identical. Replace
  # only the two pack modules, without the upstream hub or worker.
  upstream = transfer.overrideAttrs (previous: {
    postPatch = (previous.postPatch or "") + ''
      cp ${source "chunker.rs"} src/chunker.rs
      mkdir src/nar
      cp ${source "nar/pack.rs"} src/nar/pack.rs
      echo 'pub mod pack;' > src/nar.rs
      cp ${./adapter.rs} src/adapter.rs
      substituteInPlace src/lib.rs --replace-fail 'mod chunker;' 'include!("adapter.rs");'
    '';
  });
in
pkgs.runCommand "tribuchet-transfer-comparison" { } ''
  ${pkgs.python3}/bin/python3 ${./comparison.py} \
    ${pkgs.nix}/bin/nix-store ${pkgs.lib.getExe transfer} ${pkgs.lib.getExe upstream}
  touch "$out"
''
