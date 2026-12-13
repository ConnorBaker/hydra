{ pkgs, interface }:
pkgs.runCommand "check-hydra-lean-interface-client" { allowedReferences = [ ]; } ''
  cd "$TMPDIR"
  unset LEAN_SRC_PATH
  export LEAN_PATH="${interface}/lib/lean"
  cp ${../InterfaceClient.lean} InterfaceClient.lean
  ${interface.leanToolchain}/bin/lean -DwarningAsError=true -o InterfaceClient.olean --run InterfaceClient.lean
  test -s InterfaceClient.olean
  touch "$out"
''
