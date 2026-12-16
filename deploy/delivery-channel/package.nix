{ pkgs }:

pkgs.writeShellApplication {
  name = "hydra-delivery-channel";
  inheritPath = false;
  text = ''
    if [[ $# != 8 ]]; then
      echo "usage: hydra-delivery-channel send|receive TLS_DIR PEER IP RPC_PORT STORE_PORT LOCAL_RPC_PORT SOCKET" >&2
      exit 2
    fi
    case "$1" in
      send) profile=${./send.cfg} ;;
      receive) profile=${./receive.cfg} ;;
      *) echo "expected send or receive" >&2; exit 2 ;;
    esac
    [[ $2 == /* && $3 =~ ^[a-zA-Z0-9][a-zA-Z0-9.-]*$ && $4 =~ ^[0-9.]+$ ]] || exit 2
    [[ $8 =~ ^/[a-zA-Z0-9_./-]+$ ]] || exit 2
    for port in "$5" "$6" "$7"; do
      [[ $port =~ ^[1-9][0-9]{0,4}$ ]] && ((port < 65536)) || exit 2
    done
    [[ $5 != "$6" ]] || exit 2
    umask 077
    cd "$2"
    export PEER="$3" ADDRESS="$4" RPC_PORT="$5" STORE_PORT="$6" LOCAL_PORT="$7" STORE_SOCKET="$8"
    exec ${pkgs.lib.getExe pkgs.haproxy} -db -f ${./common.cfg} -f "$profile"
  '';
}
