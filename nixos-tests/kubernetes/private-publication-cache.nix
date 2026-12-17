{ pkgs, state }:
let
  inherit (pkgs) lib;
  port = 3900;
  region = "garage";
  bucket = "hydra-publication";
  directory = "${state}/private-cache";
  control = pkgs.writeShellApplication {
    name = "hydra-test-private-cache";
    inheritPath = false;
    runtimeInputs = [
      pkgs.coreutils
      pkgs.curl
      pkgs.garage_2
      pkgs.gawk
      pkgs.nix
    ];
    text = ''
      directory=${lib.escapeShellArg directory}
      bucket=${lib.escapeShellArg bucket}
      region=${lib.escapeShellArg region}
      api=http://127.0.0.1:${toString port}
      selector="s3://$bucket?endpoint=$api&region=$region&scheme=http"
      umask 077

      read_field() {
        awk -v key="$2" '$1 == key {print $3}' "$directory/$1"
      }

      object_request() {
        local role=$1 object=$2
        shift 2
        local url="$api/$bucket/$object"
        if [[ "$role" == anonymous ]]; then
          curl -q -sS --max-time 30 "$@" "$url"
        else
          printf 'user = "%s:%s"\n' "$(read_field "$role" aws_access_key_id)" \
            "$(read_field "$role" aws_secret_access_key)" |
            curl -q -sS --max-time 30 --config - --aws-sigv4 "aws:amz:$region:s3" "$@" "$url"
        fi
      }

      object_status() {
        object_request "$@" --output /dev/null --write-out '%{http_code}'
      }

      create_key() {
        local role=$1
        shift
        garage key create "$role" | awk '
          BEGIN {print "[default]"}
          /^Key ID:/ {print "aws_access_key_id = " $NF}
          /^Secret key:/ {print "aws_secret_access_key = " $NF}
        ' > "$directory/$role"
        test -n "$(read_field "$role" aws_access_key_id)"
        test -n "$(read_field "$role" aws_secret_access_key)"
        garage bucket allow "$bucket" --key "$role" "$@"
      }

      require_object() {
        # The fixture removes only a NAR from its own private bucket.
        [[ "$1" =~ ^nar/[[:alnum:]._-]+$ ]]
      }

      receiver_nix() {
        env -i HOME="$directory" TMPDIR="$directory" \
          AWS_SHARED_CREDENTIALS_FILE="$directory/receiver" AWS_CONFIG_FILE=/dev/null \
          AWS_PROFILE=default AWS_EC2_METADATA_DISABLED=true NIX_CONFIG="$trust" \
          ${pkgs.nix}/bin/nix --extra-experimental-features nix-command --store "$selector" "$@"
      }

      case "$1" in
        provision)
          mkdir -p "$directory"
          node=$(garage node id -q)
          garage layout assign "''${node:0:16}" -z test -c 1G
          garage layout apply --version 1
          garage bucket create "$bucket"
          create_key publisher --read --write
          create_key receiver --read
          create_key fixture-admin --read --write
          ;;
        credentials)
          case "$2" in publisher|receiver) cat "$directory/$2" ;; *) exit 2 ;; esac
          ;;
        verify)
          trust=$(printf 'trusted-public-keys = %s\nsubstituters =\nrequire-sigs = true\n' "$2")
          # Read and hash the remote NARs without populating a receiver.
          receiver_nix store verify --recursive --sigs-needed 1 -- "$3" >&2
          receiver_nix path-info --recursive --json --json-format 1 -- "$3"
          ;;
        narinfo)
          object_request receiver "$2" --fail
          ;;
        check-anonymous)
          test "$(object_status anonymous "$2")" = 403
          ;;
        check-receiver-write)
          test "$(object_status receiver reader-probe --request PUT --data-binary probe)" = 403
          ;;
        revoke-publisher)
          garage key delete publisher --yes
          test "$(object_status publisher "$2")" = 403
          rm "$directory/publisher"
          ;;
        hide-member)
          require_object "$2"
          test ! -e "$directory/hidden-nar"
          object_request fixture-admin "$2" --fail --output "$directory/hidden-nar"
          printf '%s\n' "$2" > "$directory/hidden-key"
          object_request fixture-admin "$2" --fail --request DELETE
          test "$(object_status receiver "$2")" = 404
          ;;
        restore-member)
          require_object "$2"
          test "$(cat "$directory/hidden-key")" = "$2"
          test "$(object_status fixture-admin "$2" --upload-file "$directory/hidden-nar")" = 200
          test "$(object_status receiver "$2")" = 200
          rm "$directory/hidden-key" "$directory/hidden-nar"
          ;;
        *) exit 2 ;;
      esac
    '';
  };
in
{
  node = {
    services.garage = {
      enable = true;
      package = pkgs.garage_2;
      settings = {
        replication_factor = 1;
        db_engine = "sqlite";
        rpc_bind_addr = "127.0.0.1:3901";
        rpc_public_addr = "127.0.0.1:3901";
        rpc_secret = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        s3_api = {
          s3_region = region;
          api_bind_addr = "0.0.0.0:${toString port}";
          root_domain = ".s3.garage";
        };
      };
    };
    networking.firewall.allowedTCPPorts = [ port ];
    system.extraDependencies = [ control ];
  };
  tools = {
    inherit port region bucket;
    control = lib.getExe control;
  };
  script = builtins.readFile ./private-publication-cache.py;
}
