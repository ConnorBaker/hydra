# Loopback variant of the single-node Garage layout in s3-nar-listing.nix.
# The publisher alone gets an S3 key. The receiver sees only the website.
{ pkgs }:
pkgs.writeShellScript "managed-publication-cache" ''
  set -euo pipefail
  originalPath=$PATH
  export PATH=${
    pkgs.lib.makeBinPath [
      pkgs.garage_2
      pkgs.coreutils
      pkgs.gawk
      pkgs.gnugrep
      pkgs.curl
      pkgs.openssl
      pkgs.nix
    ]
  }
  export GARAGE_CONFIG_FILE="$TMPDIR/garage.toml"
  log="$TMPDIR/garage.log"

  if [[ $1 == upload ]]; then
    cd "$2"
    creds=$(garage key create uploader)
    AWS_ACCESS_KEY_ID=$(awk '/Key ID/{print $NF}' <<< "$creds")
    AWS_SECRET_ACCESS_KEY=$(awk '/Secret key/{print $NF}' <<< "$creds")
    export AWS_ACCESS_KEY_ID AWS_SECRET_ACCESS_KEY
    garage bucket allow localhost --read --write --key uploader
    nix copy --from "$3" --to "s3://localhost?compression=none&endpoint=http://127.0.0.1:3900&region=garage&scheme=http&secret-key=$PWD/secret" "$4"
    curl -fsS --aws-sigv4 aws:amz:garage:s3 -u "$AWS_ACCESS_KEY_ID:$AWS_SECRET_ACCESS_KEY" \
      "http://127.0.0.1:3900/localhost/''${4:11:32}.narinfo" >info
    garage key delete uploader --yes
    # Check the root fingerprint (the fixture has exactly one reference).
    grep -Fx "StorePath: $4" info
    printf '\x30\x2a\x30\x05\x06\x03\x2b\x65\x70\x03\x21\x00' >pub.der
    cut -d: -f2 public | base64 -d >>pub.der
    awk '/^Sig: fixture:/ {split($2,a,":");print a[2]}' info | base64 -d >signature
    awk '/^StorePath:/ {p=$2} /^NarHash:/ {h=$2} /^NarSize:/ {s=$2}
         /^References:/ {if (NF != 2) exit 1; r=$2}
         END {printf "1;%s;%s;%s;/nix/store/%s",p,h,s,r}' info >fingerprint
    openssl pkeyutl -verify -pubin -inkey pub.der -keyform DER -rawin -in fingerprint -sigfile signature
    test ! -e "$2/pins"
    ! grep -F 'GET 200 OK localhost:3903/' "$log" || exit 1
    # The S3 write took effect, but its caller gets no success.
    exit 42
  fi

  if [[ $1 == offline ]]; then
    url=$(awk '/^URL:/ {print $2}' "$2/info")
    grep -F "GET 200 OK localhost:3903/$url" "$log"
    test "$(awk '/GET 200 OK localhost:3903\/nar\// {print $NF}' "$log" | sort -u | wc -l)" -eq 2
    garage bucket website --deny localhost >/dev/null
    test "$(curl -sS -o /dev/null -w '%{http_code}' "http://localhost:3903/$url")" = 404
    exit 0
  fi

  cat >"$GARAGE_CONFIG_FILE" <<CONFIG
  metadata_dir = "$TMPDIR/garage-meta"
  data_dir = "$TMPDIR/garage-data"
  db_engine = "sqlite"
  replication_factor = 1
  rpc_bind_addr = "127.0.0.1:3901"
  rpc_public_addr = "127.0.0.1:3901"
  rpc_secret = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
  [s3_api]
  s3_region = "garage"
  api_bind_addr = "127.0.0.1:3900"
  root_domain = ".s3.garage"
  [s3_web]
  bind_addr = "127.0.0.1:3903"
  root_domain = ".web.garage"
  CONFIG
  RUST_LOG=garage_web=debug garage server >"$log" 2>&1 &
  pid=$!
  trap 'kill "$pid" || true; wait "$pid" || true' EXIT
  for i in {1..100}; do
    if garage status >/dev/null 2>&1; then break; fi
    sleep .1
  done
  id=$(garage node id -q 2>/dev/null)
  garage layout assign "''${id:0:16}" -z dc1 -c 1G
  garage layout apply --version 1
  garage bucket create localhost
  garage bucket website --allow localhost
  unset GARAGE_CONFIG_FILE
  PATH=$originalPath "$@" "$0"
''
