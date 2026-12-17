set -euo pipefail
test "$#" -eq 2 && test "$1" = push

publication=${HYDRA_TEST_PUBLICATION_DIRECTORY:?}
cache=${HYDRA_TEST_PUBLICATION_CACHE:?}
unset AWS_ACCESS_KEY_ID AWS_SECRET_ACCESS_KEY AWS_SESSION_TOKEN AWS_PROFILE AWS_DEFAULT_PROFILE
export AWS_SHARED_CREDENTIALS_FILE="$publication/publisher-credentials"
export AWS_CONFIG_FILE="$publication/no-aws-config"
export AWS_EC2_METADATA_DISABLED=true

# The production sender keeps the original retention in use throughout this call.
nix copy --from local --to "$cache&compression=none&secret-key=$publication/signing-key" "$2"
printf '%s\n' "$2" > "$publication/cache-committed"

# Deliver no successful publisher return. The driver deletes this Pod after
# a separate principal has witnessed every signed member in the cache.
/bin/sleep 3600
exit 42
