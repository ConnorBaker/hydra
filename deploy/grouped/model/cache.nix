# Workers and independent receivers must select the same publication policy.
{ lib }:
let
  # A deliberately small subset of Nix HTTP(S) store selectors. No userinfo,
  # query/options, fragment, escapes (including encoded dots or separators),
  # or non-printing characters. Never include the rejected URL in diagnostics.
  validPath =
    path: !(lib.hasInfix "//" path) && lib.all (s: s != "." && s != "..") (lib.splitString "/" path);
  validHttpCache =
    originOnly: url:
    let
      parts = builtins.match "https?://([A-Za-z0-9.-]+|[[][0-9A-Fa-f:]+[]])(:([0-9]{1,5}))?(/[A-Za-z0-9._~+/-]*)?" url;
      host = builtins.head parts;
      portText = builtins.elemAt parts 2;
      port = lib.toIntBase10 portText;
      path = builtins.elemAt parts 3;
      labels = lib.splitString "." host;
      validLabel = label: builtins.match "[A-Za-z0-9]([A-Za-z0-9-]{0,61}[A-Za-z0-9])?" label != null;
      octet = n: builtins.match "0|[1-9][0-9]{0,2}" n != null && lib.toIntBase10 n <= 255;
      validHost =
        if lib.hasPrefix "[" host then
          let
            ip = lib.removeSuffix "]" (lib.removePrefix "[" host);
          in
          lib.all (part: builtins.stringLength part <= 4) (lib.splitString ":" ip)
          && (builtins.tryEval (lib.network.ipv6.fromString ip).address).success
        else if builtins.match "[0-9.]+" host != null then
          lib.length labels == 4 && lib.all octet labels
        else
          builtins.stringLength host <= 253 && lib.all validLabel labels;
    in
    builtins.isString url
    && parts != null
    && validHost
    && (portText == null || (port > 0 && port <= 65535))
    && (path == null || (!originOnly && validPath path));
  cachePolicy =
    {
      cacheBucket,
      region,
      cacheUrl ? null,
      cacheEndpoint ? null,
      compression ? null,
      ...
    }:
    if cacheUrl != null then
      # Inventory may still identify a backing bucket/region. Never emit
      # those values or take S3-specific options for the HTTP transport.
      assert lib.assertMsg (
        validHttpCache false cacheUrl && cacheEndpoint == null && compression == null
      ) "Expected a credential-free HTTP(S) cache URL without S3 endpoint or compression";
      {
        cache = cacheUrl;
      }
    else
      # A caller using null inventory metadata for HTTP must not silently
      # switch to an unconfigured S3 policy if it loses the URL.
      assert lib.assertMsg (lib.all (v: builtins.isString v && lib.strings.trim v != "") [
        cacheBucket
        region
      ]) "Private S3 requires a bucket and region";
      assert lib.assertMsg (
        cacheEndpoint == null || validHttpCache true cacheEndpoint
      ) "Expected a credential-free S3 endpoint origin";
      {
        privateS3Cache = {
          bucket = cacheBucket;
          inherit region;
        }
        // lib.optionalAttrs (cacheEndpoint != null) { endpoint = cacheEndpoint; }
        // lib.optionalAttrs (compression != null) { inherit compression; };
      };
  # Staging is read-only. Keep absolute file caches here, never as a
  # publication policy. HTTP authentication belongs in a separate netrc.
  validCacheSelector =
    selector:
    builtins.isString selector
    && (
      validHttpCache false selector
      || (
        builtins.match "file:///[A-Za-z0-9._~+/-]*" selector != null
        && validPath (lib.removePrefix "file://" selector)
      )
    );
in
{
  inherit cachePolicy validCacheSelector;
}
