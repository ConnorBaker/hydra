# Use the node daemon or keep the image store read-only and place the
# private daemon's physical store, DB, socket and roots in Pod storage.
{ constructors, portable }:
let
  host = name: path: mountPath: readOnly: {
    volume = {
      inherit name;
      hostPath = {
        inherit path;
        type = "DirectoryOrCreate";
      };
    };
    mount = { inherit name mountPath readOnly; };
  };
  socket = "/nix/var/nix/daemon-socket";
  roots = "/var/lib/hydra-nix";
  bindings =
    if portable then
      [ (constructors.mount "nix-var" "/nix/var" { emptyDir = { }; }) ]
    else
      [
        (host "nix-store" "/nix/store" "/host/nix/store" true)
        (host "nix-socket" socket socket true)
        (host "nix-roots" roots roots false)
      ];
in
{
  inherit portable bindings;
  volumes = map (b: b.volume) bindings;
  mounts = map (b: b.mount) bindings;
}
