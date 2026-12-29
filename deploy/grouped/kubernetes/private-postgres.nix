# fsGroup makes a projected Secret group-readable even when its requested
# mode is 0400. Only the non-root init container sees that projection. Hydra
# reads the UID-owned private copy on tmpfs, mounted read-only. The source
# Secret is immutable; changing credentials requires a new Pod.
{
  volume = {
    name = "pg-private";
    emptyDir = {
      medium = "Memory";
      sizeLimit = "1Mi";
    };
  };
  init = {
    name = "prepare-postgres";
    command = [
      "/bin/install"
      "-m"
      "0400"
      "/source/pg_service.conf"
      "/source/ca.pem"
      "/target/"
    ];
    volumeMounts = [
      {
        name = "postgres";
        mountPath = "/source";
        readOnly = true;
      }
      {
        name = "pg-private";
        mountPath = "/target";
      }
    ];
    securityContext = {
      allowPrivilegeEscalation = false;
      readOnlyRootFilesystem = true;
      capabilities.drop = [ "ALL" ];
      runAsNonRoot = true;
      runAsUser = 1000;
      runAsGroup = 1000;
    };
    resources.requests = {
      cpu = "10m";
      memory = "16Mi";
    };
  };
}
