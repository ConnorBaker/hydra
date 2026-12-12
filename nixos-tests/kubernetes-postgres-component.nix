{ system, nixpkgs }:

let
  pkgs = nixpkgs.legacyPackages.${system};
  db = import ./kubernetes-postgres.nix { inherit pkgs; };
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    inherit (db) images imageRefs;
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-kubernetes-postgres-component";
  inherit (cluster) nodes;
  testScript =
    cluster.setup
    + db.python
    + ''
      start_kubernetes()
      postgres_install(kube1, "${db.operatorManifest}", "${db.resources}")
      survivor = kube1
      try:
          before = postgres_protect(kube1)
          print(f"protected PostgreSQL primary: {before}")
          members = {"kube1": kube1, "kube2": kube2, "kube3": kube3}
          former = members[before[1]]
          survivor = next(member for name, member in members.items() if name != before[1])
          assert postgres_quorum_ready(survivor) == before
          former.crash()
          after = postgres_recover(survivor, before)
          print(f"recovered PostgreSQL primary: {after}")
          former.start()
          former.wait_for_unit("k3s.service", timeout=timedelta(seconds=120))
          rejoined = postgres_rejoin(survivor, before, after)
          print(f"former writer host rejoined PostgreSQL as standby: {rejoined}")
      except Exception:
          for action in ["get pods -o wide", "get cluster/hydra-db -o jsonpath='{.status}'",
                         "get failoverquorums -o yaml", "get leases", "get databases.postgresql.cnpg.io -o yaml", "get events --sort-by=.lastTimestamp",
                         "logs -l cnpg.io/cluster=hydra-db --all-containers --tail=8 --prefix"]:
              print(survivor.execute(f"k3s kubectl -n hydra {action}"))
          raise
    '';
}
