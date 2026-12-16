start_kubernetes()
timeout = timedelta(seconds=180)
servers = {"kube1": kube1, "kube2": kube2, "kube3": kube3}
builder_nodes = ("kube1", "kube3")
split_evaluation = settings["loss"] == "builder"
with subtest("Install the synchronous database, ingress and gated remote evaluator offline"):
    postgres_install(kube1, settings["operatorManifest"], settings["resources"])
    seeded = prepare_evaluator(kube4, timeout)
    install_envoy_gateway(kube1)
    kube1.succeed("k3s kubectl apply --server-side -f " + settings["gatewayManifest"])
    if split_evaluation:
        peer = prepare_evaluator(kube2, timeout)
        assert peer["profiles"] == seeded["profiles"]
    install_backend(kube1, timeout, peer="kube2" if split_evaluation else None)
    if split_evaluation:
        kube1.succeed("k3s kubectl -n hydra-peer rollout status deploy/hydra-evaluator --timeout=120s")
        peer_ip = cluster_ip(kube1, "hydra-evaluator", "hydra-peer")
        assert peer_ip and peer_ip != cluster_ip(kube1, "hydra-evaluator")
    kube1.succeed("k3s kubectl -n hydra rollout status deploy/hydra-evaluator --timeout=120s")
    before = postgres_protect(kube1)
    hosts = [host for host in servers if host != before[1]]
    active_node = next(node for node in builder_nodes if node != before[1])
    if settings["loss"] == "builder":
        # The replacement and the observer must both survive the builder cut.
        hosts = [active_node, "kube2"]
        observer = kube2
    else:
        observer = servers[hosts[0]]
    web = WebDeployment(observer, timeout)
