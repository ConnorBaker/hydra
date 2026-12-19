{
  forEachSystem,
  nixpkgs,
  nixosModules,
  tribuchet,
  niks3,
  ietsFor,
  nixEvalJobsFor,
  ietsInventoryFor,
  cpuArbiterFor,
  leanRuntimeFor,
  nixWithGrpcFor,
  nixGrpcDaemonFor,
  webFor,
  webServerFor,
  grpcStoreWebFor,
  localDirectFor,
  localWebFor,
  localHydraFor,
  twoHostInitFor,
  evaluatorWorkerFor,
  realizationWorkerFor,
  managedWarmWorkerPostgresFor,
  managedWarmWorkerPostgresLocalFor,
  managedWarmExecutorFor,
  realizationWorkerImageFor,
  grpcStoreRealizationWorkerFor,
  triggerRegistryFor,
}:

let
  leanProgramsFor =
    system:
    let
      runtime = leanRuntimeFor system;
    in
    runtime.components // { hydra-lean = runtime.interpreter; };

  common = import ./common.nix { inherit nixosModules; };
  kubernetesHydra =
    loss:
    import ./kubernetes-hydra.nix {
      inherit nixpkgs loss;
      system = "x86_64-linux";
      web = webFor "x86_64-linux";
      evaluator = evaluatorWorkerFor "x86_64-linux";
      worker = realizationWorkerFor "x86_64-linux";
    };

  scheduledWarm =
    options:
    import ./kubernetes-managed-warm-scheduled.nix (
      {
        inherit nixpkgs;
        system = "x86_64-linux";
        leanRuntime = leanRuntimeFor "x86_64-linux";
        managedWorker = managedWarmWorkerPostgresFor "x86_64-linux";
        detachedWorker = realizationWorkerFor "x86_64-linux";
        evaluator = evaluatorWorkerFor "x86_64-linux";
        iets = ietsFor "x86_64-linux";
      }
      // options
    );

  coordinatorTest =
    coordinatorNodeLoss:
    scheduledWarm {
      publication = true;
      separateEvaluator = true;
      advertised = true;
      gateways = true;
      writerLoss = true;
      coordinators = true;
      inherit coordinatorNodeLoss;
    };

  kubernetesWarm =
    options:
    let
      system = "x86_64-linux";
    in
    import ./kubernetes-warm-pool.nix (
      {
        inherit nixpkgs system;
        image = realizationWorkerImageFor system;
        leanPrograms = leanProgramsFor system;
        worker = realizationWorkerFor system;
      }
      // options
    );

  warmJobset = {
    jobset = {
      web = webFor "x86_64-linux";
      evaluator = evaluatorWorkerFor "x86_64-linux";
      iets = ietsFor "x86_64-linux";
    };
  };

  scheduledJobset =
    {
      releaseJob ? false,
      sharedSlot ? false,
      competition ? false,
      example ? null,
      repair ? false,
      paired ? false,
      highs ? false,
      producerRecovery ? false,
      compareWake ? false,
      compareDelivery ? false,
      niks3 ? null,
      live ? false,
    }:
    import ./scheduled-jobset.nix {
      inherit
        nixpkgs
        releaseJob
        sharedSlot
        competition
        example
        repair
        paired
        highs
        producerRecovery
        compareWake
        compareDelivery
        niks3
        live
        ;
      system = "x86_64-linux";
      leanPrograms = leanProgramsFor "x86_64-linux";
      web = webFor "x86_64-linux";
      evaluator = evaluatorWorkerFor "x86_64-linux";
      worker = realizationWorkerFor "x86_64-linux";
      iets = ietsFor "x86_64-linux";
      nix-eval-jobs = nixEvalJobsFor "x86_64-linux";
    };

  scheduledEvaluatorComparison =
    {
      overlap ? false,
      live ? false,
      physical ? null,
    }:
    let
      system = "x86_64-linux";
    in
    import ./scheduled-evaluator-comparison.nix {
      inherit
        system
        nixpkgs
        overlap
        live
        physical
        ;
      leanPrograms = leanProgramsFor system;
      web = webFor system;
      evaluator = evaluatorWorkerFor system;
      worker = realizationWorkerFor system;
      iets = ietsFor system;
      nix-eval-jobs = nixEvalJobsFor system;
    };

  stockNixDistribution =
    compareDelivery:
    forEachSystem (
      system:
      import ./stock-nix-distribution.nix {
        inherit system nixpkgs;
        web = webFor system;
        localHydra = localHydraFor system;
        evaluator = evaluatorWorkerFor system;
        worker = realizationWorkerFor system;
        delivery = if compareDelivery then (leanRuntimeFor system).interpreter else null;
      }
    );

  nativeIngressRecovery =
    nspawn:
    forEachSystem (
      system:
      import ./native-ingress-recovery.nix {
        inherit system nixpkgs nspawn;
        triggerRegistry = triggerRegistryFor system "postgres";
      }
    );

  releaseCacheTests = builtins.listToAttrs (
    map
      (
        {
          pin,
          workers,
          treatment,
        }:
        {
          name = "release-cache-${pin}-${toString workers}-${treatment}";
          value.x86_64-linux =
            let
              system = "x86_64-linux";
            in
            import ./release-cache.nix {
              inherit
                system
                nixpkgs
                pin
                workers
                treatment
                ;
              iets = ietsFor system;
              nix-eval-jobs = nixEvalJobsFor system;
            };
        }
      )
      (
        builtins.concatMap
          (
            pin:
            builtins.concatMap
              (
                workers:
                map (treatment: { inherit pin workers treatment; }) [
                  "cold"
                  "warm"
                ]
              )
              [
                4
                6
              ]
          )
          [
            "earlier"
            "later"
          ]
      )
  );
in

{

  install = forEachSystem (system: import ./install.nix { inherit system nixpkgs common; });

  iets-grpc-direct = forEachSystem (
    system:
    import ./iets-grpc-direct.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
      nixGrpcDaemon = nixGrpcDaemonFor system;
    }
  );

  jobset-distribution = forEachSystem (
    system:
    import ./jobset-distribution.nix {
      inherit system nixpkgs;
      web = grpcStoreWebFor system;
      nixWithGrpc = nixWithGrpcFor system;
      nixGrpcDaemon = nixGrpcDaemonFor system;
    }
  );

  jobset-gateway = forEachSystem (
    system:
    import ./jobset-gateway.nix {
      inherit system nixpkgs;
      web = webFor system;
    }
  );

  local-hydra = forEachSystem (
    system:
    import ./local-hydra.nix {
      inherit system nixpkgs;
      direct = localDirectFor system;
      localWeb = localWebFor system;
      localHydra = localHydraFor system;
      evaluator = evaluatorWorkerFor system;
      worker = realizationWorkerFor system;
    }
  );

  stock-nix-distribution = stockNixDistribution false;
  stock-nix-delivery = stockNixDistribution true;

  native-ingress-recovery = nativeIngressRecovery false;
  native-ingress-recovery-container = nativeIngressRecovery true;

  envoy-ingress-recovery = forEachSystem (
    system:
    import ./envoy-ingress-recovery.nix {
      inherit system nixpkgs;
      triggerRegistry = triggerRegistryFor system "postgres";
    }
  );

  kubernetes-ingress-recovery = forEachSystem (
    system:
    import ./kubernetes-ingress-recovery.nix {
      inherit system nixpkgs;
      triggerRegistry = triggerRegistryFor system "postgres";
    }
  );

  kubernetes-host-directory.x86_64-linux = import ./kubernetes-host-directory.nix {
    inherit nixpkgs;
    system = "x86_64-linux";
    worker = realizationWorkerFor "x86_64-linux";
    scheduler = (leanProgramsFor "x86_64-linux").hydra-scheduler;
  };

  kubernetes-managed-warm-scaler.x86_64-linux = import ./kubernetes-managed-warm-scaler.nix {
    inherit nixpkgs;
    system = "x86_64-linux";
    leanRuntime = leanRuntimeFor "x86_64-linux";
  };

  kubernetes-managed-warm-host.x86_64-linux = import ./kubernetes-managed-warm-host.nix {
    inherit nixpkgs;
    system = "x86_64-linux";
    leanRuntime = leanRuntimeFor "x86_64-linux";
    managedWorker = managedWarmWorkerPostgresFor "x86_64-linux";
    detachedWorker = realizationWorkerFor "x86_64-linux";
  };

  kubernetes-managed-warm-host-writer-loss.x86_64-linux = import ./kubernetes-managed-warm-host.nix {
    inherit nixpkgs;
    writerLoss = true;
    system = "x86_64-linux";
    leanRuntime = leanRuntimeFor "x86_64-linux";
    managedWorker = managedWarmWorkerPostgresFor "x86_64-linux";
    detachedWorker = realizationWorkerFor "x86_64-linux";
  };

  kubernetes-managed-warm-scheduled.x86_64-linux = scheduledWarm { };

  kubernetes-managed-warm-publication.x86_64-linux = scheduledWarm { publication = true; };

  kubernetes-managed-warm-archive.x86_64-linux = scheduledWarm {
    publication = true;
    archive = true;
  };

  kubernetes-managed-warm-transfer.x86_64-linux = scheduledWarm {
    publication = true;
    separateEvaluator = true;
  };

  kubernetes-managed-warm-advertised.x86_64-linux = scheduledWarm {
    publication = true;
    separateEvaluator = true;
    advertised = true;
  };

  kubernetes-managed-warm-advertised-writer-loss.x86_64-linux = scheduledWarm {
    publication = true;
    separateEvaluator = true;
    advertised = true;
    writerLoss = true;
  };

  kubernetes-managed-warm-gateways.x86_64-linux = scheduledWarm {
    publication = true;
    separateEvaluator = true;
    advertised = true;
    gateways = true;
  };

  kubernetes-managed-warm-gateways-journal.x86_64-linux = scheduledWarm {
    publication = true;
    separateEvaluator = true;
    advertised = true;
    gateways = true;
    publicationJournal = true;
  };

  kubernetes-managed-warm-gateways-writer-loss.x86_64-linux = scheduledWarm {
    publication = true;
    separateEvaluator = true;
    advertised = true;
    gateways = true;
    writerLoss = true;
  };

  kubernetes-managed-warm-coordinators.x86_64-linux = coordinatorTest false;
  kubernetes-managed-warm-coordinators-node-loss.x86_64-linux = coordinatorTest true;

  kubernetes-managed-builders = forEachSystem (
    system:
    import ./kubernetes-managed-builders.nix {
      inherit system nixpkgs;
      worker = realizationWorkerFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  kubernetes-cluster = forEachSystem (
    system: import ./kubernetes-cluster.nix { inherit system nixpkgs; }
  );

  scheduled-jobset.x86_64-linux = scheduledJobset { };
  scheduled-jobset-release-live.x86_64-linux = scheduledJobset {
    releaseJob = true;
    live = true;
  };
  scheduled-jobset-release.x86_64-linux = scheduledJobset { releaseJob = true; };
  scheduled-jobset-competition.x86_64-linux = scheduledJobset { competition = true; };
  scheduled-jobset-two-hosts.x86_64-linux = scheduledJobset {
    example = {
      init = twoHostInitFor "x86_64-linux";
      launcher = localHydraFor "x86_64-linux";
    };
  };
  scheduled-jobset-shared-slot.x86_64-linux = scheduledJobset { sharedSlot = true; };
  scheduled-jobset-repair.x86_64-linux = scheduledJobset { repair = true; };
  scheduled-jobset-comparison.x86_64-linux = scheduledJobset { paired = true; };
  scheduled-jobset-comparison-delivery.x86_64-linux = scheduledJobset {
    paired = true;
    compareDelivery = true;
    inherit niks3;
  };
  scheduled-jobset-comparison-highs.x86_64-linux = scheduledJobset {
    paired = true;
    highs = true;
  };
  scheduled-jobset-comparison-producer-recovery.x86_64-linux = scheduledJobset {
    paired = true;
    producerRecovery = true;
  };
  scheduled-jobset-comparison-niks3.x86_64-linux = scheduledJobset {
    paired = true;
    inherit niks3;
  };
  scheduled-jobset-comparison-live.x86_64-linux = scheduledJobset {
    paired = true;
    live = true;
  };
  scheduled-jobset-comparison-wake.x86_64-linux = scheduledJobset {
    paired = true;
    live = true;
    compareWake = true;
  };
  scheduled-jobset-comparison-shared-slot.x86_64-linux = scheduledJobset {
    paired = true;
    sharedSlot = true;
  };

  local-scheduled-hydra.x86_64-linux = import ./local-scheduled-hydra.nix {
    inherit nixpkgs;
    collector = (leanProgramsFor "x86_64-linux").hydra-phase-collect;
    system = "x86_64-linux";
    localHydra = localHydraFor "x86_64-linux";
    iets = ietsFor "x86_64-linux";
  };

  scheduled-evaluator-comparison.x86_64-linux = scheduledEvaluatorComparison { };
  scheduled-evaluator-comparison-overlap.x86_64-linux = scheduledEvaluatorComparison {
    overlap = true;
  };
  scheduled-evaluator-comparison-live.x86_64-linux = scheduledEvaluatorComparison { live = true; };
  scheduled-evaluator-comparison-physical.x86_64-linux = scheduledEvaluatorComparison {
    live = true;
    physical = "independent";
  };
  scheduled-evaluator-comparison-physical-shared.x86_64-linux = scheduledEvaluatorComparison {
    live = true;
    physical = "shared";
  };

  scheduler-measurement.x86_64-linux = import ./scheduler-measurement.nix {
    inherit nixpkgs;
    system = "x86_64-linux";
    leanPrograms = leanProgramsFor "x86_64-linux";
    iets = ietsFor "x86_64-linux";
  };

  kubernetes-pod-overhead.x86_64-linux = import ./kubernetes-pod-overhead.nix {
    inherit nixpkgs;
    system = "x86_64-linux";
  };

  kubernetes-warm-postgres-scaler.x86_64-linux = import ./kubernetes-warm-postgres-scaler.nix {
    inherit nixpkgs;
    system = "x86_64-linux";
    leanRuntime = leanRuntimeFor "x86_64-linux";
  };

  kubernetes-warm-postgres-execution.x86_64-linux = import ./kubernetes-warm-postgres-execution.nix {
    inherit nixpkgs;
    system = "x86_64-linux";
    leanRuntime = leanRuntimeFor "x86_64-linux";
    detachedWorker = managedWarmExecutorFor "x86_64-linux";
  };

  kubernetes-warm-postgres-jobset-election.x86_64-linux = import ./kubernetes-warm-postgres-jobset.nix {
    inherit nixpkgs;
    elected = true;
    system = "x86_64-linux";
    leanRuntime = leanRuntimeFor "x86_64-linux";
    detachedWorker = managedWarmExecutorFor "x86_64-linux";
    evaluator = evaluatorWorkerFor "x86_64-linux";
    iets = ietsFor "x86_64-linux";
  };

  kubernetes-warm-postgres-jobset.x86_64-linux = import ./kubernetes-warm-postgres-jobset.nix {
    inherit nixpkgs;
    system = "x86_64-linux";
    leanRuntime = leanRuntimeFor "x86_64-linux";
    detachedWorker = managedWarmExecutorFor "x86_64-linux";
    evaluator = evaluatorWorkerFor "x86_64-linux";
    iets = ietsFor "x86_64-linux";
  };

  kubernetes-warm-postgres-jobset-grouped.x86_64-linux = import ./kubernetes-warm-postgres-jobset.nix {
    inherit nixpkgs;
    grouped = true;
    managedWorker = managedWarmWorkerPostgresFor "x86_64-linux";
    routeProbe = realizationWorkerFor "x86_64-linux";
    system = "x86_64-linux";
    leanRuntime = leanRuntimeFor "x86_64-linux";
    detachedWorker = managedWarmExecutorFor "x86_64-linux";
    evaluator = evaluatorWorkerFor "x86_64-linux";
    iets = ietsFor "x86_64-linux";
  };

  kubernetes-warm-postgres-jobset-promotion.x86_64-linux = import ./kubernetes-warm-postgres-jobset.nix {
    inherit nixpkgs;
    promotion = true;
    system = "x86_64-linux";
    leanRuntime = leanRuntimeFor "x86_64-linux";
    detachedWorker = managedWarmExecutorFor "x86_64-linux";
    evaluator = evaluatorWorkerFor "x86_64-linux";
    iets = ietsFor "x86_64-linux";
  };

  kubernetes-warm-postgres-jobset-private-cache.x86_64-linux = import ./kubernetes-warm-postgres-jobset.nix {
    inherit nixpkgs;
    publication = true;
    system = "x86_64-linux";
    leanRuntime = leanRuntimeFor "x86_64-linux";
    detachedWorker = managedWarmExecutorFor "x86_64-linux";
    evaluator = evaluatorWorkerFor "x86_64-linux";
    iets = ietsFor "x86_64-linux";
  };

  kubernetes-warm-postgres-jobset-live-staging.x86_64-linux = import ./kubernetes-warm-postgres-jobset.nix {
    inherit nixpkgs;
    liveStaging = true;
    system = "x86_64-linux";
    leanRuntime = leanRuntimeFor "x86_64-linux";
    detachedWorker = managedWarmExecutorFor "x86_64-linux";
    evaluator = evaluatorWorkerFor "x86_64-linux";
    iets = ietsFor "x86_64-linux";
  };

  kubernetes-warm-pool.x86_64-linux = kubernetesWarm { };
  kubernetes-warm-pool-all-cold.x86_64-linux = kubernetesWarm { allCold = true; };
  kubernetes-warm-directory.x86_64-linux = kubernetesWarm { directory = true; };
  kubernetes-warm-directory-stale-downscale.x86_64-linux = kubernetesWarm {
    directory = true;
    staleDownscale = true;
  };
  kubernetes-warm-directory-terminating-pod.x86_64-linux = kubernetesWarm {
    directory = true;
    terminatingPod = true;
  };
  kubernetes-warm-directory-withdrawal.x86_64-linux = kubernetesWarm {
    directory = true;
    withdrawal = true;
  };
  kubernetes-warm-pressure.x86_64-linux = kubernetesWarm { pressure = true; };
  kubernetes-warm-jobset.x86_64-linux = kubernetesWarm warmJobset;
  kubernetes-warm-jobset-queue-reboot.x86_64-linux = kubernetesWarm (
    warmJobset // { queueReboot = true; }
  );
  kubernetes-warm-jobset-queue-relocation.x86_64-linux = kubernetesWarm (
    warmJobset // { queueRelocation = true; }
  );
  kubernetes-warm-jobset-writer-loss.x86_64-linux = kubernetesWarm (
    warmJobset // { writerLoss = true; }
  );
  kubernetes-warm-transfer.x86_64-linux = kubernetesWarm (warmJobset // { transfer = true; });
  kubernetes-warm-transfer-reference.x86_64-linux = kubernetesWarm (
    warmJobset
    // {
      transfer = true;
      locality = false;
    }
  );

  kubernetes-postgres-component.x86_64-linux = import ./kubernetes-postgres-component.nix {
    inherit nixpkgs;
    system = "x86_64-linux";
  };

  kubernetes-hydra.x86_64-linux = kubernetesHydra "writer";
  kubernetes-hydra-evaluator-loss.x86_64-linux = kubernetesHydra "evaluator";
  kubernetes-hydra-builder-loss.x86_64-linux = kubernetesHydra "builder";
  kubernetes-hydra-source-loss.x86_64-linux = kubernetesHydra "source";
  kubernetes-concurrent-gateways.x86_64-linux = kubernetesHydra "gateways";
  kubernetes-concurrent-gateways-writer-loss.x86_64-linux = kubernetesHydra "gateways-writer";
  kubernetes-concurrent-gateways-cold-replay.x86_64-linux = kubernetesHydra "gateways-cold-replay";

  kubernetes-gateway-api.x86_64-linux = import ./kubernetes-gateway-api.nix {
    inherit nixpkgs;
    system = "x86_64-linux";
    triggerRegistry = triggerRegistryFor "x86_64-linux" "sqlite";
  };

  sharded-jobset-gateway = forEachSystem (
    system:
    import ./sharded-jobset-gateway.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  sharded-inventory-gateway = forEachSystem (
    system:
    import ./sharded-jobset-gateway.nix {
      inherit system nixpkgs;
      iets = ietsInventoryFor system;
      leanPrograms = leanProgramsFor system;
      inventory = true;
      manifestInterpreter = (leanRuntimeFor system).interpreterFor [ "lean-tests/control/IetsContext.lean" ];
    }
  );

  remote-jobset-gateway = forEachSystem (
    system:
    import ./remote-jobset-gateway.nix {
      inherit system nixpkgs;
      web = grpcStoreWebFor system;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      nixWithGrpc = nixWithGrpcFor system;
      nixGrpcDaemon = nixGrpcDaemonFor system;
    }
  );

  realization-worker-grpc = forEachSystem (
    system:
    import ./realization-worker-grpc.nix {
      inherit system nixpkgs;
      worker = grpcStoreRealizationWorkerFor system;
      nixGrpcDaemon = nixGrpcDaemonFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  worker-recovery = forEachSystem (
    system:
    import ./worker-recovery.nix {
      inherit system nixpkgs;
      worker = realizationWorkerFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  managed-nix-cpu.x86_64-linux = import ./managed-nix-cpu.nix {
    inherit nixpkgs;
    system = "x86_64-linux";
    worker = realizationWorkerFor "x86_64-linux";
    arbiter = cpuArbiterFor "x86_64-linux";
    leanPrograms = leanProgramsFor "x86_64-linux";
  };

  managed-warm-actuator = forEachSystem (
    system:
    import ./managed-warm-actuator.nix {
      inherit system nixpkgs;
      leanRuntime = leanRuntimeFor system;
      managedWorker = managedWarmWorkerPostgresFor system;
      detachedWorker = managedWarmExecutorFor system;
    }
  );

  managed-warm-lifecycle = forEachSystem (
    system:
    import ./managed-warm-actuator.nix {
      inherit system nixpkgs;
      lifecycle = true;
      leanRuntime = leanRuntimeFor system;
      managedWorker = managedWarmWorkerPostgresFor system;
      detachedWorker = managedWarmExecutorFor system;
    }
  );

  managed-warm-lease = forEachSystem (
    system:
    import ./managed-warm-actuator.nix {
      inherit system nixpkgs;
      lifecycle = true;
      leased = true;
      leanRuntime = leanRuntimeFor system;
      managedWorker = managedWarmWorkerPostgresFor system;
      detachedWorker = managedWarmExecutorFor system;
    }
  );

  managed-warm-worker-stock = forEachSystem (
    system:
    import ./managed-warm-worker-postgres.nix {
      inherit system nixpkgs;
      leanRuntime = leanRuntimeFor system;
      managedWorker = managedWarmWorkerPostgresFor system;
      detachedWorker = managedWarmExecutorFor system;
    }
  );

  managed-warm-worker-local-stock = forEachSystem (
    system:
    import ./managed-warm-worker-postgres.nix {
      inherit system nixpkgs;
      scoped = true;
      leanRuntime = leanRuntimeFor system;
      managedWorker = managedWarmWorkerPostgresLocalFor system;
      detachedWorker = managedWarmExecutorFor system;
    }
  );

  managed-warm-worker-promotion = forEachSystem (
    system:
    import ./managed-warm-promotion.nix {
      inherit system nixpkgs;
      leanRuntime = leanRuntimeFor system;
      managedWorker = managedWarmWorkerPostgresFor system;
      detachedWorker = managedWarmExecutorFor system;
    }
  );

  managed-nix-worker = forEachSystem (
    system:
    import ./managed-nix-worker.nix {
      inherit system nixpkgs;
      worker = realizationWorkerFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  managed-nix-evidence = forEachSystem (
    system:
    import ./managed-nix-worker.nix {
      inherit system nixpkgs;
      worker = realizationWorkerFor system;
      leanPrograms = leanProgramsFor system;
      evidenced = true;
    }
  );

  postgres-headless-reconciliation = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      headless = true;
    }
  );

  postgres-planned-reconciliation = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      headless = true;
      planned = true;
    }
  );

  postgres-planned-evidenced-worker-gateway = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      headless = true;
      planned = true;
      evidenced = true;
    }
  );

  postgres-native-worker-gateway = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
    }
  );

  postgres-named-child = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      evidenced = true;
      namedChild = true;
    }
  );

  postgres-named-child-scheduler = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      evidenced = true;
      namedChild = true;
      childScheduler = true;
    }
  );

  postgres-named-child-scheduler-replay = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      evidenced = true;
      namedChild = true;
      childScheduler = true;
      childReplay = true;
    }
  );

  postgres-named-child-scheduler-interrupted = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      evidenced = true;
      namedChild = true;
      childScheduler = true;
      childReplay = true;
      interruptStart = true;
    }
  );

  postgres-evidenced-worker-gateway = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      evidenced = true;
    }
  );

  postgres-routed-worker-gateway = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      routed = true;
    }
  );

  postgres-routed-evidenced-worker-gateway = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      routed = true;
      evidenced = true;
    }
  );

  postgres-routed-worker-first-read = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      routed = true;
      beforeDetachedRead = true;
    }
  );

  postgres-external-evidenced-worker-gateway = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      routed = true;
      externalRoute = true;
      evidenced = true;
    }
  );

  postgres-external-route-gateway = forEachSystem (
    system:
    import ./postgres-native-worker-gateway.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
      iets = ietsFor system;
      routed = true;
      externalRoute = true;
    }
  );

  tribuchet-realization = {
    x86_64-linux = import ./tribuchet-realization.nix {
      system = "x86_64-linux";
      inherit nixpkgs tribuchet;
      leanPrograms = leanProgramsFor "x86_64-linux";
    };
  };

  completion-history = forEachSystem (
    system:
    import ./completion-history.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
    }
  );

  completion-failover = forEachSystem (
    system:
    import ./completion-failover.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
    }
  );

  evaluator-journal = forEachSystem (
    system:
    import ./evaluator-journal.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  evaluator-registration = forEachSystem (
    system:
    import ./evaluator-registration.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  evaluator-start = forEachSystem (
    system:
    import ./evaluator-start.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  managed-iets-evaluator = forEachSystem (
    system:
    import ./managed-iets-evaluator.nix {
      inherit system nixpkgs;
      webServer = webServerFor system;
      iets = ietsFor system;
      leanRuntime = leanRuntimeFor system;
    }
  );

  managed-iets-postgres = forEachSystem (
    system:
    import ./managed-iets-postgres.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
      leanRuntime = leanRuntimeFor system;
    }
  );

  managed-iets-postgres-loss = forEachSystem (
    system:
    import ./managed-iets-postgres.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
      leanRuntime = leanRuntimeFor system;
      hostLoss = true;
    }
  );

  managed-iets-retry = forEachSystem (
    system:
    import ./managed-iets-retry.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
      leanRuntime = leanRuntimeFor system;
    }
  );

  paired-native-publication = forEachSystem (
    system:
    import ./paired-native-publication.nix {
      inherit system nixpkgs;
      webServer = webServerFor system;
      iets = ietsFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  paired-native-publication-handoff = forEachSystem (
    system:
    import ./paired-native-publication.nix {
      inherit system nixpkgs;
      handoff = true;
      webServer = webServerFor system;
      iets = ietsFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  evaluation-shards = forEachSystem (
    system:
    import ./evaluation-shards.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  nixpkgs-release-journal = forEachSystem (
    system:
    import ./nixpkgs-release-journal.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
      nix-eval-jobs = nixEvalJobsFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  nixpkgs-release-matrix = forEachSystem (
    system:
    import ./nixpkgs-release-matrix.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
    }
  );

  reserved-grants = forEachSystem (
    system:
    import ./reserved-grants.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
    }
  );

  scheduler-grpc = forEachSystem (
    system:
    import ./scheduler-grpc.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
    }
  );

  worker-admission = forEachSystem (
    system:
    import ./worker-admission.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
    }
  );

  iets-evaluator = forEachSystem (
    system:
    import ./iets-evaluator.nix {
      inherit system nixpkgs;
      iets = ietsFor system;
      leanPrograms = leanProgramsFor system;
    }
  );

  lean-denotation = forEachSystem (
    system:
    import ./lean-denotation.nix {
      inherit system nixpkgs;
      leanPrograms = leanProgramsFor system;
    }
  );

  notifications = forEachSystem (
    system: import ./notifications.nix { inherit system nixpkgs common; }
  );

  gitea = forEachSystem (system: import ./gitea.nix { inherit system nixpkgs common; });

  limits = forEachSystem (system: import ./limits.nix { inherit system nixpkgs common; });

  transient-retry = forEachSystem (
    system: import ./transient-retry.nix { inherit system nixpkgs common; }
  );

  s3-nar-listing = forEachSystem (
    system: import ./s3-nar-listing.nix { inherit system nixpkgs common; }
  );

  s3-nar-listing-presigned = forEachSystem (
    system:
    import ./s3-nar-listing.nix {
      inherit system nixpkgs common;
      presigned = true;
      compressLogs = false;
    }
  );

  s3-overflow = forEachSystem (system: import ./s3-overflow.nix { inherit system nixpkgs common; });

  validate-openapi = forEachSystem (
    system:
    let
      pkgs = nixpkgs.legacyPackages.${system};
    in
    pkgs.runCommand "validate-openapi" { buildInputs = [ pkgs.openapi-generator-cli ]; } ''
      openapi-generator-cli validate -i ${../hydra-api.yaml}
      touch $out
    ''
  );

}
// releaseCacheTests
