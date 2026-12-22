# Runnable packages of Hydra's Perl scripts, built from the unwrapped
# `hydra-perl`. Each script is wrapped with the programs it runs, which
# `hydraPrograms` (`packaging/programs.nix`) says, so that the web app
# carries only the version control tools it uses, and the evaluator and
# notifier don't carry the web app.
{
  stdenv,
  lib,
  version,
  releaseVersion,

  hydra-perl,
  hydra-static,
  perl,
  makeWrapper,

  nixComponents,
  nix-eval-jobs,

  hydraPrograms,
}:

let
  # Shown in the web app's footer and static asset root.
  webFooter = release: [
    "--set"
    "HYDRA_STATIC_ROOT"
    "${hydra-static}/share/hydra"
    "--set"
    "HYDRA_RELEASE"
    release
    "--set"
    "NIX_RELEASE"
    (nixComponents.nix-cli.name or "unknown")
    "--set"
    "NIX_EVAL_JOBS_RELEASE"
    (nix-eval-jobs.name or "unknown")
  ];

  serverSource = hydra-perl.override { serverOnly = true; };

  wrapScripts =
    {
      pname,
      description,
      scripts,
      source ? hydra-perl.override { inherit scripts; },
      perlDeps ? hydra-perl.perlDeps,
      excluded ? [ ],
      wrapperVersion ? version,
      programs ? hydraPrograms.programs,
      extraWrapperArgs ? [ ],
    }:
    let
      home = "${source}/libexec/hydra";
      perlEnv = perl.withPackages (_: perlDeps);
      perlLib = "${home}/lib:${perlEnv}/${perl.libPrefix}";

      # A script's own programs are wrapped by this same package.
      localPath =
        name:
        assert lib.assertMsg (lib.elem name scripts) "${pname}: `${name}' is not one of its scripts";
        "${placeholder "out"}/bin/${name}";

      envOf = script: hydraPrograms.envFor { inherit localPath; } programs.${script};

      wrapCommand =
        script:
        [
          "makeWrapper"
          "${home}/script/${script}"
          "${placeholder "out"}/bin/${script}"
          "--prefix"
          "PERL5LIB"
          ":"
          perlLib
          "--set"
          "HYDRA_HOME"
          home
        ]
        ++ lib.concatLists (
          lib.mapAttrsToList (name: value: [
            "--set"
            name
            value
          ]) (envOf script)
        )
        ++ extraWrapperArgs;
    in
    stdenv.mkDerivation {
      inherit pname;
      version = wrapperVersion;

      dontUnpack = true;

      strictDeps = true;
      __structuredAttrs = true;

      nativeBuildInputs = [ makeWrapper ];
      outputChecks = lib.optionalAttrs (excluded != [ ]) { out.disallowedRequisites = excluded; };

      installPhase = ''
        runHook preInstall
        mkdir -p $out/bin
      ''
      + lib.concatMapStrings (script: lib.escapeShellArgs (wrapCommand script) + "\n") scripts
      + ''
        runHook postInstall
      '';

      meta.description = "${description} on ${stdenv.system}";
      passthru = {
        inherit (hydra-perl) nix;
        inherit perlDeps perlEnv;
        inherit scripts;
      };
    };

  hydraScripts = [
    "hydra-backfill-ids"
    "hydra-config"
    "hydra-create-user"
    "hydra-init"
    "hydra-s3-backup-collect-garbage"
    "hydra-send-stats"
    "hydra-server"
    "hydra-update-gc-roots"
  ];

  notifyScripts = [
    "hydra-notify"
  ];

  evaluatorHelperScripts = [
    "hydra-fetch-input"
    "hydra-prepare-declarative-jobset"
    "nix-prefetch-bzr"
    "nix-prefetch-git"
    "nix-prefetch-hg"
  ];

  # Meson doesn't install `hydra-dev-server`. Every other script must be in
  # exactly one of the lists above, or it would silently go unwrapped.
  allScripts = lib.remove "hydra-dev-server" (lib.attrNames (builtins.readDir ./script));
in

assert lib.assertMsg (
  lib.sort lib.lessThan (hydraScripts ++ notifyScripts ++ evaluatorHelperScripts)
  == lib.sort lib.lessThan allScripts
) "subprojects/hydra/wrappers.nix: every script must be wrapped by exactly one package";

{
  hydra = wrapScripts {
    pname = "hydra";
    description = "Hydra's web app and admin tools";
    scripts = hydraScripts;
    # Only the full web wrapper advertises the checkout release.
    wrapperVersion = releaseVersion;
    extraWrapperArgs = webFooter releaseVersion;
  };

  # A standalone web deployment needs only the server script and shared assets.
  hydra-server = wrapScripts {
    pname = "hydra-server";
    description = "Hydra's web app";
    source = serverSource;
    scripts = [ "hydra-server" ];
    extraWrapperArgs = webFooter version;
  };

  # Gateway routes render the shared Catalyst views and forward jobset
  # requests. They never need the full server's archive or VCS programs.
  hydra-gateway-server = wrapScripts {
    pname = "hydra-gateway-server";
    description = "Hydra's jobset gateway UI";
    source = serverSource;
    scripts = [ "hydra-server" ];
    perlDeps = hydra-perl.gatewayPerlDeps;
    excluded = hydra-perl.gatewayExcluded;
    programs.hydra-server.env.HYDRA_JOBSET_GATEWAY_ONLY = "1";
    extraWrapperArgs = webFooter version;
  };

  hydra-notify = wrapScripts {
    pname = "hydra-notify";
    description = "Hydra's notifier";
    scripts = notifyScripts;
  };

  # The Perl that `hydra-evaluator` runs to evaluate a jobset, which fetches
  # the inputs with the input plugins.
  hydra-evaluator-helpers = wrapScripts {
    pname = "hydra-evaluator-helpers";
    description = "Hydra's jobset evaluation for hydra-evaluator";
    scripts = evaluatorHelperScripts;
  };
}
