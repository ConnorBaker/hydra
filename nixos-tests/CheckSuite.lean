import CompletionHistory
import EvaluatorJournal
import EvaluatorRegistration
import NixpkgsReleaseJournal
import ReservedGrants
import SchedulerGrantComposition
import WorkerAdmission
import KubernetesBuilder
import ManagedNixEvidence

private def usage : String :=
  "usage: hydra-check-suite (completion-history | evaluator-journal | evaluator-registration | " ++
  "nixpkgs-release-journal | reserved-grants | scheduler-composition | worker-admission | " ++
  "kubernetes-builder | managed-nix-evidence) [ARGS...]"

def main : List String → IO UInt32
  | ["--help"] | ["-h"] => do
    IO.println usage
    return 0
  | "completion-history" :: rest => HydraCompletionHistoryTest.run rest *> pure 0
  | "evaluator-journal" :: rest => HydraEvaluatorJournalTest.run rest *> pure 0
  | "evaluator-registration" :: rest => HydraEvaluatorRegistrationTest.run rest *> pure 0
  | "nixpkgs-release-journal" :: rest => HydraNixpkgsReleaseJournalTest.run rest *> pure 0
  | "reserved-grants" :: rest => HydraReservedGrantsTest.run rest *> pure 0
  | "scheduler-composition" :: rest => HydraSchedulerGrantCompositionTest.run rest *> pure 0
  | "worker-admission" :: rest => HydraWorkerAdmissionTest.run rest *> pure 0
  | "kubernetes-builder" :: rest => HydraKubernetesBuilderTest.run rest *> pure 0
  | "managed-nix-evidence" :: rest => HydraManagedNixEvidenceTest.run rest *> pure 0
  | _ => throw (IO.userError usage)
