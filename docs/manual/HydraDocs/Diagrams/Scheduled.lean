import HydraDocs.Diagrams.Flow
import HydraWebLocal.Http
import HydraWeb.Jobsets.Remote
import HydraNixExecution.NamedAuthority
import HydraWorkerRpc.NamedAuthority.Grpc
import HydraWorkerRpcLaws.NamedAuthority.Resolve
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraQueueSQLite.DurableQueue
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraEvaluationSQLite.Journal
import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging
import HydraWebGatewayLaws.Jobsets.Remote

/-! Logical interfaces exercised by nixos-tests/scheduled-jobset-competition.py.
Plural roles group two instances. A reference names a relevant implementation
at one end of a call. The fixture supplies the routes and process placement. -/

namespace HydraDocs.Scheduled

inductive Role where
  | site | gateway | registry | ledger | scheduler | planner
  | authorities | evaluators | workers | journals | stores
  deriving DecidableEq

def roles : List Role :=
  [.site, .gateway, .registry, .ledger, .scheduler, .planner,
   .authorities, .evaluators, .workers, .journals, .stores]

def box : Role → Flow.Box
  | .site => ⟨"Perl web UI", "jobset-web-gateway", 325, 28, 146⟩
  | .gateway => ⟨"Jobset gateway", "web-named-queue", 325, 112, 174⟩
  | .registry => ⟨"Run registry", "typed-gateway-registration", 130, 192, 166⟩
  | .ledger => ⟨"Grant ledger", "postgres-named-capacity-ledger", 520, 192, 172⟩
  | .scheduler => ⟨"hydra-scheduler", "durable-queue-admission", 325, 276, 166⟩
  | .planner => ⟨"Inline planner", "placement-feasibility", 325, 376, 148⟩
  | .authorities => ⟨"Worker authorities", "headless-named-realization-consumer", 520, 276, 182⟩
  | .evaluators => ⟨"Evaluators + Iets", "managed-start-recovery", 130, 376, 174⟩
  | .workers => ⟨"Build workers", "grpc-worker-control", 520, 376, 168⟩
  | .journals => ⟨"Report journals", "durable-jobset-evaluator-adapter", 130, 480, 172⟩
  | .stores => ⟨"Nix daemons + stores", "nix-exact-publication-selection", 406, 480, 206⟩

inductive Call where
  | jobset | enroll | status | inspect | probe | requests | grant | plan
  | evaluate | dispatch | claim | commit | report | instantiate | build
  deriving DecidableEq

def calls : List Call :=
  [.jobset, .enroll, .status, .inspect, .probe, .requests, .grant, .plan,
   .evaluate, .dispatch, .claim, .commit, .report, .instantiate, .build]

open Hydra in
def wiring : Call → Role × Role × Flow.Route × Lean.Name
  | .jobset => (.site, .gateway, ⟨"HTTP", 325, 70, .bottom, .top, [], 0, 0⟩,
      ``Web.Http.dispatch)
  | .enroll => (.gateway, .registry, ⟨"Register", 195, 151, .bottom, .top, [(267,151), (130,151)], -58, 0⟩,
      ``Web.Jobsets.NamedQueue.enroll)
  | .status => (.gateway, .ledger, ⟨"Read grants", 450, 151, .bottom, .top, [(383,151), (520,151)], 58, 0⟩,
      ``Web.Jobsets.NamedQueue.winner)
  | .inspect => (.gateway, .evaluators, ⟨"Read reports", 130, 112, .left, .left, [(16,112), (16,376)], 0, 0⟩,
      ``Web.Jobsets.IetsDurableEvaluator.observer)
  | .probe => (.gateway, .workers, ⟨"Probe result", 520, 112, .right, .right, [(634,112), (634,376)], 0, 0⟩,
      ``Web.Jobsets.NamedResult.probe)
  | .requests => (.scheduler, .registry, ⟨"Requests", 130, 242, .left, .bottom, [(130,276)], 0, 0⟩,
      ``Controller.SQLiteRealizationRegistration.openRegistration)
  | .grant => (.scheduler, .ledger, ⟨"Reserve", 377, 226, .top, .left, [(377,192)], 52, 0⟩,
      ``Controller.DurableQueue.run)
  | .plan => (.scheduler, .planner, ⟨"First fit", 325, 325, .bottom, .top, [], 0, 0⟩,
      ``Scheduler.Snapshot.plan)
  | .evaluate => (.scheduler, .evaluators, ⟨"Start and poll", 197, 325, .bottom, .top, [(264,325), (130,325)], -61, 0⟩,
      ``Controller.RemoteEvaluationWork.Endpoint.grpcProtected)
  | .dispatch => (.scheduler, .workers, ⟨"Control", 434, 325, .bottom, .top, [(386,325), (480,325)], 61, -40⟩,
      ``Controller.WorkerDispatch.ScopedTransport.viaGrpc)
  | .claim => (.workers, .authorities, ⟨"Claim", 550, 326, .top, .bottom, [], 30, 30⟩,
      ``Agent.NamedAuthority.Grpc.client)
  | .commit => (.authorities, .ledger, ⟨"Commit", 520, 234, .top, .bottom, [], 0, 0⟩,
      ``Agent.Recovery.openDirectNamedSQLite)
  | .report => (.evaluators, .journals, ⟨"Record", 100, 428, .bottom, .top, [], -30, -30⟩,
      ``Evaluator.SQLiteJournal.openProtected)
  | .instantiate => (.evaluators, .stores, ⟨"Instantiate", 268, 430, .bottom, .top, [(192,430), (344,430)], 62, -62⟩,
      ``Evaluator.Iets.backend)
  | .build => (.workers, .stores, ⟨"Build", 495, 430, .bottom, .top, [(520,430), (470,430)], 0, 64⟩,
      ``Agent.NamedAuthority.openNix)

def diagram : Flow.Graph :=
  Flow.graph 650 508 roles calls box fun call =>
    let (source, target, route, _) := wiring call
    (source, target, route)

example (r : Role) : r ∈ roles := by cases r <;> decide
example (c : Call) : c ∈ calls := by cases c <;> decide
example : roles.Nodup := by decide
example : calls.Nodup := by decide

end HydraDocs.Scheduled
