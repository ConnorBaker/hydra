import HydraDocs.Diagrams.Flow

/-! Logical interfaces exercised by nixos-tests/scheduled-jobset-competition.py.
Plural roles group two instances. The fixture supplies the routes and process placement. -/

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
  | .gateway => ⟨"Jobset gateway", "jobset-web-gateway", 325, 112, 174⟩
  | .registry => ⟨"Run registry", "typed-gateway-registration", 130, 192, 166⟩
  | .ledger => ⟨"Grant ledger", "postgres-named-capacity-ledger", 520, 192, 172⟩
  | .scheduler => ⟨"hydra-scheduler", "durable-queue-admission", 325, 276, 166⟩
  | .planner => ⟨"Inline planner", "snapshot-placement-validation", 325, 376, 148⟩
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

def wiring : Call → Role × Role × Flow.Route
  | .jobset => (.site, .gateway, ⟨"HTTP", 325, 70, .bottom, .top, [], 0, 0⟩)
  | .enroll => (.gateway, .registry, ⟨"Register", 195, 151, .bottom, .top, [(267,151), (130,151)], -58, 0⟩)
  | .status => (.gateway, .ledger, ⟨"Read grants", 450, 151, .bottom, .top, [(383,151), (520,151)], 58, 0⟩)
  | .inspect => (.gateway, .evaluators, ⟨"Read reports", 130, 112, .left, .left, [(16,112), (16,376)], 0, 0⟩)
  | .probe => (.gateway, .workers, ⟨"Probe result", 520, 112, .right, .right, [(634,112), (634,376)], 0, 0⟩)
  | .requests => (.scheduler, .registry, ⟨"Requests", 130, 242, .left, .bottom, [(130,276)], 0, 0⟩)
  | .grant => (.scheduler, .ledger, ⟨"Reserve", 377, 226, .top, .left, [(377,192)], 52, 0⟩)
  | .plan => (.scheduler, .planner, ⟨"First fit", 325, 325, .bottom, .top, [], 0, 0⟩)
  | .evaluate => (.scheduler, .evaluators, ⟨"Start and poll", 197, 325, .bottom, .top, [(264,325), (130,325)], -61, 0⟩)
  | .dispatch => (.scheduler, .workers, ⟨"Control", 434, 325, .bottom, .top, [(386,325), (480,325)], 61, -40⟩)
  | .claim => (.workers, .authorities, ⟨"Claim", 550, 326, .top, .bottom, [], 30, 30⟩)
  | .commit => (.authorities, .ledger, ⟨"Commit", 520, 234, .top, .bottom, [], 0, 0⟩)
  | .report => (.evaluators, .journals, ⟨"Record", 100, 428, .bottom, .top, [], -30, -30⟩)
  | .instantiate => (.evaluators, .stores, ⟨"Instantiate", 268, 430, .bottom, .top, [(192,430), (344,430)], 62, -62⟩)
  | .build => (.workers, .stores, ⟨"Build", 495, 430, .bottom, .top, [(520,430), (470,430)], 0, 64⟩)

def diagram : Flow.Graph :=
  Flow.graph 650 508 roles calls box wiring

example (r : Role) : r ∈ roles := by cases r <;> decide
example (c : Call) : c ∈ calls := by cases c <;> decide
example : roles.Nodup := by decide
example : calls.Nodup := by decide

end HydraDocs.Scheduled
