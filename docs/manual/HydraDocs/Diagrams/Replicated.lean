import HydraDocs.Diagrams.Flow

/-! Initial routing in nixos-tests/kubernetes-concurrent-gateways.py with
the gateways-writer profile. Multiple roles can share one guest. -/

namespace HydraDocs.Replicated

inductive Role where
  | browser | proxies | controllers
  | evaluator | web | builders
  | journal | service | writer | left | right
  deriving DecidableEq

def roles : List Role :=
  [.browser, .proxies, .controllers, .evaluator, .web, .builders,
   .journal, .service, .writer, .left, .right]

def box : Role → Flow.Box
  | .browser => ⟨"Browser", "http-gateway-dispatch", 94, 30, 154⟩
  | .proxies => ⟨"2 Envoy proxies", "deployed-multi-service-conformance", 325, 30, 180⟩
  | .controllers => ⟨"2 controllers", "deployed-multi-service-conformance", 556, 30, 154⟩
  | .evaluator => ⟨"Evaluator", "managed-start-recovery", 94, 132, 154⟩
  | .web => ⟨"2 web Pods", "jobset-web-gateway", 325, 132, 180⟩
  | .builders => ⟨"2 builders", "managed-local-nix-execution", 556, 132, 154⟩
  | .journal => ⟨"SQLite journal", "durable-jobset-evaluator-adapter", 94, 234, 154⟩
  | .service => ⟨"Writer Service", "managed-worker-recovery", 325, 234, 180⟩
  | .writer => ⟨"PostgreSQL writer", "shared-writer-deployment-refinement", 325, 338, 180⟩
  | .left => ⟨"Standby 1", "database-failover-refinement", 94, 338, 154⟩
  | .right => ⟨"Standby 2", "database-failover-refinement", 556, 338, 154⟩

inductive Link where
  | submit | configure | forward | evaluate | build | record
  | register | claim | transact | streamLeft | streamRight
  deriving DecidableEq

def links : List Link :=
  [.submit, .configure, .forward, .evaluate, .build, .record,
   .register, .claim, .transact, .streamLeft, .streamRight]

def route : Link → Role × Role × Flow.Route
  | .submit => (.browser, .proxies, ⟨"HTTP", 203, 30, .right, .left, [], 0, 0⟩)
  | .configure => (.controllers, .proxies, ⟨"Routes", 451, 30, .left, .right, [], 0, 0⟩)
  | .forward => (.proxies, .web, ⟨"By hostname", 325, 81, .bottom, .top, [], 0, 0⟩)
  | .evaluate => (.web, .evaluator, ⟨"gRPC", 203, 132, .left, .right, [], 0, 0⟩)
  | .build => (.web, .builders, ⟨"gRPC", 447, 132, .right, .left, [], 0, 0⟩)
  | .record => (.evaluator, .journal, ⟨"Reports", 94, 183, .bottom, .top, [], 0, 0⟩)
  | .register => (.web, .service, ⟨"Runs and grants", 325, 183, .bottom, .top, [], 0, 0⟩)
  | .claim => (.builders, .service, ⟨"Launch claims", 556, 183, .bottom, .right, [(556,234)], 0, 0⟩)
  | .transact => (.service, .writer, ⟨"SQL", 325, 286, .bottom, .top, [], 0, 0⟩)
  | .streamLeft => (.writer, .left, ⟨"WAL", 203, 338, .left, .right, [], 0, 0⟩)
  | .streamRight => (.writer, .right, ⟨"WAL", 447, 338, .right, .left, [], 0, 0⟩)

def diagram : Flow.Graph := Flow.graph 650 368 roles links box route

example (r : Role) : r ∈ roles := by cases r <;> decide
example (e : Link) : e ∈ links := by cases e <;> decide
example : roles.Nodup ∧ links.Nodup := by decide

end HydraDocs.Replicated
