import HydraDocs.Diagrams.Flow

namespace HydraDocs.Local

inductive Node where
  | site | gateway | queue | evaluations | reconcile | realizations | evaluator | worker | journal | store
  deriving DecidableEq

inductive Edge where
  | submit | read | register | select | plan | dispatch | poll | launch | settle | record | instantiate | build

def diagram : Flow.Graph :=
  Flow.graph 650 466
    [Node.site, .gateway, .queue, .evaluations, .reconcile, .realizations, .evaluator, .worker, .journal, .store]
    [Edge.submit, .read, .register, .select, .plan, .dispatch, .poll, .launch, .settle, .record, .instantiate, .build]
    (fun
      | .site => ⟨"Perl UI · 3002", "jobset-web-gateway", 548, 32, 156⟩
      | .gateway => ⟨"Lean gateway · 8091", "jobset-web-gateway", 300, 32, 196⟩
      | .queue => ⟨"Registry and ledger", "postgres-named-capacity-ledger", 325, 132, 220⟩
      | .evaluations => ⟨"Evaluation loop", "headless-named-evaluation-consumer", 125, 232, 166⟩
      | .reconcile => ⟨"Reconcile + plan", "durable-queue-admission", 325, 232, 176⟩
      | .realizations => ⟨"Build loop", "headless-named-realization-consumer", 525, 232, 166⟩
      | .evaluator => ⟨"Evaluator · 50062", "managed-start-recovery", 125, 332, 182⟩
      | .worker => ⟨"Worker · 50072", "grpc-worker-control", 525, 332, 182⟩
      | .journal => ⟨"evaluator.sqlite", "durable-jobset-evaluator-adapter", 125, 432, 176⟩
      | .store => ⟨"Nix daemon and store", "nix-realization-agent", 383, 432, 218⟩)
    (fun
      | .submit => (.site, .gateway, ⟨"HTTP", 434, 32, .left, .right, [], 0, 0⟩)
      | .read => (.gateway, .evaluator, ⟨"gRPC pages", 107, 32, .left, .left, [(16, 32), (16, 332)], 0, 0⟩)
      | .register => (.gateway, .queue, ⟨"Triggers and status", 300, 81, .bottom, .top, [], 0, -25⟩)
      | .select => (.evaluations, .queue, ⟨"Queue builds", 175, 182, .top, .bottom, [(125, 182), (225, 182)], 0, -100⟩)
      | .plan => (.reconcile, .queue, ⟨"Grant capacity", 325, 182, .top, .bottom, [], 0, 0⟩)
      | .dispatch => (.realizations, .queue, ⟨"Read grants", 475, 182, .top, .bottom, [(525, 182), (425, 182)], 0, 100⟩)
      | .poll => (.evaluations, .evaluator, ⟨"gRPC Start and pages", 125, 282, .bottom, .top, [], 0, 0⟩)
      | .launch => (.realizations, .worker, ⟨"gRPC control", 525, 282, .bottom, .top, [], 0, 0⟩)
      | .settle => (.worker, .queue, ⟨"Settle", 540, 132, .right, .right, [(634, 332), (634, 132)], 0, 0⟩)
      | .record => (.evaluator, .journal, ⟨"Reports", 98, 382, .bottom, .top, [], -27, -27⟩)
      | .instantiate => (.evaluator, .store, ⟨"Derivation", 247, 382, .bottom, .top, [(183, 382), (311, 382)], 58, -72⟩)
      | .build => (.worker, .store, ⟨"Build", 489, 382, .bottom, .top, [(525, 382), (453, 382)], 0, 70⟩))

end HydraDocs.Local
