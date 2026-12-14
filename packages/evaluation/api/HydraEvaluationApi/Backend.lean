module

public import Init.System.IO

namespace Hydra.Evaluator

/-- One evaluation invocation with its report interpretation.

The backend supplies events as reports become observable. It invokes the
consumer serially and finishes calling it before returning or raising an I/O
error. The order of those calls need not match the producer's order. A consumer
exception stops delivery and is reported in the outcome or propagated as an
I/O error. The terminal outcome supplies no coverage certificate.
-/
public structure Backend (Event Job Diagnostic Outcome : Type) where
  /-- Interpret an event as a report for a segmented job name. -/
  interpret : Event → List String × Except Diagnostic Job
  /-- Run the invocation and deliver its events before returning its outcome. -/
  run : (Event → IO Unit) → IO Outcome

end Hydra.Evaluator
