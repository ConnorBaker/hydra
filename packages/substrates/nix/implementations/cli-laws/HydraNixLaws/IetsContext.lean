module

public import HydraNix.IetsContext
import all HydraNix.IetsContext

/-! Launch matching laws for verified raw Iets contexts. -/

namespace Hydra.Evaluator.IetsContext

/-- A matching invocation has the exact checked executable and argument sequence. -/
public theorem Launch.matches_exact {launch : Launch} {executable : String} {arguments : Array String}
    (matched : launch.matches executable arguments) :
    executable = launch.executable ∧ arguments = launch.arguments := by
  have fields := Bool.and_eq_true_iff.mp matched
  exact ⟨beq_iff_eq.mp fields.1, beq_iff_eq.mp fields.2⟩
