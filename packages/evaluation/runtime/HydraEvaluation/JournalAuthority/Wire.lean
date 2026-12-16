module

public import HydraEvaluationApi.JournalAuthority
import all HydraEvaluationApi.JournalAuthority

/-! Trusted transport adapters only. The caller obtains the echoed identity
and reply together from a trusted journal endpoint. These functions
do not authenticate the endpoint. They are also visible transitively
when importing the non-module gRPC adapter. -/

namespace Hydra.Evaluator.JournalAuthority

/-- Compare the identity returned with the observation. The adapter is
responsible for obtaining both from the same trusted operation. -/
public def Wire.checked (id : Id) (echo : String) {α : Type} (value : α) :
    Except String (Receipt id α) :=
  if echo == id.val then .ok ((box id α).wrap value) else .error "evaluator journal authority mismatch"

/-- A remote adapter must check each returned page against this authority. -/
public def Wire.ofChecked (id : Id)
    (read : Journal.Attempt → Nat → Nat →
      IO (Receipt id (Journal.ReadResult ByteArray ByteArray ByteArray))) : Reader id :=
  Reader.mk ⟨fun attempt start limit => do return (← read attempt start limit).value⟩

/-- A successful check preserves both the selected authority and the decoded value. -/
public theorem Wire.checked_value {id : Id} {echo : String} {α : Type} {a : α}
    {r : Receipt id α} (ok : Wire.checked id echo a = .ok r) :
    echo = id.val ∧ r.value = a := by
  unfold Wire.checked at ok
  split at ok
  · rename_i same
    cases ok
    exact ⟨beq_iff_eq.mp same, (box id α).get_wrap a⟩
  · cases ok

end Hydra.Evaluator.JournalAuthority
