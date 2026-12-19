module

/-! An executor lifetime asserted when consuming direct launch permission. -/

namespace Hydra.Agent

/-- Preserve an opaque, bounded identifier byte for byte across adapters. -/
@[expose] public def WorkerInstance.valid (text : String) : Bool :=
  !text.isEmpty && text.utf8ByteSize ≤ 128 &&
    text.toList.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '-')

/-- One serving instance of a stable claimant. This identifier does not
authenticate the sender or identify an individual RPC. -/
public structure WorkerInstance where
  /-- The exact identifier reported by the provider and worker. -/
  text : String
  /-- Reject missing identifiers and values outside the common alphabet. -/
  checked : WorkerInstance.valid text = true
  deriving DecidableEq, Repr

/-- Accept only an exact identifier. Do not trim or normalize. -/
@[expose] public def WorkerInstance.parse (text : String) : Except String WorkerInstance :=
  if h : WorkerInstance.valid text then .ok ⟨text, h⟩ else .error "invalid worker instance"

end Hydra.Agent
