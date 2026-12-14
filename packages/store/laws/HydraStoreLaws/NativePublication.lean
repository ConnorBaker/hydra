module

public import HydraDelivery.NativePublication
import all HydraCompletionApi.AuthorizedCompletion
import all Init.System.ST
import all HydraDelivery.NativePublication
import HydraFoundation.EST

namespace Hydra.Controller.NativePublication

open Hydra.Agent Hydra.Completion Hydra.Controller.WorkerDispatch
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A successful read threads the world through the terminal authority,
terminal bytes and original grant lookup. The assignment, decoded handle
and receipt determined by those calls survive the opaque wrapper. -/
public theorem readCompleted_exact {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {s t : Token} {status : Observation} {result : Completed}
    (h : readCompleted store call s = .ok (status, some result) t) :
    status = .terminal .succeeded ∧ ∃ assignment bytes u v,
      store.authority call.key s = .ok (.terminal assignment .succeeded) u ∧
      store.read call.key u = .ok (.terminal (.succeeded bytes)) v ∧
      store.lookupGrantReceipt call.key call.operation call.request v =
        .ok (some (.recorded (.granted assignment))) t ∧
      result.handle = ⟨call.key, ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩ ∧
      NativeResult.read result.handle bytes = some result.receipt := by
  unfold readCompleted at h
  obtain ⟨a,u,ha,h⟩ := Hydra.EST.bind_ok.mp h
  have absent {x : Observation} {w : Token} :
      (pure (x, none) : IO (Observation × Option Completed)) w ≠ .ok (status, some result) t := by
    intro bad
    change EST.Out.ok (ε := IO.Error) (x, (none : Option Completed)) w = _ at bad
    cases bad
  cases a <;> try exact (absent h).elim
  rename_i assignment decision
  cases decision <;> try exact (absent h).elim
  obtain ⟨r,v,hr,h⟩ := Hydra.EST.bind_ok.mp h
  cases r <;> try exact (absent h).elim
  rename_i decision
  cases decision <;> try exact (absent h).elim
  rename_i bytes
  obtain ⟨g,z,hg,h⟩ := Hydra.EST.bind_ok.mp h
  cases g <;> try exact (absent h).elim
  rename_i grant
  dsimp only at h
  split at h <;> try exact (absent h).elim
  rename_i same
  cases read : NativeResult.read grant.handle bytes with
  | none => rw [read] at h; exact (absent h).elim
  | some receipt =>
    rw [read] at h
    obtain ⟨a,look,eq⟩ := (recover_iff _ _ _).mp hg
    rw [eq] at same
    have : a = assignment := eq_of_beq same
    subst a
    change EST.Out.ok (_, some ((box Success).wrap ⟨store.lineage, grant.handle, receipt⟩)) z =
      EST.Out.ok (status, some result) t at h
    cases h
    refine ⟨rfl, assignment, bytes, u, v, ha, hr, look, ?_, ?_⟩
    · unfold Completed.handle
      rw [Box.get_wrap]
      exact eq
    · unfold Completed.receipt Completed.handle
      rw [Box.get_wrap]
      exact read

end Hydra.Controller.NativePublication
