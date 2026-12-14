module

public import HydraAuthority.AuthorityPromotion
public import HydraEvaluationApi.Journal

/-! Observe an attempt at a protected byte prefix. The prefix alone does
not establish whether the attempt has sealed. -/

namespace Hydra.Evaluator.Remote.PageHistory

open Hydra.AuthorityPromotion (State)
open Journal (Terminal)

/-- One observation of an attempt. Its outcome, when present, seals all rows. -/
public structure Snapshot where
  /-- The retained input binding. -/
  source : ByteArray
  /-- Retained reports in ordinal order. -/
  rows : List ByteArray
  /-- The committed outcome in this observation, absent while open. -/
  outcome : Option ByteArray

/-- The seal count is the length of this snapshot, independent of page size. -/
@[expose] public def Snapshot.terminal (snap : Snapshot) : Option (Terminal ByteArray) :=
  snap.outcome.map fun outcome => ⟨snap.rows.length, outcome⟩

/-- The source and reports are applied at an eligible epoch above this cut. -/
@[expose] public def Applied (start : State ByteArray) (snap : Snapshot) : Prop :=
  ∃ finish epoch, Relation.ReflTransGen State.Step start finish ∧
    finish.CanServe epoch (snap.source :: snap.rows)

end Hydra.Evaluator.Remote.PageHistory
