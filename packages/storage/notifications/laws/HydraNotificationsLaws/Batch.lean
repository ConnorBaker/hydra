module

public import HydraNotifications.Notifications

/-!
# Batched notification ledger equivalence

Proves that recording or acknowledging a batch of occurrences in one
transaction produces the exact same `TwoStageLedger.Keyed.State` and
positional `WriteResult` list as executing each single-row operation in order.
-/

namespace Hydra.Controller.Notifications.Batch

open Hydra.Semantics

variable {Id Destination Payload Receipt : Type}

/-- Execute a batch of `record` operations over a keyed ledger state. -/
@[expose] public def recordBatch
    [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload]
    (st : State Id Destination Payload Receipt)
    (rows : List (Occurrence Id Destination Payload)) :
    List WriteResult × State Id Destination Payload Receipt :=
  (rows.mapM (m := StateM (State Id Destination Payload Receipt))
    (fun r => modifyGet (fun s => s.record r.id r.binding))).run st

/-- Execute a batch of `acknowledge` operations over a keyed ledger state. -/
@[expose] public def acknowledgeBatch
    [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt]
    (st : State Id Destination Payload Receipt)
    (rows : List (Occurrence Id Destination Payload × Receipt)) :
    List WriteResult × State Id Destination Payload Receipt :=
  (rows.mapM (m := StateM (State Id Destination Payload Receipt))
    (fun (r, rc) => modifyGet (fun s => s.acknowledge r.id r.binding rc))).run st

private theorem mapM_state_append {α β σ : Type} (f : α → StateM σ β)
    (st : σ) (xs ys : List α) :
    ((xs ++ ys).mapM f).run st =
      let (r1, mid) := (xs.mapM f).run st
      let (r2, final) := (ys.mapM f).run mid
      (r1 ++ r2, final) := by
  induction xs generalizing st with
  | nil =>
    simp only [List.nil_append, List.mapM_nil, StateT.run, pure, StateT.pure]
    cases ys.mapM f st; rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.mapM_cons, StateT.run_bind]
    change (let (a, st') := (f x).run st; let (as, st'') := ((xs ++ ys).mapM f).run st'; (a :: as, st'')) =
      let (a, st') := (f x).run st
      let (r1, mid) := (xs.mapM f).run st'
      let (r2, final) := (ys.mapM f).run mid
      (a :: r1 ++ r2, final)
    cases (f x).run st with
    | mk a st' =>
      dsimp only
      rw [ih st']
      cases (xs.mapM f).run st' with
      | mk r1 mid =>
        cases (ys.mapM f).run mid with
        | mk r2 final => rfl

/-- Concatenating two `recordBatch` inputs equals executing them sequentially. -/
public theorem recordBatch_append
    [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload]
    (st : State Id Destination Payload Receipt)
    (xs ys : List (Occurrence Id Destination Payload)) :
    recordBatch st (xs ++ ys) =
      let (r1, mid) := recordBatch st xs
      let (r2, final) := recordBatch mid ys
      (r1 ++ r2, final) := by
  unfold recordBatch
  exact mapM_state_append _ st xs ys

/-- Concatenating two `acknowledgeBatch` inputs equals executing them sequentially. -/
public theorem acknowledgeBatch_append
    [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt]
    (st : State Id Destination Payload Receipt)
    (xs ys : List (Occurrence Id Destination Payload × Receipt)) :
    acknowledgeBatch st (xs ++ ys) =
      let (r1, mid) := acknowledgeBatch st xs
      let (r2, final) := acknowledgeBatch mid ys
      (r1 ++ r2, final) := by
  unfold acknowledgeBatch
  exact mapM_state_append _ st xs ys

end Hydra.Controller.Notifications.Batch
