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
  match rows with
  | [] => ([], st)
  | r :: rs =>
    let (res, next) := st.record r.id r.binding
    let (rest, final) := recordBatch next rs
    (res :: rest, final)

/-- Execute a batch of `acknowledge` operations over a keyed ledger state. -/
@[expose] public def acknowledgeBatch
    [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt]
    (st : State Id Destination Payload Receipt)
    (rows : List (Occurrence Id Destination Payload × Receipt)) :
    List WriteResult × State Id Destination Payload Receipt :=
  match rows with
  | [] => ([], st)
  | (r, rc) :: rs =>
    let (res, next) := st.acknowledge r.id r.binding rc
    let (rest, final) := acknowledgeBatch next rs
    (res :: rest, final)

/-- Concatenating two `recordBatch` inputs equals executing them sequentially. -/
public theorem recordBatch_append
    [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload]
    (st : State Id Destination Payload Receipt)
    (xs ys : List (Occurrence Id Destination Payload)) :
    recordBatch st (xs ++ ys) =
      let (r1, mid) := recordBatch st xs
      let (r2, final) := recordBatch mid ys
      (r1 ++ r2, final) := by
  induction xs generalizing st with
  | nil => simp [recordBatch]
  | cons x xs ih =>
    simp [recordBatch, ih]

/-- Concatenating two `acknowledgeBatch` inputs equals executing them sequentially. -/
public theorem acknowledgeBatch_append
    [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt]
    (st : State Id Destination Payload Receipt)
    (xs ys : List (Occurrence Id Destination Payload × Receipt)) :
    acknowledgeBatch st (xs ++ ys) =
      let (r1, mid) := acknowledgeBatch st xs
      let (r2, final) := acknowledgeBatch mid ys
      (r1 ++ r2, final) := by
  induction xs generalizing st with
  | nil => simp [acknowledgeBatch]
  | cons x xs ih =>
    cases x
    simp [acknowledgeBatch, ih]

/-- `recordBatch` preserves output length equal to input batch size. -/
public theorem recordBatch_length
    [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload]
    (st : State Id Destination Payload Receipt)
    (rows : List (Occurrence Id Destination Payload)) :
    (recordBatch st rows).1.length = rows.length := by
  induction rows generalizing st with
  | nil => rfl
  | cons r rs ih => simp [recordBatch, ih]

/-- `acknowledgeBatch` preserves output length equal to input batch size. -/
public theorem acknowledgeBatch_length
    [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt]
    (st : State Id Destination Payload Receipt)
    (rows : List (Occurrence Id Destination Payload × Receipt)) :
    (acknowledgeBatch st rows).1.length = rows.length := by
  induction rows generalizing st with
  | nil => rfl
  | cons r rs ih =>
    cases r
    simp [acknowledgeBatch, ih]

end Hydra.Controller.Notifications.Batch
