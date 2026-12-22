module

public import HydraQueue.ReportMaterialization.Core
public import HydraRegistryLaws.BatchEnsure

/-!
# Batched report materialization equivalence

Relates pure intent scanning followed by one `BatchEnsure.ensureBatch` call
(the model of `Core.registerRowsBatch`) to row-by-row sequential `selectRow`
and `BatchEnsure.ensureOne` execution, including intra-batch duplicates,
conflicts, range exhaustion, and precedence over trailing `selectRow` errors.
-/

namespace Hydra.Controller.ReportMaterialization.Batch

open Hydra.Completion (Key)
open Hydra.Evaluator.Ingestion (ReportTable)
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Realization.Registration (Intent Origin Result)
open Hydra.Realization.Registration.Batch (AllocState ensureOne ensureBatch)
open Hydra.Controller.ReportMaterialization (Error)
open Hydra.Controller.ReportMaterialization.Core (AcceptedReport selectRow)

/-- Project an `Intent` to the `(origin, payload)` pair accepted by `BatchEnsure`. -/
@[expose] public def intentPair {Name Selection Evidence : Type}
    (intent : Intent Attempt Name Selection Evidence) :
    Origin Attempt Name Selection × (Nat × Evidence) :=
  (intent.origin, (intent.ordinal, intent.evidence))

section
variable {Id InputKey Provenance Event Job Diagnostic Terminal Observation Selection Evidence : Type}

/-- Pure list-level model of `Core.scanRows`: advance `selectRow` in order and
collect all emitted intents up to the first `selectRow` error, if any. -/
@[expose] public def scanRowsList [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (attempt : Attempt)
    (select : AcceptedReport Id InputKey Provenance Job → List Selection)
    (evidence : AcceptedReport Id InputKey Provenance Job → Selection → Evidence)
    (table : ReportTable Id InputKey Provenance Job Diagnostic Terminal)
    (rows : List (ReportAt Event)) :
    ReportTable Id InputKey Provenance Job Diagnostic Terminal ×
      List (Intent Attempt (List String) Selection Evidence) ×
      Option Error :=
  match rows with
  | [] => (table, [], none)
  | row :: rest =>
    match selectRow observe attempt table ⟨row.ordinal, interpret row.report⟩ with
    | .error cause => (table, [], some cause)
    | .ok (accepted, selected) =>
      let here := match selected with
        | none => []
        | some observation => (select observation).map (observation.intent evidence)
      let (finalTable, tailIntents, err?) :=
        scanRowsList interpret observe attempt select evidence accepted rest
      (finalTable, here ++ tailIntents, err?)

/-- Sequential `ensureOne` loop over collected intents, stopping at the first
`.conflict` or `.exhausted` result. -/
@[expose] public def registerIntentsSeq [DecidableEq Selection] [DecidableEq Evidence]
    (st : AllocState (Origin Attempt (List String) Selection) (Nat × Evidence))
    (intents : List (Intent Attempt (List String) Selection Evidence)) :
    Except Error (List (Intent Attempt (List String) Selection Evidence × Key)) ×
      AllocState (Origin Attempt (List String) Selection) (Nat × Evidence) :=
  match intents with
  | [] => (.ok [], st)
  | intent :: rest =>
    let (res, mid) := ensureOne st intent.origin (intent.ordinal, intent.evidence)
    match res with
    | .registered key =>
      let (tail, final) := registerIntentsSeq mid rest
      match tail with
      | .error err => (.error err, final)
      | .ok regs => (.ok ((intent, key) :: regs), final)
    | .conflict => (.error (.registrationConflict intent.ordinal), mid)
    | .exhausted => (.error (.registrationExhausted intent.ordinal), mid)

/-- Positional consumer of `BatchEnsure.ensureBatch` replies matching the
short-circuiting loop in `Core.registerRowsBatch`. -/
@[expose] public def collectBatchResults
    (intents : List (Intent Attempt (List String) Selection Evidence))
    (results : List Result) :
    Except Error (List (Intent Attempt (List String) Selection Evidence × Key)) :=
  match intents, results with
  | [], _ => .ok []
  | _ :: _, [] => .ok []
  | intent :: restIntents, res :: restResults =>
    match res with
    | .registered key =>
      match collectBatchResults restIntents restResults with
      | .error err => .error err
      | .ok regs => .ok ((intent, key) :: regs)
    | .conflict => .error (.registrationConflict intent.ordinal)
    | .exhausted => .error (.registrationExhausted intent.ordinal)

/-- Consuming the output of `BatchEnsure.ensureBatch` yields the exact same
registration outcome or first error as running `ensureOne` sequentially. -/
public theorem collectBatchResults_ensureBatch_eq_seq
    [DecidableEq Selection] [DecidableEq Evidence]
    (st : AllocState (Origin Attempt (List String) Selection) (Nat × Evidence))
    (intents : List (Intent Attempt (List String) Selection Evidence)) :
    collectBatchResults intents (ensureBatch st (intents.map intentPair)).1 =
      (registerIntentsSeq st intents).1 := by
  induction intents generalizing st with
  | nil => rfl
  | cons intent rest ih =>
    simp only [List.map_cons, intentPair, ensureBatch, collectBatchResults, registerIntentsSeq]
    cases ensureOne st intent.origin (intent.ordinal, intent.evidence) with
    | mk res mid =>
      cases res with
      | conflict => rfl
      | exhausted => rfl
      | registered key =>
        simp only [ih mid]
        cases registerIntentsSeq mid rest with
        | mk tail final => cases tail <;> rfl

/-- Executing `registerIntentsSeq` over a concatenation equals running the
prefix and, only if it succeeds, running the suffix on the resulting state. -/
public theorem registerIntentsSeq_append
    [DecidableEq Selection] [DecidableEq Evidence]
    (st : AllocState (Origin Attempt (List String) Selection) (Nat × Evidence))
    (xs ys : List (Intent Attempt (List String) Selection Evidence)) :
    (registerIntentsSeq st (xs ++ ys)).1 =
      match (registerIntentsSeq st xs).1 with
      | .error err => .error err
      | .ok r1 =>
        match (registerIntentsSeq (registerIntentsSeq st xs).2 ys).1 with
        | .error err => .error err
        | .ok r2 => .ok (r1 ++ r2) := by
  induction xs generalizing st with
  | nil =>
    simp only [List.nil_append, registerIntentsSeq]
    cases (registerIntentsSeq st ys).1 <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append, registerIntentsSeq]
    cases ensureOne st x.origin (x.ordinal, x.evidence) with
    | mk res mid =>
      cases res with
      | conflict => rfl
      | exhausted => rfl
      | registered key =>
        simp only [ih mid]
        cases registerIntentsSeq mid xs with
        | mk tail final =>
          cases tail with
          | error err => rfl
          | ok r1 =>
            dsimp only
            cases (registerIntentsSeq final ys).1 <;> rfl

/-- Pure model of `Core.registerRowsBatch`: scan all valid rows first, issue
one `BatchEnsure.ensureBatch`, consume results positionally (short-circuiting
before any trailing `selectRow` error), then surface any trailing error. -/
@[expose] public def registerRowsBatchModel
    [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    [DecidableEq Selection] [DecidableEq Evidence]
    (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (attempt : Attempt)
    (select : AcceptedReport Id InputKey Provenance Job → List Selection)
    (evidence : AcceptedReport Id InputKey Provenance Job → Selection → Evidence)
    (st : AllocState (Origin Attempt (List String) Selection) (Nat × Evidence))
    (prior : ReportTable Id InputKey Provenance Job Diagnostic Terminal)
    (rows : List (ReportAt Event)) :
    Except Error (ReportTable Id InputKey Provenance Job Diagnostic Terminal ×
      List (Intent Attempt (List String) Selection Evidence × Key)) ×
      AllocState (Origin Attempt (List String) Selection) (Nat × Evidence) :=
  let (table, intents, trailingError?) :=
    scanRowsList interpret observe attempt select evidence prior rows
  let (results, final) := ensureBatch st (intents.map intentPair)
  match collectBatchResults intents results with
  | .error err => (.error err, final)
  | .ok regs =>
    match trailingError? with
    | some err => (.error err, final)
    | none => (.ok (table, regs), final)

/-- Pure model of row-by-row sequential `selectRow` + `ensureOne` execution. -/
@[expose] public def registerRowsSeqModel
    [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    [DecidableEq Selection] [DecidableEq Evidence]
    (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (attempt : Attempt)
    (select : AcceptedReport Id InputKey Provenance Job → List Selection)
    (evidence : AcceptedReport Id InputKey Provenance Job → Selection → Evidence)
    (st : AllocState (Origin Attempt (List String) Selection) (Nat × Evidence))
    (prior : ReportTable Id InputKey Provenance Job Diagnostic Terminal)
    (rows : List (ReportAt Event)) :
    Except Error (ReportTable Id InputKey Provenance Job Diagnostic Terminal ×
      List (Intent Attempt (List String) Selection Evidence × Key)) :=
  match rows with
  | [] => .ok (prior, [])
  | row :: rest =>
    match selectRow observe attempt prior ⟨row.ordinal, interpret row.report⟩ with
    | .error cause => .error cause
    | .ok (accepted, selected) =>
      let here := match selected with
        | none => []
        | some observation => (select observation).map (observation.intent evidence)
      let (res, mid) := registerIntentsSeq st here
      match res with
      | .error err => .error err
      | .ok regs =>
        match registerRowsSeqModel interpret observe attempt select evidence mid accepted rest with
        | .error err => .error err
        | .ok (finalTable, tailRegs) => .ok (finalTable, regs ++ tailRegs)

private theorem registerRowsSeq_of_scan
    [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    [DecidableEq Selection] [DecidableEq Evidence]
    (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (attempt : Attempt)
    (select : AcceptedReport Id InputKey Provenance Job → List Selection)
    (evidence : AcceptedReport Id InputKey Provenance Job → Selection → Evidence)
    (st : AllocState (Origin Attempt (List String) Selection) (Nat × Evidence))
    (prior : ReportTable Id InputKey Provenance Job Diagnostic Terminal)
    (rows : List (ReportAt Event)) :
    (let (table, intents, trailingError?) :=
      scanRowsList interpret observe attempt select evidence prior rows
    match (registerIntentsSeq st intents).1 with
    | .error err => .error err
    | .ok regs =>
      match trailingError? with
      | some err => .error err
      | none => .ok (table, regs)) =
    registerRowsSeqModel interpret observe attempt select evidence st prior rows := by
  induction rows generalizing st prior with
  | nil => rfl
  | cons row rest ih =>
    simp only [scanRowsList, registerRowsSeqModel]
    cases selectRow observe attempt prior ⟨row.ordinal, interpret row.report⟩ with
    | error cause => rfl
    | ok pair =>
      rcases pair with ⟨accepted, selected⟩
      dsimp only
      cases hscan : scanRowsList interpret observe attempt select evidence accepted rest with
      | mk finalTable tailPair =>
        rcases tailPair with ⟨tailIntents, err?⟩
        dsimp only
        rw [registerIntentsSeq_append]
        cases registerIntentsSeq st
          (match selected with
           | none => []
           | some observation => (select observation).map (observation.intent evidence)) with
        | mk resHere mid =>
          dsimp only
          cases resHere with
          | error err => rfl
          | ok r1 =>
            dsimp only
            have hih := ih mid accepted
            rw [hscan] at hih
            dsimp only at hih
            rw [← hih]
            cases (registerIntentsSeq mid tailIntents).1 with
            | error err => rfl
            | ok r2 => cases err? <;> rfl

/-- Batched intent collection followed by one `BatchEnsure.ensureBatch` call
produces the exact same accepted table, ordered registration receipts, or first
error as sequential row-by-row `selectRow` and `ensureOne` execution. -/
public theorem registerRowsBatch_model_eq_sequential
    [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    [DecidableEq Selection] [DecidableEq Evidence]
    (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (attempt : Attempt)
    (select : AcceptedReport Id InputKey Provenance Job → List Selection)
    (evidence : AcceptedReport Id InputKey Provenance Job → Selection → Evidence)
    (st : AllocState (Origin Attempt (List String) Selection) (Nat × Evidence))
    (prior : ReportTable Id InputKey Provenance Job Diagnostic Terminal)
    (rows : List (ReportAt Event)) :
    (registerRowsBatchModel interpret observe attempt select evidence st prior rows).1 =
      registerRowsSeqModel interpret observe attempt select evidence st prior rows := by
  unfold registerRowsBatchModel
  cases hscan : scanRowsList interpret observe attempt select evidence prior rows with
  | mk table tailPair =>
    rcases tailPair with ⟨intents, trailingError?⟩
    dsimp only
    have hb := collectBatchResults_ensureBatch_eq_seq st intents
    cases hbatch : ensureBatch st (intents.map intentPair) with
    | mk results final =>
      rw [hbatch] at hb
      dsimp only at hb ⊢
      rw [hb]
      have h := registerRowsSeq_of_scan interpret observe attempt select evidence st prior rows
      rw [hscan] at h
      dsimp only at h
      rw [← h]
      cases (registerIntentsSeq st intents).1 with
      | error err => rfl
      | ok regs => cases trailingError? <;> rfl

end

end Hydra.Controller.ReportMaterialization.Batch
