module

public import HydraRegistry.EvaluationWork
public import HydraRegistry.JobsetRunRegistry
public import HydraAuthorityLaws.StandingDemand
import all HydraAuthorityLaws.StandingDemand

/-! Recover accepted evaluation triggers and check whether a resolved input
can answer outstanding requests in a configured jobset.
-/

namespace Hydra.Controller.StandingEvaluation

open Hydra.Evaluation (InputObservation)
open Hydra.Evaluator.Journal (Attempt)

variable {Request TriggerId Id InputKey Provenance Specification : Type}

/-- Compare the completed scan with a separately supplied inventory at its
recorded binding. Require one row per selected name, in any scan order.
The caller supplies the evidence that both observations are authoritative. -/
public def matchesInventory {Binding Name Job : Type}
    [DecidableEq Binding] [DecidableEq Name] [DecidableEq Job]
    (expected actual : Binding) (selected : List Name) (offered observed : List (Name × Job)) :
    Bool :=
  decide (actual = expected ∧ selected.Nodup ∧ (observed.map Prod.fst).Perm selected ∧
    observed.Perm offered)

/-- An accepted comparison preserves complete jobs, including their names.
Both inputs represent every selected name once, independent of row order. -/
public theorem matchesInventory_iff {Binding Name Job : Type}
    [DecidableEq Binding] [DecidableEq Name] [DecidableEq Job]
    (expected actual : Binding) (selected : List Name) (offered observed : List (Name × Job)) :
    matchesInventory expected actual selected offered observed = true ↔
      actual = expected ∧ selected.Nodup ∧ (offered.map Prod.fst).Nodup ∧
      (observed.map Prod.fst).Nodup ∧
      (∀ name, name ∈ selected ↔ name ∈ offered.map Prod.fst) ∧
      (∀ name job, (name, job) ∈ observed ↔ (name, job) ∈ offered) := by
  rw [matchesInventory, decide_eq_true_eq]
  constructor
  · rintro ⟨bound, unique, names, rows⟩
    have scan := names.symm.nodup unique
    have offeredNames := rows.map Prod.fst
    exact ⟨bound, unique, offeredNames.nodup scan, scan,
      fun _ => (names.symm.trans offeredNames).mem_iff, fun _ _ => rows.mem_iff⟩
  · rintro ⟨bound, unique, inventory, scan, names, jobs⟩
    have distinct (rows : List (Name × Job)) (h : (rows.map Prod.fst).Nodup) :
        rows.Nodup := by
      rw [List.Nodup, List.pairwise_map] at h
      exact h.imp fun different same => different (congrArg Prod.fst same)
    have rows := (List.perm_ext_iff_of_nodup (distinct _ scan) (distinct _ inventory)).mpr
      (fun (name, job) => jobs name job)
    exact ⟨bound, unique, (rows.map Prod.fst).trans
      ((List.perm_ext_iff_of_nodup unique inventory).mpr names).symm, rows⟩

/-- Compare two independently verified finite observations for one direct
output. The binding identifies the requested occurrence and the receiving
cut. Compare complete rows, including their direct references, and require
every referenced address in the receiving observation. Neither table can
authenticate its own contents or prove the completeness of a reference list. -/
public def matchesCopy {Binding Address Metadata : Type}
    [DecidableEq Binding] [DecidableEq Address] [DecidableEq Metadata]
    (expected actual : Binding) (root : Address)
    (origin received : List (Address × Metadata × List Address)) : Bool :=
  let paths := received.map Prod.fst
  matchesInventory expected actual paths origin received &&
    decide (root ∈ paths ∧ ∀ row ∈ received, row.2.2 ⊆ paths)

section

variable {Report Job Name Output Derivation Reference : Type} [BEq Name]

/-- Project a reported job to the one output fixed by the independent
selection. Unselected jobs, diagnostics and unavailable outputs leave holes. -/
public def citeOutput (selection : List (Name × Output))
    (inspect : Report → Name × Option Job)
    (direct : Job → Output → Option (Derivation × Reference))
    (row : Report) : Option (Name × Derivation × Output × Reference) := do
  let (name, some job) := inspect row | none
  let output ← selection.lookup name
  let (drv, reference) ← direct job output
  return (name, drv, output, reference)

/-- Preserve every original report position, independently of selection
and preview order. An output reference here only describes a declaration. -/
@[expose] public def orderedOutputs (selection : List (Name × Output))
    (inspect : Report → Name × Option Job)
    (direct : Job → Output → Option (Derivation × Reference)) (rows : List Report) :=
  rows.map (citeOutput selection inspect direct)

end

/-- A finite committed view of a configured scope. The qualified sources
retain the correlation between occurrence and effective inputs. -/
public structure Snapshot (Request Id InputKey : Type) where
  /-- Accepted requests in this scope, including those already discharged. -/
  accepted : List Request
  /-- Source pairs from results admitted by the standing policy's evidence check. -/
  qualified : List (Id × InputKey)

/-- The accepted requests for which the observed evidence supplies no
qualifying source pair. -/
public def Snapshot.outstanding (snapshot : Snapshot Request Id InputKey)
    (permits : Request → Id × InputKey → Bool) : List Request :=
  snapshot.accepted.filter fun request => snapshot.qualified.any (permits request) == false

/-- An exact finite projection of the qualifying results computes the same
outstanding requests as the denotational standing demand. -/
public theorem Snapshot.outstanding_refines {Name Job Diagnostic : Type}
    (snapshot : Snapshot Request Id InputKey) (permits : Request → Id × InputKey → Bool)
    (results : Set (Evaluation.Result Id InputKey Provenance Name Job Diagnostic))
    (exactSources : ∀ pair, pair ∈ snapshot.qualified ↔
      ∃ result ∈ results, (result.source.id, result.source.effectiveInputs) = pair) :
    {request | request ∈ snapshot.outstanding permits} =
      StandingDemand.outstanding (fun request => {pair | permits request pair = true})
        {request | request ∈ snapshot.accepted} results := by
  ext request
  simp only [Set.mem_ofPred_eq, Snapshot.outstanding, List.mem_filter, beq_iff_eq,
    List.any_eq_false, StandingDemand.outstanding, StandingDemand.discharged, Set.mem_sdiff]
  constructor
  · rintro ⟨accepted, noSource⟩
    refine ⟨accepted, ?_⟩
    rintro ⟨result, qualified, allowed⟩
    exact noSource _ ((exactSources _).mpr ⟨result, qualified, rfl⟩) allowed
  · rintro ⟨accepted, noResult⟩
    refine ⟨accepted, ?_⟩
    intro pair qualified allowed
    obtain ⟨result, admitted, sameSource⟩ := (exactSources pair).mp qualified
    exact noResult ⟨result, admitted, sameSource.symm ▸ allowed⟩

/-- Admit an observation in the configured scope whose occurrence meets the
caller's recheck cutoff. -/
public def recheck (meetsCutoff : Id → Bool) (pair : Id × InputKey) : Bool :=
  meetsCutoff pair.1

/-- Also require the exact effective input key pinned by the accepted request. -/
public def everyRevision [DecidableEq InputKey] (meetsCutoff : Id → Bool) (pinned : InputKey)
    (pair : Id × InputKey) : Bool :=
  recheck meetsCutoff pair && decide (pair.2 = pinned)

/-- Original committed input attribution and the effective evaluator specification. -/
public structure ResolvedInput (Id InputKey Provenance Specification : Type) where
  /-- The occurrence, exact effective input key, and historical provenance. -/
  source : InputObservation Id InputKey Provenance
  /-- The immutable specification needed to run this input. -/
  specification : Specification

/-- Find the outstanding requests that this resolved input can serve. A plan
is advisory because triggering evidence and accepted work can advance after
the snapshot. The resolution supplied by the caller is already pinned. -/
public def plan (snapshot : Snapshot Request Id InputKey) (permits : Request → Id × InputKey → Bool)
    (input : ResolvedInput Id InputKey Provenance Specification) : List Request :=
  (snapshot.outstanding permits).filter fun request =>
    permits request (input.source.id, input.source.effectiveInputs)

/-- A candidate plan contains exactly the outstanding requests that permit
the original input's source pair. -/
public theorem mem_plan (snapshot : Snapshot Request Id InputKey)
    (permits : Request → Id × InputKey → Bool) (input : ResolvedInput Id InputKey Provenance Specification)
    (request : Request) :
    request ∈ plan snapshot permits input ↔ request ∈ snapshot.outstanding permits ∧
      permits request (input.source.id, input.source.effectiveInputs) = true :=
  List.mem_filter

/-- The result of recording a standing trigger with its immutable request. -/
public inductive Acceptance where
  /-- This call first committed the supplied request at its identity. -/
  | accepted
  /-- An earlier call committed the same request at its identity. -/
  | replayed
  /-- The identity already has a different accepted request. -/
  | conflict
  deriving DecidableEq, Repr

/-- Durable observation and acceptance of triggers within a configured
jobset. A failed I/O acknowledgement can leave a trigger committed. -/
public structure Journal (TriggerId Request Id InputKey : Type) where
  /-- Atomically accept a new occurrence or confirm its original acceptance.
  A change to an already accepted request at that identity conflicts. -/
  accept : TriggerId → Request → IO Acceptance
  /-- Read every accepted occurrence in the scope once and the qualified
  sources at one committed state. Failure propagates through I/O. -/
  observe : IO (Snapshot (TriggerId × Request) Id InputKey)

/-- The durable receipt indexed by the same input that was registered. -/
public inductive RegistrationResult {Input : Type} (input : Input) where
  /-- The original registration, whether committed now or recovered. -/
  | registered (key : Hydra.Completion.Key) (attempt : Attempt)
  /-- The identity already has a different input binding. -/
  | conflict
  /-- This scope cannot allocate a fresh binding. -/
  | exhausted
  deriving DecidableEq, Repr

/-- Register a resolved input independently of dispatch and evaluation.
The original source observation identity identifies the binding within the
configured scope. The operation retains the effective input key, provenance,
and specification. A change at that identity conflicts. An exact retry
recovers the same completion key and initial attempt. The authority supplies
distinct identities for fresh bindings. -/
public structure Registration (Id InputKey Provenance Specification : Type) where
  /-- Bind this input or recover the original receipt atomically. A failed
  I/O acknowledgement can leave the allocation committed. -/
  ensure : (input : ResolvedInput Id InputKey Provenance Specification) → IO (RegistrationResult input)

/-- Form the evaluator's descriptor from the original input and the
authority's explicit attempt identity. A later reassignment can select a new
attempt through completion authority. -/
public def RegistrationResult.descriptor {Input : Type} {input : Input}
    (receipt : RegistrationResult input) :
    Option (Hydra.Completion.Key × EvaluationWork.Descriptor Input) :=
  match receipt with
  | .registered key attempt => some (key, ⟨attempt, input⟩)
  | .conflict | .exhausted => none

/-- A dedicated trigger can legitimately replay an older binding when
resolution changes. A caller requiring a particular pin must check both
the returned submission and the complete input binding before dispatch. -/
public def checkPin {Binding : Type} [DecidableEq Request] [DecidableEq Binding]
    (request : Request) (binding : Binding) (reply : JobsetRunRegistry.Registration Request Binding) :
    JobsetRunRegistry.Registration Request Binding :=
  match reply with
  | .accepted run | .replayed run =>
    if run.request = request ∧ run.binding = binding then reply else .conflict
  | .conflict | .exhausted => reply

/-- Register one outstanding occurrence against a pinned source. The
binding must identify the complete resolved input in this registry scope.
An ineligible sample returns none without consulting the registry.
The caller must separately authorize execution at the current cut. -/
public def registerPinned {Scope Binding : Type} [DecidableEq TriggerId] [DecidableEq Request]
    [DecidableEq Binding] (registry : JobsetRunRegistry.Registry Scope TriggerId Request Binding)
    (scope : Scope) (snapshot : Snapshot (TriggerId × Request) Id InputKey)
    (permits : (TriggerId × Request) → Id × InputKey → Bool)
    (trigger : TriggerId) (request : Request) (input : ResolvedInput Id InputKey Provenance Specification)
    (encode : ResolvedInput Id InputKey Provenance Specification → Binding) :
    IO (Option (JobsetRunRegistry.Registration Request Binding)) := do
  unless (trigger, request) ∈ plan snapshot permits input do return none
  let binding := encode input
  return some (checkPin request binding (← registry.ensure scope trigger request binding))

end Hydra.Controller.StandingEvaluation
