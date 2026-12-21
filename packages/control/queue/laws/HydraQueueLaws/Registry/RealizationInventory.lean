module

public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
public import Mathlib.Data.List.Forall2
public import HydraFoundationProof.WP
public import HydraRegistryLaws.Protocol.JobsetRegistration
public import HydraNixApi.Report
public import HydraQueue.DurableQueue.RealizationEnrollment
public import HydraQueue.DurableQueue.Capacity.Placements
public import HydraRegistryLaws.Protocol.ReportMaterialization
public import HydraRegistryLaws.Execution.RealizationRegistration
import all HydraAuthority.AuthorityPromotion
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime

private theorem recorded_intent_eq {Selection Evidence : Type}
    {table : Hydra.Realization.Registration.State Hydra.Evaluator.Journal.Attempt (List String) Selection Evidence}
    {a b : Hydra.Protocol.ReportMaterialization.Obligation (List String) Selection Evidence} {key : Hydra.Completion.Key}
    (valid : table.Valid) (ha : Hydra.Protocol.ReportMaterialization.recorded table a key)
    (hb : Hydra.Protocol.ReportMaterialization.recorded table b key) : a = b := by
  have origin := valid.2 a.origin b.origin _ _ ha hb rfl
  unfold Hydra.Protocol.ReportMaterialization.recorded at ha hb; rw [origin, hb] at ha
  obtain ⟨ordinal, bytes, _⟩ := Hydra.Realization.Registration.Binding.mk.inj (Option.some.inj ha)
  cases a; cases b; exact (Hydra.Realization.Registration.Intent.mk.injEq ..).mpr ⟨origin, ordinal.symm, bytes.symm⟩

/-! Sound realization inventory entries from one protected registration
history. These are membership claims, independent of completeness,
ordering, and the separate trigger and worker observations. -/

namespace Hydra.Controller.RealizationInventory

open Hydra.Completion (Key)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.ReportMaterialization
open Hydra.WP Std.WP

section
public abbrev Model := Hydra.Realization.Registration.State Attempt (List String) String ByteArray
public abbrev Row := SelectedIntent × Key

/-- Every observed intent carries the ordinal, evidence and key protected
at this cut, indexed by the full origin. -/
@[expose] public def Reflects (cut : Model) (rows : Array Row) : Prop :=
  ∀ r ∈ rows, cut.bindings r.1.origin = some ⟨r.1.ordinal, r.1.evidence, r.2⟩

/-- One committed positive transition in the supplied registration history.
Its caller need not have seen the receipt. -/
@[expose] public def Registered (start : Model) (calls : List (Nat × SelectedIntent)) (row : Row) : Prop :=
  ∃ prior limit next later,
    calls = prior ++ (limit, row.1) :: later ∧
    (Runtime.history start prior).ensure limit row.1 = (.registered row.2, next)

/-- Later operations, including conflicting retries, preserve the exact
evidence and key of this registration. -/
public theorem Registered.retained {start : Model} {calls : List (Nat × SelectedIntent)} {row : Row}
    (registered : Registered start calls row) :
    (Runtime.history start calls).bindings row.1.origin = some ⟨row.1.ordinal, row.1.evidence, row.2⟩ := by
  obtain ⟨prior, limit, next, later, rfl, committed⟩ := registered
  have kept := (Runtime.hidden_receipt prior committed later).2
  unfold Runtime.history at committed ⊢
  rw [List.foldl_append, List.foldl_cons]; dsimp only; rwa [committed]

/-- Any finite suffix of the registration history preserves prior rows. -/
public theorem Reflects.later {cut : Model} {rows : Array Row}
    (sound : Reflects cut rows) (calls : List (Nat × SelectedIntent)) :
    Reflects (Runtime.history cut calls) rows :=
  fun row member => Runtime.history_keeps cut calls row.1 row.2 (sound row member)

variable {s t : World}

public scoped instance : LawfulMonad IO := inferInstance

/-- A successful traversal preserves the input position of every returned row. -/
public theorem mapped {α β : Type} {f : α → IO β} {xs : Array α} {ys : Array β} (h : xs.mapM f s = .ok ys t) :
    List.Forall₂ (fun x y => ∃ a b, f x a = .ok y b) xs.toList ys.toList := by
  let R (x : α) (y : β) := ∃ a b, f x a = .ok y b
  let inv : Std.WP.Invariant α (Array β) (World → Prop) := fun pref _ acc _ => List.Forall₂ R pref acc.toList
  have ht := Spec.array_mapM (m := IO) (Pred := World → Prop) (EPosts := IO.Error → World → Prop)
    (xs := xs) (f := f) (eposts := fun _ _ => True) inv fun pref _ _ _ ys => by
      refine Triple.intro fun u hu => ?_; rw [EIO.wp_apply_eq]
      cases hf : f _ u with
      | error _ _ => trivial
      | ok y v =>
        have append {l₁ l₂ r₁ r₂} (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
            List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
          induction h₁ with | nil => exact h₂ | cons ha _ ih => exact .cons ha ih
        simpa [inv] using append hu (.cons ⟨u, v, hf⟩ .nil)
  have hwp := ht.le_wp s List.Forall₂.nil; rwa [EIO.wp_apply_eq, h] at hwp

end
end Hydra.Controller.RealizationInventory

/-!
# From a scoped registration to a selected realization

A trigger binds a run. Each selected output is registered separately under
that parent attempt, even when a replacement produced the report. An intent
must already carry the attributed ordinal and evidence. Neither a trigger
receipt nor a realization key asserts that work has started.
-/

namespace Hydra.Protocol.JobsetRegistration.Realization

open Hydra.Controller.JobsetRunRegistry (Allocation InvocationRange Run)
open Hydra.Controller.ReportMaterialization.Runtime (history hidden_receipt)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Completion (Key)
open Hydra.Realization.Registration (Origin State)
open Hydra.Protocol.ReportMaterialization (Obligation recorded)
open AllocationHistory (recover register)

section
variable {Scope Trigger Request Binding Selection Evidence : Type}
  [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request]
local notation "Input" => Service.Command (Scope × Trigger) Request Binding
local notation "Item" => Obligation (List String) Selection Evidence
local notation "Table" => State Attempt (List String) Selection Evidence

/-- The two retained bindings for a selected output. The parent belongs to
the original trigger. The evidence may identify a different producer. -/
public structure Receipt (a : Allocation) (log : List Input) (table : Table)
    (address : Scope × Trigger) (run : Run Request Binding) (item : Item) (key : Key) : Prop where
  /-- The occurrence with its immutable submission and input binding. -/
  registered : (recover a log).history address = some run
  /-- The realization belongs to this registration's logical attempt. -/
  parent : item.origin.attempt = run.attempt
  /-- The completion generation records this exact ordinal and evidence. -/
  selected : recorded table item key

variable {a : Allocation} {log : List (Service.Command (Scope × Trigger) Request Binding)}
  {table : State Attempt (List String) Selection Evidence}
  {address : Scope × Trigger} {run : Run Request Binding} {item : Obligation (List String) Selection Evidence} {key : Key}

/-- One completion generation identifies the issuing authority, scoped
trigger, run and exact selection. Cuts from the same owner must come from
one history. Separate owners share the checked assignment of ranges. -/
public theorem Receipt.same_key {ranges : Array InvocationRange} {owner other : String}
    {b : Allocation} {later : List Input} {second : Scope × Trigger} {r : Run Request Binding} {j : Item}
    (first : Receipt a log table address run item key) (next : Receipt b later table second r j key)
    (valid : table.Valid) (left : Allocation.reserve owner ranges = .ok a)
    (right : Allocation.reserve other ranges = .ok b) (lineage : owner = other → log <+: later ∨ later <+: log) :
    owner = other ∧ address = second ∧ run = r ∧ item = j := by
  have exactItem := recorded_intent_eq valid first.selected next.selected
  have parent := first.parent.symm.trans ((congrArg (fun x => x.origin.attempt) exactItem).trans next.parent)
  obtain ⟨same, addr, sameRun⟩ := AllocationHistory.same_invocation left right lineage
    first.registered next.registered (congrArg Attempt.invocation parent)
  exact ⟨same, addr, sameRun, exactItem⟩

variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

/-- A protected registration fixes the parent and original inputs even when
the candidate changes. A committed selection can lose its reply and survive
intervening registrations. A changed request at the same address conflicts
before consulting the allocator. -/
public theorem recover_selection {before after : AuthorityPromotion.State Input} {epoch : Nat} {view : List Input}
    {next : Table} {limit : Nat} (stored : (recover a log).history address = some run)
    (protectedCalls : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after) (served : after.CanServe epoch view)
    (parent : item.origin.attempt = run.attempt) (positive : table.ensure limit item = (.registered key, next))
    (later : List (Nat × Item)) (candidate : Binding) (upper : Nat) :
    let writer := recover a after.writer.observation
    let current := history next later
    Receipt a view current address run item key ∧
      register a writer ⟨⟨address, run.request⟩, candidate⟩ = (.replayed run, writer) ∧
      current.ensure upper item = (.registered key, current) ∧
      ∀ changed, run.request ≠ changed → register a writer ⟨⟨address, changed⟩, candidate⟩ = (.conflict, writer) := by
  obtain ⟨visible, retry⟩ := AllocationHistory.protected_retry stored protectedCalls steps served candidate
  have hidden := (hidden_receipt (initial := table) [] positive later).2
  refine ⟨⟨visible, parent, hidden⟩, retry, State.ensure_replay _ _ _ _ hidden, fun changed different => ?_⟩
  have active := AllocationHistory.persists served.2.2 visible
  simp [register, Service.perform, Authority.perform, AllocationHistory.registry, active, different]

end
end Hydra.Protocol.JobsetRegistration.Realization

/-! Relate a confirmed producer receipt to a later realization alternative.
The authorities may use independent histories and generation numbers. -/

namespace Hydra.Controller.DurableQueue.ReportAssociation

open Hydra.Completion Hydra.Evaluator Hydra.Controller.ReportMaterialization
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Protocol.ReportMaterialization (recorded)
open RealizationEnrollment (Citation)
open Hydra.WP

section
local notation "Row" => Journal.ReportAt (Iets.Report × String)
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String

/-- The original evaluator comparison, including its independent authority.
A replacement producer need not have the registered parent attempt. -/
public structure Producer (Evaluation : Type) where
  /-- Protected history that issued the evaluation grant. -/
  authority : Evaluation
  /-- Exact generation, operation, claimant and charged evaluator work. -/
  call : Call
  /-- Assignment returned for that comparison. -/
  assignment : Nat

/-- A positive lookup is scoped by the realization authority and generation.
The retained association is independent of the work decoded from the report. -/
public abbrev Lookup (Evaluation Realization : Type) :=
  Realization → Key → Option (Producer Evaluation × SelectedIntent)

variable {E R : Type}

/-- The provider must preserve the child registry and faithfully project
the protected producer association into the same by-key answer. -/
public def Faithful (read : Lookup E R) (links : R → Key → Option (Producer E))
    (view : World → Model → Prop) (finish : World) (owner : R) : Prop :=
  ∀ prior, view finish prior → ∀ key parent item, read owner key = some (parent, item) →
    links owner key = some parent ∧ ∃ now, now.Valid ∧ Runtime.Keeps prior now ∧ recorded now item key

/-- A cited first-grant candidate from one retained enrollment. The provider
supplies both the parent assignment and the selected intent at this key. -/
public def Eligible (read : Lookup E R) (owner : R) (parent : Producer E)
    (limits : Array ResourceReservation.Limit) (child : Call) (item : SelectedIntent)
    (report : Citation) (offers : Array Offer) : Prop :=
  read owner child.key = some (parent, item) ∧
  (∃ text json, String.fromUTF8? item.evidence = some text ∧ Lean.Json.parse text = .ok json ∧
    (Capacity.Mode.named limits).decodePlacements json = .ok offers ∧ RealizationEnrollment.citation json = .ok (some report)) ∧
  hasExactOffer (RealizationEnrollment.filter item (some report) offers) child = true

/-- Observation supplied by the producer. Earlier diagnostics at this name
also exclude firstness. The original line stays with the parsed answer. -/
public def First (rows : List Row) (item : SelectedIntent) (job : Iets.Job) : Prop :=
  ∃ earlier row later, rows = earlier ++ row :: later ∧ earlier.length = item.ordinal ∧
    item.origin.name ∉ earlier.map (·.report.1.name) ∧ row.report.1.name = item.origin.name ∧
    row.ordinal = item.ordinal ∧ row.report.1.result = .ok job

/-- Transfer the original report witness through an ordered registration
receipt and a later checked alternative. The producer proof can be the
first occurrence on an open page. No journal append or worker Start is needed. -/
public theorem eligible {registry : Writer} {start finish : World}
    {pairs : List (SelectedIntent × Key)} {initial : Model} {view : World → Model → Prop}
    {read : Lookup E R} {links : R → Key → Option (Producer E)} {owner : R}
    {issued observed : Producer E} {original item : SelectedIntent} {child : Call}
    {report : Citation} {offers : Array Offer} {limits : Array ResourceReservation.Limit}
    {stream : Producer E → List Row} {job : Iets.Job} {index : Nat}
    (calls : Runtime.Rounds registry (fun _ _ => pure ()) start pairs finish) (atIndex : pairs[index]? = some (original, child.key))
    (source : First (stream issued) original job) (codec : ∀ text json citation, String.fromUTF8? original.evidence = some text →
      Lean.Json.parse text = .ok json → RealizationEnrollment.citation json = .ok (some citation) →
        citation.derivation = job.drvPath ∧ citation.outputs = job.outputs)
    (attached : links owner child.key = some issued) (beginning : view start initial)
    (sound : Runtime.Reflects view registry (fun _ _ => pure ())) (lookup : Faithful read links view finish owner)
    (accepted : Eligible read owner observed limits child item report offers) :
    issued = observed ∧ original = item ∧ First (stream observed) item job ∧ child.request.expected = none ∧
    (∃ p ∈ offers, p.operation = child.operation ∧ p.claimant = child.request.claimant ∧ p.descriptor = child.request.descriptor) ∧
    ∃ inner work, Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret child.request.descriptor = .ok (inner, work) ∧
      report.name = original.origin.name ∧ report.ordinal = toString original.ordinal ∧
      original.origin.selection = work.outputName ∧ job.drvPath = work.derivationPath ∧
      work.originStore = some report.originStore ∧ job.outputs.filter (·.1 == work.outputName) = #[(work.outputName, work.outputPath)] := by
  obtain ⟨answer, ⟨text, json, raw, parsed, _, cited⟩, checked⟩ := accepted
  obtain ⟨prior, represented, _, receipts⟩ := calls.retained beginning sound
  obtain ⟨association, now, valid, kept, later⟩ := lookup prior represented _ _ _ answer
  have parent := Option.some.inj (attached.symm.trans association)
  have exactItem := recorded_intent_eq valid (kept _ _ (receipts _ (List.mem_of_getElem? atIndex))) later
  subst item observed; obtain ⟨drv, outputs⟩ := codec text json report raw parsed cited
  obtain ⟨fresh, alternative, inner, work, decoded, name, ordinal, selection, output, path, store, inventory⟩ :=
    (RealizationEnrollment.exact_offer_iff ..).mp checked
  exact ⟨rfl, rfl, source, fresh, alternative, inner, work, decoded, name, ordinal,
    selection.symm.trans output, drv.symm.trans path, store, outputs ▸ inventory⟩

/-- Changing only the producer assignment leaves the complete child
enrollment check unchanged. The same lookup cannot attest that other parent. -/
public theorem crossed_assignment {read : Lookup E R} {owner : R} {parent : Producer E}
    {limits : Array ResourceReservation.Limit} {child : Call} {item : SelectedIntent}
    {report : Citation} {offers : Array Offer}
    (accepted : Eligible read owner parent limits child item report offers) :
    hasExactOffer (RealizationEnrollment.filter item (some report) offers) child = true ∧
    ¬ Eligible read owner {parent with assignment := parent.assignment + 1} limits child item report offers :=
  ⟨accepted.2.2, fun crossed => Nat.ne_of_lt (Nat.lt_succ_self _)
    (congrArg (·.1.assignment) (Option.some.inj (accepted.1.symm.trans crossed.1)))⟩

end
end Hydra.Controller.DurableQueue.ReportAssociation
