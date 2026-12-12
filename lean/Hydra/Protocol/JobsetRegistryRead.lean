module

public import Hydra.Controller.JobsetRunRegistry
public import Hydra.Controller.JobsetRunRegistry.Recovery
public import Hydra.Protocol.Placement.Exchange
public import Hydra.Protocol.ShardDelegation
import all Hydra.Controller.JobsetRunRegistry
import all Hydra.Controller.JobsetRunRegistry.Recovery

/-! A caller reads an already selected logical registry. Each successful
read observes one supplied committed snapshot. The command on the reply
records the call it answers, without prescribing an echo on the wire.
The provider must justify the snapshot and the correspondence of its
methods to these observations. The callable registry uses UInt64 invocation
cursors and starts paging at zero. These choices concern this interface
and place no restriction on the meaning of jobsets in general. -/

namespace Hydra.Protocol.JobsetRegistryRead

open Hydra.Controller.JobsetRunRegistry
open Hydra.Protocol.Placement

/-- One scoped read, including every selector used by the caller. -/
public inductive Command (Scope Trigger : Type) where
  /-- The original registration for one occurrence. -/
  | lookup (scope : Scope) (trigger : Trigger)
  /-- The last fresh registration in the scope. -/
  | latest (scope : Scope)
  /-- A bounded page after an exclusive invocation cursor. -/
  | page (scope : Scope) (after : UInt64) (limit : Nat)
  /-- All registrations in the scope. -/
  | inventory (scope : Scope)

variable {Scope Trigger Request Binding : Type}
local notation "Query" => Command Scope Trigger
local notation "Entry" => Trigger × Run Request Binding

/-- The result of the corresponding callable registry method. -/
public abbrev Reply (Request Binding : Type) : Query → Type
  | .lookup .. => Option (Run Request Binding)
  | .latest .. => Option (Trigger × Run Request Binding)
  | .page .. | .inventory .. => Array (Trigger × Run Request Binding)

/-- Dispatch a read unchanged. This imposes no assumptions on the provider. -/
public def read (registry : Registry Scope Trigger Request Binding) :
    (query : Query) → IO (Reply Request Binding query)
  | .lookup scope trigger => registry.lookup scope trigger
  | .latest scope => registry.latest scope
  | .page scope after limit => registry.page scope after limit
  | .inventory scope => registry.inventory scope

/-- The invocation key used by the existing page and recovery semantics. -/
public def invocation (row : Entry) : Nat := row.2.attempt.invocation.toNat

/-- A committed observation of the selected authority. Scope can include
tenant identity. Inventory presentation is free to vary independently of
the registration order used for latest and page. Lookup and inventory
agreement uses only unique triggers and a complete listing. Positive,
increasing invocation keys support paging from the initial zero cursor. -/
public structure Snapshot (Scope Trigger Request Binding : Type) where
  /-- Registration order within each scope. -/
  rows : Scope → List (Trigger × Run Request Binding)
  /-- Invocation zero is reserved for the initial cursor. -/
  positive : ∀ scope row, row ∈ rows scope → 0 < invocation row
  /-- Later registrations have strictly greater invocation keys. -/
  ordered : ∀ scope, (rows scope).Pairwise (fun a b => invocation a < invocation b)
  /-- A trigger identifies at most one retained occurrence per scope. -/
  unique : ∀ scope, (rows scope).Pairwise (fun a b => a.1 ≠ b.1)
  /-- The presentation used by a full inventory read. -/
  listing : Scope → Array (Trigger × Run Request Binding)
  /-- Every occurrence is presented exactly once. -/
  complete : ∀ scope, (listing scope).toList.Perm (rows scope)

local notation "View" => Snapshot Scope Trigger Request Binding
local notation "Response" => Σ q : Query, Reply Request Binding q
variable [DecidableEq Trigger]

/-- Interpret one read against the supplied history, independent of routing. -/
public def observe (view : View) : (query : Query) → Reply Request Binding query
  | .lookup scope trigger =>
    ((view.rows scope).find? (fun row => decide (row.1 = trigger))).map Prod.snd
  | .latest scope => (view.rows scope).getLast?
  | .page scope after limit =>
    (Recovery.page invocation after.toNat (min limit maxPageSize) (view.rows scope)).toArray
  | .inventory scope => view.listing scope

/-- An accepted observation belongs to this exact query and snapshot. -/
public def Accepts (view : View) (query : Query) (response : Response) : Prop :=
  response = ⟨query, observe view query⟩

/-- Both a successful caller trace and its entire visible event list are
determined by the retained query and the chosen observation. -/
public theorem accepted_iff (view : View) (query : Query) (response : Response) (events) :
    (Exchange.caller query (Accepts view)).MTr .ready events (.accepted response) ↔
      events = [.request query, .response response] ∧ response = ⟨query, observe view query⟩ := by
  refine ⟨Exchange.accepted_trace, ?_⟩
  rintro ⟨rfl, valid⟩
  exact Exchange.response_trace valid

/-- Even identical payloads cannot justify an observation attributed to a
different command, for example one with another scope or cursor. -/
public theorem wrong_query (view : View) (sent other : Query) (changed : sent ≠ other)
    (answer : Reply Request Binding other) (events) :
    ¬ (Exchange.caller sent (Accepts view)).MTr .ready events (.accepted ⟨other, answer⟩) := by
  intro trace
  exact changed (congrArg Sigma.fst ((accepted_iff _ _ _ _).mp trace).2.symm)

/-- A read leaves the reference snapshot unchanged. -/
public def perform (view : View) (query : Query) : Response × View :=
  (⟨query, observe view query⟩, view)

open ShardDelegation in
/-- The projected Mech endpoints can deliver the same observation the
caller accepts. The two generic roles act as caller and registry. -/
public theorem exchange_trace (view : View) (query : Query) (old : Value Query Response)
    (response : Response) (events)
    (trace : (Exchange.caller query (Accepts view)).MTr .ready events (.accepted response)) :
    ∃ final : Configuration Query Response,
      (endpointLts perform view).MTr (initial query old)
        [.com .worker .parent (.request query), .com .parent .worker (.response query response)] final ∧
      final.store .worker () = .response query response ∧ ∀ role, final.net role = .nil := by
  rw [((accepted_iff _ _ _ _).mp trace).2]
  exact ShardDelegation.exchange_trace (perform := perform) view query old

private theorem find_iff (rows : List Entry)
    (unique : rows.Pairwise (fun a b => a.1 ≠ b.1)) (trigger : Trigger) (run : Run Request Binding) :
    (rows.find? (fun row => decide (row.1 = trigger))).map Prod.snd = some run ↔
      (trigger, run) ∈ rows := by
  induction rows with
  | nil => simp
  | cons first tail ih =>
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp unique
    obtain ⟨t, r⟩ := first
    by_cases same : t = trigger
    · subst t
      have absent : (trigger, run) ∉ tail := fun mem => apart _ mem rfl
      simp [List.find?, absent, eq_comm]
    · simp [List.find?, same, Ne.symm same, ih rest]

/-- Lookup and inventory agree on the entire run in a common snapshot,
even when the inventory is presented in a different order. -/
public theorem lookup_iff (view : View) (scope : Scope) (trigger : Trigger) (run : Run Request Binding) :
    observe view (.lookup scope trigger) = some run ↔
      (trigger, run) ∈ observe view (.inventory scope) := by
  rw [observe, find_iff _ (view.unique scope), ← (view.complete scope).mem_iff]
  simp [observe]

/-- The earlier latest reply supplies a cut. Restricting a later page to
that cut recovers the exact original page, assuming prefix preservation
only for the queried scope. -/
public theorem page_at_cut (before later : View) (scope : Scope) (after : UInt64) (limit : Nat)
    (cut : Entry) (latest : observe before (.latest scope) = some cut)
    (retained : before.rows scope <+: later.rows scope) :
    (observe later (.page scope after limit)).toList.takeWhile
        (fun row => decide (invocation row ≤ invocation cut)) =
      (observe before (.page scope after limit)).toList := by
  obtain ⟨tail, extended⟩ := retained
  have ordered := later.ordered scope
  rw [← extended] at ordered
  have above := (List.pairwise_append.mp ordered).2.2 cut (List.mem_of_getLast? latest)
  have below : ∀ row ∈ before.rows scope, invocation row ≤ invocation cut := by
    obtain ⟨front, split⟩ := List.getLast?_eq_some_iff.mp latest
    have initial := before.ordered scope
    rw [split] at initial ⊢
    intro row mem
    rcases List.mem_append.mp mem with earlier | last
    · exact Nat.le_of_lt ((List.pairwise_append.mp initial).2.2 row earlier cut (by simp))
    · exact (List.mem_singleton.mp last) ▸ le_refl _
  simp only [observe, List.toList_toArray, ← extended]
  exact Recovery.page_at_cut invocation after.toNat (invocation cut) (min limit maxPageSize)
    _ _ below above

/-- A previously found run is stable when the queried scope appends
registrations. The statement does not extend to an absent lookup. -/
public theorem lookup_retained (before later : View) (scope : Scope) (trigger : Trigger)
    (run : Run Request Binding) (found : observe before (.lookup scope trigger) = some run)
    (retained : before.rows scope <+: later.rows scope) :
    observe later (.lookup scope trigger) = some run := by
  rw [observe, find_iff _ (before.unique scope)] at found
  rw [observe, find_iff _ (later.unique scope)]
  exact retained.subset found

/-- With two registrations, the second row alone is an exact page after
the first invocation. It is strictly after zero and fits a one-row limit,
yet relabeling that payload as the initial page would skip the first row. -/
public theorem skipped_first (view : View) (scope : Scope) (first second : Entry)
    (rows : view.rows scope = [first, second]) :
    0 < invocation second ∧
    observe view (.page scope first.2.attempt.invocation 1) = #[second] ∧
    ∀ events, ¬ (Exchange.caller (.page scope 0 1) (Accepts view)).MTr .ready events
      (.accepted ⟨.page scope 0 1, #[second]⟩) := by
  have positive := view.positive scope first (by simp [rows])
  have ordered := view.ordered scope
  rw [rows] at ordered
  have lt := (List.pairwise_cons.mp ordered).1 second (by simp)
  have later := Nat.lt_trans positive lt
  have after : observe view (.page scope first.2.attempt.invocation 1) = #[second] := by
    change (Recovery.page invocation (invocation first) (min 1 maxPageSize) (view.rows scope)).toArray = _
    simp [Recovery.page, Recovery.pending, rows, lt, maxPageSize]
  refine ⟨later, after, ?_⟩
  intro events trace
  have eq := eq_of_heq (Sigma.mk.inj ((accepted_iff _ _ _ _).mp trace).2).2
  have ne : second ≠ first := fun h => (Nat.ne_of_lt lt) (congrArg invocation h.symm)
  simp [observe, Recovery.page, Recovery.pending, rows, positive, later, maxPageSize, ne] at eq

end Hydra.Protocol.JobsetRegistryRead
