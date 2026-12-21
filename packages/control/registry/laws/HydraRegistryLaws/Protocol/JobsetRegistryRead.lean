module

public import HydraRegistryApi.JobsetRunRegistry
public import HydraSemantics.KeysetScan
public import HydraSessions.RequestReply
public import HydraSessions.AuthorityCall
public import HydraSessions.AuthorityCall.Projection
public import HydraEvaluationLaws.Protocol.EvaluationPrelaunch
public import HydraRegistryLaws.Protocol.JobsetRegistration
public import HydraAuthority.AuthorityPromotion
import all HydraRegistryApi.JobsetRunRegistry
import all HydraSessions.AuthorityCall
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraAuthority.AuthorityPromotion
import HydraSemantics.KeysetScan
import Mathlib.Logic.Function.Basic

/-! A caller reads an already selected logical registry. Each successful
read observes one supplied committed snapshot. The command on the reply
records the call it answers, without prescribing an echo on the wire.
The provider must justify the snapshot and the correspondence of its
methods to these observations. The callable registry uses UInt64 invocation
cursors and starts paging at zero. These choices concern this interface
and place no restriction on the meaning of jobsets in general. -/

namespace Hydra.Protocol.JobsetRegistryRead
open Hydra.Controller.JobsetRunRegistry
open Hydra.Semantics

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

section
variable {Scope Trigger Request Binding : Type}
local notation "Query" => Command Scope Trigger
local notation "Entry" => Trigger × Run Request Binding

/-- The result of the corresponding callable registry method. -/
public abbrev Reply (Request Binding : Type) : Query → Type
  | .lookup .. => Option (Run Request Binding)
  | .latest .. => Option (Trigger × Run Request Binding)
  | .page .. | .inventory .. => Array (Trigger × Run Request Binding)

/-- Dispatch a read unchanged. This imposes no assumptions on the provider. -/
public def read (registry : Registry Scope Trigger Request Binding) : (query : Query) → IO (Reply Request Binding query)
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
  | .lookup scope trigger => ((view.rows scope).find? (fun row => decide (row.1 = trigger))).map Prod.snd
  | .latest scope => (view.rows scope).getLast?
  | .page scope after limit => (KeysetScan.page invocation after.toNat limit (view.rows scope)).toArray
  | .inventory scope => view.listing scope

/-- An accepted observation belongs to this exact query and snapshot. -/
public def Accepts (view : View) (query : Query) (response : Response) : Prop := response = ⟨query, observe view query⟩
/-- Both a successful caller trace and its entire visible event list are
determined by the retained query and the chosen observation. -/
public theorem accepted_iff (view : View) (query : Query) (response : Response) (events) :
    (RequestReply.caller query (Accepts view)).MTr .ready events (.accepted response) ↔
      events = [.request query, .response response] ∧ response = ⟨query, observe view query⟩ :=
  ⟨RequestReply.accepted_trace, fun ⟨h1, h2⟩ => h1 ▸ RequestReply.response_trace h2⟩
/-- Even identical payloads cannot justify an observation attributed to a
different command, for example one with another scope or cursor. -/
public theorem wrong_query (view : View) (sent other : Query) (changed : sent ≠ other)
    (answer : Reply Request Binding other) (events) :
    ¬ (RequestReply.caller sent (Accepts view)).MTr .ready events (.accepted ⟨other, answer⟩) := fun trace =>
  changed (congrArg Sigma.fst ((accepted_iff _ _ _ _).mp trace).2.symm)
/-- A read leaves the reference snapshot unchanged. -/
public def perform (view : View) (query : Query) : Response × View := (⟨query, observe view query⟩, view)
open AuthorityCall in
/-- The projected Mech endpoints can deliver the same observation the
caller accepts. The two generic roles act as caller and registry. -/
public theorem exchange_trace (view : View) (query : Query) (old : Value Query Response)
    (response : Response) (events)
    (trace : (RequestReply.caller query (Accepts view)).MTr .ready events (.accepted response)) :
    ∃ final : Configuration Query Response,
      endpointLts.MTr (initial (fun q answer => (perform view q).1 = answer) query old)
        [.com .client .service (.request query : Value Query Response),
         .com .service .client (.response query response : Value Query Response)] final ∧
      final.store .client () = .response query response ∧ ∀ role, final.net role = .nil := by
  rw [((accepted_iff _ _ _ _).mp trace).2]
  exact AuthorityCall.exchange_trace (perform := perform) view query old
private theorem find_iff (rows : List Entry) (unique : rows.Pairwise (fun a b => a.1 ≠ b.1))
    (trigger : Trigger) (run : Run Request Binding) :
    (rows.find? (fun row => decide (row.1 = trigger))).map Prod.snd = some run ↔ (trigger, run) ∈ rows := by
  induction rows with
  | nil => simp
  | cons first tail ih =>
    obtain ⟨apart, rest⟩ := List.pairwise_cons.mp unique
    by_cases same : first.1 = trigger
    · have absent : (trigger, run) ∉ tail := fun mem => apart _ mem same
      simp [List.find?, same, absent]; grind
    · simp [List.find?, same, ih rest]; grind
/-- Lookup and inventory agree on the entire run in a common snapshot,
even when the inventory is presented in a different order. -/
public theorem lookup_iff (view : View) (scope : Scope) (trigger : Trigger) (run : Run Request Binding) :
    observe view (.lookup scope trigger) = some run ↔ (trigger, run) ∈ observe view (.inventory scope) := by
  rw [observe, find_iff _ (view.unique scope), ← (view.complete scope).mem_iff]; simp [observe]
/-- The earlier latest reply supplies a cut. Restricting a later page to
that cut recovers the exact original page, assuming prefix preservation
only for the queried scope. -/
public theorem page_at_cut (before later : View) (scope : Scope) (after : UInt64) (limit : Nat)
    (cut : Entry) (latest : observe before (.latest scope) = some cut) (retained : before.rows scope <+: later.rows scope) :
    (observe later (.page scope after limit)).toList.takeWhile (fun row => decide (invocation row ≤ invocation cut)) =
      (observe before (.page scope after limit)).toList := by
  obtain ⟨_, extended⟩ := retained
  have ordered := later.ordered scope; rw [← extended] at ordered
  have below : ∀ row ∈ before.rows scope, invocation row ≤ invocation cut := by
    obtain ⟨_, split⟩ := List.getLast?_eq_some_iff.mp latest
    have initial := before.ordered scope; rw [split] at initial ⊢
    rintro row mem; rcases List.mem_append.mp mem with earlier | last
    · exact Nat.le_of_lt ((List.pairwise_append.mp initial).2.2 row earlier cut (by simp))
    · exact (List.mem_singleton.mp last) ▸ le_refl _
  simp only [observe, List.toList_toArray, ← extended]
  exact KeysetScan.page_at_cut invocation after.toNat (invocation cut) limit _ _ below
    ((List.pairwise_append.mp ordered).2.2 cut (List.mem_of_getLast? latest))
/-- A previously found run is stable when the queried scope appends
registrations. The statement does not extend to an absent lookup. -/
public theorem lookup_retained (before later : View) (scope : Scope) (trigger : Trigger)
    (run : Run Request Binding) (found : observe before (.lookup scope trigger) = some run)
    (retained : before.rows scope <+: later.rows scope) : observe later (.lookup scope trigger) = some run := by
  rw [observe, find_iff _ (before.unique scope)] at found
  rw [observe, find_iff _ (later.unique scope)]; exact retained.subset found
/-- With two registrations, the second row alone is an exact page after
the first invocation. It is strictly after zero and fits a one-row limit,
yet relabeling that payload as the initial page would skip the first row. -/
public theorem skipped_first (view : View) (scope : Scope) (first second : Entry) (rows : view.rows scope = [first, second]) :
    0 < invocation second ∧ observe view (.page scope first.2.attempt.invocation 1) = #[second] ∧
    ∀ events, ¬ (RequestReply.caller (.page scope 0 1) (Accepts view)).MTr .ready events
      (.accepted ⟨.page scope 0 1, #[second]⟩) := by
  have positive := view.positive scope first (by simp [rows])
  have ordered := view.ordered scope; rw [rows] at ordered
  have lt := (List.pairwise_cons.mp ordered).1 second (by simp); have later := Nat.lt_trans positive lt
  refine ⟨later, (by change (KeysetScan.page invocation (invocation first) 1 (view.rows scope)).toArray = _; simp [KeysetScan.page, KeysetScan.pending, rows, lt]), fun events trace => ?_⟩
  have eq := eq_of_heq (Sigma.mk.inj ((accepted_iff _ _ _ _).mp trace).2).2
  have ne : second ≠ first := fun h => (Nat.ne_of_lt lt) (congrArg invocation h.symm)
  simp [observe, KeysetScan.page, KeysetScan.pending, rows, positive, later, ne] at eq

end

section
open AuthorityCall
variable {Scope Trigger Request Binding Key : Type} [DecidableEq Trigger]
local notation "Query" => Command Scope Trigger
local notation "Response" => Σ q : Query, Reply Request Binding q

/-- At this snapshot the registry endpoint computes exactly the reply
relation used by the caller. -/
public theorem endpointLts_eq (view : Snapshot Scope Trigger Request Binding) :
    endpointLts (Request := Query) (Reply := Response) = serviceLts ∧
      initial (fun q answer => (perform view q).1 = answer) = initial (Accepts view) :=
  ⟨rfl, congrArg initial (funext₂ fun _ _ => propext eq_comm)⟩
/-- For this attributed reply type, a check against any query with the same
key suffices exactly when the key identifies the entire query. -/
public theorem query_key_iff (view : Snapshot Scope Trigger Request Binding) (key : Query → Key) (old : Value Query Response) :
    (∀ sent events reply, (RequestReply.caller sent (AcceptsBy key (Accepts view))).MTr
      .ready events (.accepted reply) → Projected (Accepts view) sent old events) ↔ Function.Injective key := by
  rw [acceptsBy_sound_iff]
  refine ⟨fun factors sent other same => ?_, fun inj a b same => by rw [inj same]⟩
  have valid : Accepts view other ⟨other, observe view other⟩ := rfl
  rw [← factors same] at valid; exact congrArg Sigma.fst valid.symm
/-- A collision admits the other query's attributed observation locally.
No completed synchronous exchange for the sent query has this trace. -/
public theorem misattributed_reply (view : Snapshot Scope Trigger Request Binding) (key : Query → Key)
    (sent other : Query) (same : key sent = key other) (changed : sent ≠ other) (old : Value Query Response) :
    let reply : Response := ⟨other, observe view other⟩
    let events := [RequestReply.Event.request sent, .response reply]
    (RequestReply.caller sent (AcceptsBy key (Accepts view))).MTr .ready events (.accepted reply) ∧
      ¬ Projected (Accepts view) sent old events := by
  intro reply events
  refine ⟨RequestReply.response_trace ⟨other, same, rfl⟩, fun projected => ?_⟩
  obtain ⟨answer, trace⟩ := projected_iff.mp projected
  obtain ⟨eq, _⟩ := RequestReply.accepted_trace trace
  dsimp only [events] at eq; cases eq
  exact wrong_query view sent other changed (observe view other) events trace

end

section
open Hydra.Evaluator.Journal (Attempt)
open JobsetRegistration
variable {Scope Trigger Request Binding : Type}
local notation "Entry" => Trigger × Run Request Binding
local notation "View" => Snapshot Scope Trigger Request Binding
local notation "Writer" => Authority Trigger Request Binding Attempt

/-- The authority at one scope holds exactly the given bindings.
This relation forgets order and repeated copies of the same row.
The read snapshot separately enforces order and trigger uniqueness. -/
public def Represents (authority : Writer) (rows : List Entry) : Prop :=
  ∀ trigger run, authority.history trigger = some run ↔ (trigger, run) ∈ rows
/-- Replays, conflicts and exhaustion leave the traversal unchanged. -/
public def record (rows : List Entry) (trigger : Trigger) : Registration Request Binding → List Entry
  | .accepted run => rows ++ [(trigger, run)]
  | _ => rows
variable [DecidableEq Trigger]
/-- Pointwise agreement at one scope suffices to recover the exact
binding map independently of the inventory presentation order. -/
public theorem represents_iff (authority : Writer) (view : View) (scope : Scope) :
    Represents authority (view.rows scope) ↔ ∀ trigger, authority.history trigger = observe view (.lookup scope trigger) := by
  have listed (trigger : Trigger) (run : Run Request Binding) :
      observe view (.lookup scope trigger) = some run ↔ (trigger, run) ∈ view.rows scope := by
    rw [lookup_iff, observe, ← (view.complete scope).mem_iff]; simp
  exact ⟨fun rep trigger => Option.ext fun run => (rep trigger run).trans (listed trigger run).symm,
    fun exactRows trigger run => by rw [exactRows, listed]⟩
variable [DecidableEq Request]
/-- The reference registration transition extends the represented map
exactly by the accepted row. Invocation order is an allocator obligation. -/
public theorem perform_rows {authority : Writer} {rows : List Entry}
    (rep : Represents authority rows) (call : Call Trigger Request) :
    Represents (authority.perform call).2 (record rows call.address (authority.perform call).1) := by
  unfold Represents at rep; unfold Authority.perform; split
  · split <;> exact rep
  · rename_i absent; split
    · intro trigger run; by_cases same : trigger = call.address
      · subst trigger; simp [Function.update, record, ← rep, absent, eq_comm]
      · simp [Function.update, record, same, ← rep]
    · exact rep
/-- The exclusive cursor after a scope's current last registration. -/
public def cursor (rows : List Entry) : UInt64 := (rows.getLast?.map (fun row => row.2.attempt.invocation)).getD 0
omit [DecidableEq Request] in
/-- A one-row page after a retained cut exposes the next registration,
even when additional registrations have already followed it. -/
public theorem next_after_prefix (view : View) (scope : Scope) (rows : List Entry) (row : Entry)
    (retained : rows ++ [row] <+: view.rows scope) : observe view (.page scope (cursor rows) 1) = #[row] := by
  obtain ⟨_, split⟩ := retained; rw [List.append_assoc, List.singleton_append] at split
  have ordered := view.ordered scope; rw [← split] at ordered
  obtain ⟨sorted, _, cross⟩ := List.pairwise_append.mp ordered
  have bounds : (∀ earlier ∈ rows, invocation earlier ≤ (cursor rows).toNat) ∧ (cursor rows).toNat < invocation row := by
    cases last : rows.getLast? with
    | none => obtain rfl := List.getLast?_eq_none_iff.mp last; exact ⟨by simp, view.positive scope row (by rw [← split]; simp)⟩
    | some cut =>
      have key : (cursor rows).toNat = invocation cut := by simp [cursor, last, invocation]
      rw [key]; refine ⟨?_, cross cut (List.mem_of_getLast? last) row (by simp)⟩
      obtain ⟨_, eq⟩ := List.getLast?_eq_some_iff.mp last; rw [eq] at sorted ⊢
      rintro earlier mem; rcases List.mem_append.mp mem with h | h
      · exact Nat.le_of_lt ((List.pairwise_append.mp sorted).2.2 earlier h cut (by simp))
      · exact (List.mem_singleton.mp h) ▸ le_refl _
  have skipped : KeysetScan.pending invocation (cursor rows).toNat rows = [] :=
    List.filter_eq_nil_iff.mpr fun earlier mem h => Nat.not_lt_of_ge (bounds.1 earlier mem) (of_decide_eq_true h)
  unfold KeysetScan.pending at skipped
  simp [observe, KeysetScan.page, KeysetScan.pending, ← split, List.filter_append, skipped, bounds.2]
/-- Protect the registration before depending on it, even when its
acknowledgement is lost. A later applied snapshot may lag the writer.
It recovers the exact registration immediately after the prior cursor
and by trigger, and the replacement can replay the original receipt.
The binding comes from the reference allocator. The adapter must relate
that choice to the candidate supplied on the fresh call. -/
public theorem protected_registration_read
    (before replacement : Writer) (call : Call Trigger Request) (binding : Binding) (attempt : Attempt)
    (rows : List Entry) (view : View) (scope : Scope) {start finish : AuthorityPromotion.State Entry} {epoch : Nat}
    (initial : Represents before rows) (fresh : before.history call.address = none)
    (allocated : before.allocate before.history call = some (binding, attempt))
    (protectedRows : record rows call.address (before.perform call).1 <+: start.protectedLog)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step start finish)
    (served : finish.CanServe epoch (view.rows scope)) (active : Represents replacement finish.writer.observation) :
    let run : Run Request Binding := ⟨call.submission, binding, attempt⟩
    observe view (.lookup scope call.address) = some run ∧ (call.address, run) ∈ observe view (.inventory scope) ∧
    observe view (.page scope (cursor rows) 1) = #[(call.address, run)] ∧ replacement.perform call = (.replayed run, replacement) ∧
    ∃ events : List (Option (AuthorityCall.Event (Call Trigger Request) (Registration Request Binding))),
      events.filterMap id = [.call call, .cut call, .call call, .response call (.replayed run)] ∧
      (AuthorityCall.network Authority.perform call Preserves).MTr (before, .ready) events (replacement, .answered (.replayed run)) := by
  let run : Run Request Binding := ⟨call.submission, binding, attempt⟩
  have seen := protectedRows.trans (AuthorityPromotion.State.served_prefix_of_steps steps served)
  have preserved : Preserves (before.perform call).2 replacement := fun trigger r known =>
    (active trigger r).mpr ((seen.trans served.2.2).subset ((perform_rows initial call trigger r).mp known))
  have prefixRows : rows ++ [(call.address, run)] <+: view.rows scope := by simpa [Authority.perform, fresh, allocated, record, run] using seen
  have listed : (call.address, run) ∈ observe view (.inventory scope) := by
    rw [observe, ← Array.mem_toList_iff, (view.complete scope).mem_iff]; exact prefixRows.subset (by simp)
  exact ⟨(lookup_iff _ _ _ _).mpr listed, listed, next_after_prefix _ _ _ _ prefixRows,
    lost_reply_replayed before replacement call binding attempt fresh allocated preserved⟩
/-- A fresh allocation behind the retained cursor can preserve every
binding and the latest row. Both snapshots are individually ordered, but
traversal from the earlier cut misses the newly discoverable trigger. -/
public theorem backfill_behind_cursor :
    ∃ (earlier later : Snapshot Unit Bool Unit Unit) (before : Authority Bool Unit Unit Attempt) (added : Run Unit Unit),
      let call : Call Bool Unit := ⟨true, ()⟩
      let after := (before.perform call).2
      Represents before (earlier.rows ()) ∧ Represents after (later.rows ()) ∧
      (before.perform call).1 = .accepted added ∧ Preserves before after ∧
      observe earlier (.lookup () true) = none ∧ observe later (.lookup () true) = some added ∧
      observe earlier (.latest ()) = observe later (.latest ()) ∧
      added.attempt.invocation < cursor (earlier.rows ()) ∧
      observe later (.page () (cursor (earlier.rows ())) 1) = #[] ∧ ¬ earlier.rows () <+: later.rows () := by
  let old : Run Unit Unit := ⟨(), (), ⟨3, 0⟩⟩; let added : Run Unit Unit := ⟨(), (), ⟨2, 0⟩⟩
  let earlier : Snapshot Unit Bool Unit Unit :=
    ⟨fun _ => [(false, old)], fun _ _ h => (List.mem_singleton.mp h) ▸ Nat.zero_lt_succ _,
      fun _ => by simp, fun _ => by simp, fun _ => #[(false, old)], fun _ => List.Perm.refl _⟩
  let later : Snapshot Unit Bool Unit Unit :=
    ⟨fun _ => [(true, added), (false, old)],
      fun _ _ h => by rcases List.mem_cons.mp h with rfl | h <;> simp_all [invocation, old, added],
      fun _ => by simp [invocation, old, added], fun _ => by simp, fun _ => #[(true, added), (false, old)], fun _ => List.Perm.refl _⟩
  let before : Authority Bool Unit Unit Attempt := ⟨fun t => if t then none else some old, fun _ _ => some ((), added.attempt)⟩
  refine ⟨earlier, later, before, added, (represents_iff before earlier ()).mpr fun t => by cases t <;> rfl,
    (represents_iff _ later ()).mpr fun t => by cases t <;> rfl, rfl, ?_, rfl, rfl, rfl, Nat.lt_succ_self 2, rfl, fun ⟨_, eq⟩ => by cases eq⟩
  intro t r h; cases t <;> first | exact h | contradiction

end
end Hydra.Protocol.JobsetRegistryRead
