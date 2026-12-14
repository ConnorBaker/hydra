module

public import HydraNotifications.Notifications
public import Mathlib.Logic.Relation
import all HydraNotifications.Notifications
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-!
# Notification sweeps at the IO boundary

Use the actual pending read and ordered attempts of a returned sweep.
An empty hint list covers a caller falling back after a listener error.
A blocked listener can prevent a sweep from starting, and a blocked
recipient can prevent its return. Neither case gives a completed trace.
-/

namespace Hydra.Controller.Notifications.Runtime

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {Id Destination Payload Receipt : Type}
local notation "Row" => Occurrence Id Destination Payload
local notation "Result" => Except IO.Error AttemptResult
local notation "Results" => List (Id × Result)
local notation "Ledger" => State Id Destination Payload Receipt

variable [DecidableEq Destination] [DecidableEq Payload]
  (store : Store Id Destination Payload Receipt)
  (receiver : Receiver Id Destination Payload Receipt)

/-- The attempts and results in execution order. Even an error on a row
threads the resulting IO state through the rest of the sweep. -/
public inductive Walk : Token → List Row → Results → Token → Prop where
  /-- Nothing remains to attempt. -/
  | nil {s} : Walk s [] [] s
  /-- Process the next occurrence, continuing after any returned error. -/
  | cons {s u t row rows result results}
      (first : (attempt store receiver row).toBaseIO s = ⟨result, u⟩)
      (rest : Walk u rows results t) :
      Walk s (row :: rows) ((row.id, result) :: results) t

private def one (row : Row) : BaseIO (Id × Result) :=
  (row.id, ·) <$> (attempt store receiver row).toBaseIO

private theorem loop (s : Token) (rows : List Row) (acc : Results) :
    ∃ results t, List.mapM.loop (one store receiver) rows acc s = ⟨acc.reverse ++ results, t⟩ ∧
      Walk store receiver s rows results t := by
  induction rows generalizing acc s with
  | nil => exact ⟨[], s, by rw [List.append_nil]; rfl, .nil⟩
  | cons row rows ih =>
    cases first : (attempt store receiver row).toBaseIO s with
    | mk result u =>
      obtain ⟨results, t, run, rest⟩ := ih u ((row.id, result) :: acc)
      refine ⟨_, _, ?_, .cons first rest⟩
      rw [List.mapM.loop]
      change ST.bind (one store receiver row)
        (fun a => List.mapM.loop (one store receiver) rows (a :: acc)) s = _
      unfold ST.bind
      have h : one store receiver row s = ⟨(row.id, result), u⟩ := by
        change (match (attempt store receiver row).toBaseIO s with
          | ⟨v, w⟩ => ST.Out.mk (row.id, v) w) = _
        rw [first]
      rw [h]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at run
      exact run

variable {store receiver} {s t : Token} {rows : List (Occurrence Id Destination Payload)}
  {results : List (Id × Except IO.Error AttemptResult)}

/-- The sweep's returned keys preserve exact order and multiplicity. -/
public theorem Walk.ids (walk : Walk store receiver s rows results t) :
    results.map Prod.fst = rows.map Occurrence.id := by
  induction walk with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

/-- Each covered row has an actual attempt and a corresponding result.
This includes failures of individual recipients. -/
public theorem Walk.attempted (walk : Walk store receiver s rows results t)
    (row : Row) (member : row ∈ rows) :
    ∃ u v result, (attempt store receiver row).toBaseIO u = ⟨result, v⟩ ∧ (row.id, result) ∈ results := by
  induction walk with
  | nil => cases member
  | cons first _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, _, _, first, .head _⟩
    obtain ⟨_, _, _, step, found⟩ := ih later
    exact ⟨_, _, _, step, .tail _ found⟩

private theorem bind_apply {α β : Type} (x : BaseIO α) (f : α → BaseIO β) (s : Token) :
    (x >>= f) s = f (x s).val (x s).state := by
  change ST.bind x f s = _
  unfold ST.bind
  cases x s
  rfl

variable [BEq Id] (store receiver) (hints : List Id)

/-- A failed inventory read returns the same error without running the loop.
On success every inventory row contributes one attempt in priority order. -/
public theorem reconcile_trace (s : Token) :
    match store.pending s with
    | .error e u => reconcile store receiver hints s = ⟨.error e, u⟩
    | .ok inventory u => ∃ results t, reconcile store receiver hints s = ⟨.ok results, t⟩ ∧
        Walk store receiver u (prioritize hints inventory) results t := by
  unfold reconcile
  cases read : store.pending s with
  | error e u =>
    simp only [bind_apply, EIO.toBaseIO, read]
    rfl
  | ok inventory u =>
    obtain ⟨out, v, run, walk⟩ := loop store receiver u (prioritize hints inventory) []
    refine ⟨out, v, ?_, walk⟩
    simp only [bind_apply, EIO.toBaseIO, read]
    let sweep := List.mapM (one store receiver) (prioritize hints inventory)
    change sweep u = _ at run
    change ST.Out.mk (Except.ok (ε := IO.Error) (sweep u).val) (sweep u).state = _
    rw [run]
    rfl

omit [BEq Id] in
/-- A returned acknowledgement, including a refusal, required precisely
the current pending binding, delivery, successful verification and the
journal reply to that exact receipt. -/
public theorem acknowledgement_iff (row : Row) (reply : WriteResult) :
    attempt store receiver row s = .ok (.acknowledgement reply) t ↔
      ∃ a b c receipt, store.lookup row.id s = .ok (some ⟨row.binding, none⟩) a ∧
        receiver.deliver row a = .ok (some receipt) b ∧
        receiver.verify row receipt b = .ok true c ∧
        store.acknowledge row receipt c = .ok reply t := by
  unfold attempt
  constructor
  · intro h
    obtain ⟨entry, a, found, rest⟩ := Hydra.EST.bind_ok.mp h
    cases entry with
    | none => cases rest
    | some entry =>
      simp only at rest
      split at rest
      · cases rest
      · rename_i same
        obtain ⟨binding, prior⟩ := entry
        have eq : binding = row.binding := of_not_not same
        subst binding
        cases prior with
        | some => cases rest
        | none =>
          obtain ⟨receipt, b, sent, rest⟩ := Hydra.EST.bind_ok.mp rest
          cases receipt with
          | none => cases rest
          | some receipt =>
            obtain ⟨verified, c, checked, rest⟩ := Hydra.EST.bind_ok.mp rest
            cases verified with
            | false => cases rest
            | true =>
              obtain ⟨_, _, ack, ok⟩ := Hydra.EST.bind_ok.mp rest
              cases ok
              exact ⟨a, b, c, receipt, found, sent, checked, ack⟩
  · rintro ⟨a, b, c, receipt, found, sent, checked, ack⟩
    refine Hydra.EST.bind_ok.mpr ⟨_, a, found, ?_⟩
    simp only [ne_eq, not_true_eq_false, ite_false]
    refine Hydra.EST.bind_ok.mpr ⟨_, b, sent, ?_⟩
    refine Hydra.EST.bind_ok.mpr ⟨_, c, checked, ?_⟩
    refine Hydra.EST.bind_ok.mpr ⟨_, t, ack, ?_⟩
    rfl

variable {store receiver hints}

omit [BEq Id] in
/-- Recover the exact inventory occurrence and verified receipt behind
an acknowledgement result in a sweep, including the actual IO calls. -/
public theorem Walk.acknowledged (walk : Walk store receiver s rows results t)
    (id : Id) (reply : WriteResult) (member : (id, .ok (.acknowledgement reply)) ∈ results) :
    ∃ row ∈ rows, row.id = id ∧ ∃ u a b c v receipt,
      store.lookup row.id u = .ok (some ⟨row.binding, none⟩) a ∧
      receiver.deliver row a = .ok (some receipt) b ∧
      receiver.verify row receipt b = .ok true c ∧
      store.acknowledge row receipt c = .ok reply v := by
  induction walk with
  | nil => cases member
  | @cons x y _ row _ result _ first _ ih =>
    rcases List.mem_cons.mp member with current | rest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj current
      have returned : attempt store receiver row x = .ok (.acknowledgement reply) y := by
        unfold EIO.toBaseIO at first
        cases h : attempt store receiver row x <;> rw [h] at first <;> cases first
        rfl
      obtain ⟨a, b, c, receipt, calls⟩ := (acknowledgement_iff ..).mp returned
      exact ⟨row, .head _, rfl, x, a, b, c, y, receipt, calls⟩
    obtain ⟨r, found, calls⟩ := ih rest
    exact ⟨r, .tail _ found, calls⟩

/-- From a complete inventory with one occurrence per key, the returned
keys are exactly the pending keys, once each. Every pending occurrence
has a corresponding attempt on its immutable destination and payload. -/
public theorem complete_sweep {inventory : List Row} {u : Token}
    (state : Ledger)
    (read : store.pending s = .ok inventory u)
    (complete : ∀ row, row ∈ inventory ↔ row ∈ state.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup)
    (run : reconcile store receiver hints s = ⟨.ok results, t⟩) :
    (results.map Prod.fst).Nodup ∧
      (∀ id, id ∈ results.map Prod.fst ↔ ∃ binding, state id = some ⟨binding, none⟩) ∧
      ∀ row ∈ state.journal.pending, ∃ x y result,
        (attempt store receiver row).toBaseIO x = ⟨result, y⟩ ∧ (row.id, result) ∈ results := by
  have trace := reconcile_trace store receiver hints s
  rw [read] at trace
  obtain ⟨out, v, eq, walk⟩ := trace
  cases eq.symm.trans run
  have perm : (results.map Prod.fst).Perm (inventory.map Occurrence.id) := by
    rw [walk.ids]
    exact (prioritize_perm ..).map _
  refine ⟨perm.symm.nodup_iff.mp unique, ?_, ?_⟩
  · intro id
    rw [perm.mem_iff, List.mem_map]
    constructor
    · rintro ⟨⟨_, binding⟩, mem, rfl⟩
      exact ⟨binding, (State.mem_pending_iff ..).mp ((complete _).mp mem)⟩
    · rintro ⟨binding, found⟩
      exact ⟨⟨id, binding⟩, (complete _).mpr ((State.mem_pending_iff ..).mpr found), rfl⟩
  · intro row pending
    exact walk.attempted row ((prioritize_perm ..).mem_iff.mpr ((complete row).mpr pending))

section Preservation

variable [DecidableEq Id] [DecidableEq Receipt]

/-- Intervening journal updates in the same logical scope. Adapters must
justify this relation across storage or listener replacement. -/
public inductive Update : Ledger → Ledger → Prop where
  /-- Register or retry a binding. -/
  | record (state : Ledger) (row : Row) : Update state (state.record row).2
  /-- Submit a receipt, possibly conflicting with the retained one. -/
  | acknowledge (state : Ledger) (row : Row) (r : Receipt) : Update state (state.acknowledge row r).2

variable {initial later : State Id Destination Payload Receipt} {id : Id}
    {binding : Binding Destination Payload} {receipt : Receipt}

omit [BEq Id] in
private theorem retained (steps : Relation.ReflTransGen Update initial later)
    (known : initial id = some ⟨binding, some receipt⟩) :
    later id = some ⟨binding, some receipt⟩ := by
  induction steps with
  | refl => exact known
  | tail _ step ih =>
    cases step with
    | record row =>
      by_cases same : row.id = id
      · simp [State.record, same, ih]
      · unfold State.record
        split <;> simp [Function.update, Ne.symm same, ih]
    | acknowledge row r =>
      by_cases same : row.id = id
      · simp [State.acknowledge, same, ih]
        split <;> exact ih
      · unfold State.acknowledge
        split
        · exact ih
        · split
          · exact ih
          · split <;> simp [Function.update, Ne.symm same, ih]

/-- A committed receipt survives every modeled update even if the writer's
reply was lost. A replacement with a complete current inventory omits its
key regardless of hints. An exact acknowledgement would replay unchanged. -/
public theorem retained_receipt {inventory : List Row} {u : Token} (row : Row)
    (known : initial row.id = some ⟨row.binding, some receipt⟩)
    (steps : Relation.ReflTransGen Update initial later)
    (read : store.pending s = .ok inventory u)
    (complete : ∀ r, r ∈ inventory ↔ r ∈ later.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup)
    (run : reconcile store receiver hints s = ⟨.ok results, t⟩) :
    later row.id = some ⟨row.binding, some receipt⟩ ∧
      later.acknowledge row receipt = (.replayed, later) ∧ row.id ∉ results.map Prod.fst := by
  have same := retained steps known
  refine ⟨same, later.acknowledge_replay row receipt same, fun included => ?_⟩
  obtain ⟨_, found⟩ := ((complete_sweep later read complete unique run).2.1 row.id).mp included
  cases same.symm.trans found

end Preservation
end Hydra.Controller.Notifications.Runtime
