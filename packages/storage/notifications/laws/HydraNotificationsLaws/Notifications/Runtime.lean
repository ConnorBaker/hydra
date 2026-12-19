module

public import HydraNotifications.Notifications.Runtime
public import HydraNotifications.Notifications
public import HydraNotificationsLaws.Notifications
public import Mathlib.Logic.Relation
import all HydraNotifications.Notifications
import HydraFoundationProof.WP
import all HydraNotifications.Notifications.Runtime

namespace Hydra.Controller.Notifications.Runtime

open Hydra.WP Std.WP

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

section
set_option experimental.vcgen true

private theorem loop (s : Token) (rows : List Row) (acc : Results) :
    ∃ results t, List.mapM.loop (one store receiver) rows acc s = ⟨acc.reverse ++ results, t⟩ ∧
      Walk store receiver s rows results t := by
  induction rows generalizing acc s with
  | nil =>
    refine ⟨[], s, ?_, .nil⟩
    rw [List.append_nil, List.mapM.loop]
    apply Triple.BaseIO_of; vcgen
  | cons row rows ih =>
    cases first : (attempt store receiver row).toBaseIO s with
    | mk result u =>
      obtain ⟨results, t, run, rest⟩ := ih u ((row.id, result) :: acc)
      refine ⟨_, _, ?_, .cons first rest⟩
      have hone : one store receiver row s = ⟨(row.id, result), u⟩ := by
        apply Triple.BaseIO_of
        unfold one
        vcgen
        · rw [EIO.toBaseIO_eq_ok.mpr ‹_›] at first; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj first; rfl
        · rw [EIO.toBaseIO_eq_ok.mpr ‹_›] at first; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj first; rfl
        · rw [EIO.toBaseIO_eq_error.mpr ‹_›] at first; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj first; rfl
        · rw [EIO.toBaseIO_eq_error.mpr ‹_›] at first; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj first; rfl
      rw [List.mapM.loop]
      apply Triple.BaseIO_of
      vcgen
      · rename_i r1 u1 h1 r2 u2 h2
        rw [hone] at h1
        obtain ⟨hpair, rfl⟩ := ST.Out.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        rw [run] at h2
        obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h2
        simp
      · rename_i r1 u1 h1 r2 u2 h2
        rw [hone] at h1
        obtain ⟨hpair, rfl⟩ := ST.Out.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        rw [run] at h2
        obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h2
        rfl

end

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

variable [BEq Id] (store receiver) (hints : List Id)

section
set_option experimental.vcgen true

/-- A failed inventory read returns the same error without running the loop.
On success every inventory row contributes one attempt in priority order. -/
public theorem reconcile_trace (s : Token) :
    match store.pending s with
    | .error e u => reconcile store receiver hints s = ⟨.error e, u⟩
    | .ok inventory u => ∃ results t, reconcile store receiver hints s = ⟨.ok results, t⟩ ∧
        Walk store receiver u (prioritize hints inventory) results t := by
  have base_bind {α β : Type} {x : BaseIO α} {f : α → BaseIO β} {a : α} {b : β} {s₀ u₀ t₀ : Token}
      (hx : x s₀ = .mk a u₀) (hf : f a u₀ = .mk b t₀) : (x >>= f) s₀ = .mk b t₀ := by
    generalize hk : f = k
    apply Triple.BaseIO_of
    vcgen
    · rename_i a' u' h1 b' t' h2
      rw [hx] at h1
      obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h1
      rw [← hk, hf] at h2
      obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h2
      rfl
    · rename_i a' u' h1 b' t' h2
      rw [hx] at h1
      obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h1
      rw [← hk, hf] at h2
      obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h2
      rfl
  unfold reconcile
  cases read : store.pending s with
  | error e u =>
    exact base_bind (EIO.toBaseIO_eq_error.mpr read) (Triple.BaseIO_of (by vcgen))
  | ok inventory u =>
    obtain ⟨out, v, run, walk⟩ := loop store receiver u (prioritize hints inventory) []
    refine ⟨out, v, ?_, walk⟩
    have hrun : (List.mapM (one store receiver) (prioritize hints inventory)) u = ⟨out, v⟩ := by
      simpa [List.mapM] using run
    exact base_bind (EIO.toBaseIO_eq_ok.mpr read)
      (base_bind hrun (Triple.BaseIO_of (by vcgen)))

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
    have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : World}
        (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
      apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    obtain ⟨entry, a, hlook, h⟩ := step h
    cases entry with
    | none => exfalso; apply Triple.of_ok h; vcgen; simp_all
    | some e =>
      dsimp only at h
      split at h
      · exfalso; apply Triple.of_ok h; vcgen; simp_all
      · rename_i same
        obtain ⟨binding, prior⟩ := e
        have eq : binding = row.binding := of_not_not same
        subst binding
        cases prior with
        | some val =>
          simp only [Option.isSome_some, ↓reduceIte] at h
          exfalso; apply Triple.of_ok h; vcgen; simp_all
        | none =>
          obtain ⟨receipt, b, hdel, h⟩ := step h
          cases receipt with
          | none => exfalso; apply Triple.of_ok h; vcgen; simp_all
          | some rc =>
            obtain ⟨ver, c, hchk, h⟩ := step h
            cases ver with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              exfalso; apply Triple.of_ok h; vcgen; simp_all
            | true =>
              simp only [↓reduceIte] at h
              obtain ⟨reply', t', hack, heq⟩ := step h
              have hrep : reply' = reply ∧ t' = t := by
                apply Triple.of_ok heq; vcgen <;> simp_all
              obtain ⟨rfl, rfl⟩ := hrep
              exact ⟨a, b, c, rc, hlook, hdel, hchk, hack⟩
  · rintro ⟨a, b, c, receipt, found, sent, checked, ack⟩
    rw [EIO.bind_of_ok _ found]
    simp only [ne_eq, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [EIO.bind_of_ok _ sent]
    dsimp only
    rw [EIO.bind_of_ok _ checked]
    simp only [↓reduceIte]
    rw [EIO.bind_of_ok _ ack]
    apply Triple.ok_of; vcgen

end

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
      have returned : attempt store receiver row x = .ok (.acknowledgement reply) y :=
        EIO.toBaseIO_eq_ok.mp first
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

variable {initial later : State Id Destination Payload Receipt} {id : Id}
    {binding : Binding Destination Payload} {receipt : Receipt}

omit [BEq Id] in

public theorem retained (steps : Relation.ReflTransGen Update initial later)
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
