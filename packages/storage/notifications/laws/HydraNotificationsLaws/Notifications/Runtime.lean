module

public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Cslib.Foundations.Control.Monad.IsMonadHom.List
public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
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

section MonadLaws

/-- Effect signature for durable notification store and receiver operations. -/
public inductive NotifyOp (Id Destination Payload Receipt : Type) : Type → Type where
  | record (occ : Occurrence Id Destination Payload) : NotifyOp Id Destination Payload Receipt WriteResult
  | acknowledge (occ : Occurrence Id Destination Payload) (receipt : Receipt) :
      NotifyOp Id Destination Payload Receipt WriteResult
  | lookup (id : Id) :
      NotifyOp Id Destination Payload Receipt (Option (Entry Destination Payload Receipt))
  | pending : NotifyOp Id Destination Payload Receipt (List (Occurrence Id Destination Payload))
  | deliver (occ : Occurrence Id Destination Payload) :
      NotifyOp Id Destination Payload Receipt (Option Receipt)
  | verify (occ : Occurrence Id Destination Payload) (receipt : Receipt) :
      NotifyOp Id Destination Payload Receipt Bool

/-- Interpret `NotifyOp` into any monad `m` using a `StoreM` and `ReceiverM`. -/
@[expose] public def NotifyOp.interp {m : Type → Type _}
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt) :
    {ι : Type} → NotifyOp Id Destination Payload Receipt ι → m ι
  | _, .record occ => store.record occ
  | _, .acknowledge occ receipt => store.acknowledge occ receipt
  | _, .lookup id => store.lookup id
  | _, .pending => store.pending
  | _, .deliver occ => receiver.deliver occ
  | _, .verify occ receipt => receiver.verify occ receipt

/-- Canonical free-monad store lifting every operation into `FreeM (NotifyOp ...)`. -/
@[expose] public def freeStore (Id Destination Payload Receipt : Type) :
    StoreM (Cslib.FreeM (NotifyOp Id Destination Payload Receipt)) Id Destination Payload Receipt where
  record occ := Cslib.FreeM.lift (.record occ)
  acknowledge occ receipt := Cslib.FreeM.lift (.acknowledge occ receipt)
  lookup id := Cslib.FreeM.lift (.lookup id)
  pending := Cslib.FreeM.lift .pending

/-- Canonical free-monad receiver lifting every operation into `FreeM (NotifyOp ...)`. -/
@[expose] public def freeReceiver (Id Destination Payload Receipt : Type) :
    ReceiverM (Cslib.FreeM (NotifyOp Id Destination Payload Receipt)) Id Destination Payload Receipt where
  deliver occ := Cslib.FreeM.lift (.deliver occ)
  verify occ receipt := Cslib.FreeM.lift (.verify occ receipt)

/-- Free-monad syntax tree of `attemptM`. -/
@[expose] public def attemptFree (row : Row) :
    Cslib.FreeM (NotifyOp Id Destination Payload Receipt) AttemptResult :=
  attemptM (freeStore Id Destination Payload Receipt) (freeReceiver Id Destination Payload Receipt) row

/-- Free-monad syntax tree of `reconcileM`. -/
@[expose] public def reconcileFree (hints : List Id) :
    Cslib.FreeM (NotifyOp Id Destination Payload Receipt) (List (Id × AttemptResult)) :=
  reconcileM (freeStore Id Destination Payload Receipt) (freeReceiver Id Destination Payload Receipt) hints

omit [BEq Id] in
/-- Any monad homomorphism commutes with `attemptM`. -/
public theorem map_attemptM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (row : Row) :
    f (attemptM store receiver row) =
      attemptM (store.map f) (receiver.map f) row := by
  simp only [attemptM, StoreM.map, ReceiverM.map, hf.map_bind]
  congr 1; funext entry
  cases entry with
  | none => exact hf.map_pure _
  | some e =>
    dsimp only
    split
    · exact hf.map_pure _
    · split
      · exact hf.map_pure _
      · simp only [hf.map_bind]
        congr 1; funext receipt
        cases receipt with
        | none => exact hf.map_pure _
        | some r =>
          simp only [hf.map_bind]
          congr 1; funext ok
          cases ok
          · exact hf.map_pure _
          · simp only [ite_true, hf.map_bind]
            congr 1; funext ack
            exact hf.map_pure _

/-- Any monad homomorphism commutes with `reconcileM`. -/
public theorem map_reconcileM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (hints : List Id) :
    f (reconcileM store receiver hints) =
      reconcileM (store.map f) (receiver.map f) hints := by
  simp only [reconcileM, StoreM.map, hf.map_bind]
  congr 1; funext inventory
  rw [hf.map_listMapM]
  congr 1; funext row
  simp only [Function.comp_apply, hf.map_map]
  rw [map_attemptM f hf]
  rfl

/-- Monad homomorphisms commuting with the error catcher commute with `sweepWithM`. -/
public theorem map_sweepWithM {m : Type → Type _} {m' : Type → Type _}
    {n : Type → Type _} {n' : Type → Type _} [Monad m] [Monad m'] [Monad n] [Monad n']
    {ε : Type}
    (f : ∀ {α}, m α → m' α) (hf : Cslib.IsMonadHom m m' f)
    (g : ∀ {α}, n α → n' α) (hg : Cslib.IsMonadHom n n' g)
    (catchErr : ∀ {α}, m α → n (Except ε α))
    (catchErr' : ∀ {α}, m' α → n' (Except ε α))
    (hcatch : ∀ {α} (x : m α), g (catchErr x) = catchErr' (f x))
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (hints : List Id) :
    g (sweepWithM catchErr store receiver hints) =
      sweepWithM catchErr' (store.map f) (receiver.map f) hints := by
  simp only [sweepWithM, StoreM.map, hg.map_bind, hcatch]
  congr 1; funext inventory
  cases inventory with
  | error cause => exact hg.map_pure _
  | ok rows =>
    simp only [hg.map_bind, hg.map_pure]
    congr 1
    rw [hg.map_listMapM]
    congr 1; funext row
    simp only [Function.comp_apply, hg.map_map, hcatch]
    rw [map_attemptM f hf]
    rfl

omit [BEq Id] in
/-- Interpreting `attemptFree` into any lawful monad `m` equals `attemptM`. -/
public theorem liftM_attemptFree {m : Type → Type _} [Monad m] [LawfulMonad m]
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (row : Row) :
    (attemptFree row).liftM (NotifyOp.interp store receiver) = attemptM store receiver row := by
  unfold attemptFree
  refine (map_attemptM (fun {α} x => x.liftM (NotifyOp.interp store receiver))
    (Cslib.FreeM.isMonadHom_liftM (NotifyOp.interp store receiver))
    (freeStore Id Destination Payload Receipt) (freeReceiver Id Destination Payload Receipt) row).trans ?_
  congr 1
  · simp [freeStore, StoreM.map, NotifyOp.interp]
  · simp [freeReceiver, ReceiverM.map, NotifyOp.interp]

/-- Interpreting `reconcileFree` into any lawful monad `m` equals `reconcileM`. -/
public theorem liftM_reconcileFree {m : Type → Type _} [Monad m] [LawfulMonad m]
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (hints : List Id) :
    (reconcileFree hints).liftM (NotifyOp.interp store receiver) = reconcileM store receiver hints := by
  unfold reconcileFree
  refine (map_reconcileM (fun {α} x => x.liftM (NotifyOp.interp store receiver))
    (Cslib.FreeM.isMonadHom_liftM (NotifyOp.interp store receiver))
    (freeStore Id Destination Payload Receipt) (freeReceiver Id Destination Payload Receipt) hints).trans ?_
  congr 1
  · simp [freeStore, StoreM.map, NotifyOp.interp]
  · simp [freeReceiver, ReceiverM.map, NotifyOp.interp]

omit [BEq Id] in
/-- Universal property of `attemptFree`: any interpreter extending `NotifyOp.interp` agrees with `attemptM`. -/
public theorem attemptFree_unique {m : Type → Type _} [Monad m] [LawfulMonad m]
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (row : Row)
    {interp : Cslib.FreeM (NotifyOp Id Destination Payload Receipt) AttemptResult → m AttemptResult}
    (h : Cslib.FreeM.Interprets (NotifyOp.interp store receiver) interp) :
    interp (attemptFree row) = attemptM store receiver row := by
  rw [h.eq]
  exact liftM_attemptFree store receiver row

/-- Universal property of `reconcileFree`: any interpreter extending `NotifyOp.interp` agrees with `reconcileM`. -/
public theorem reconcileFree_unique {m : Type → Type _} [Monad m] [LawfulMonad m]
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (hints : List Id)
    {interp : Cslib.FreeM (NotifyOp Id Destination Payload Receipt) (List (Id × AttemptResult)) →
      m (List (Id × AttemptResult))}
    (h : Cslib.FreeM.Interprets (NotifyOp.interp store receiver) interp) :
    interp (reconcileFree hints) = reconcileM store receiver hints := by
  rw [h.eq]
  exact liftM_reconcileFree store receiver hints

section
set_option experimental.vcgen true

private theorem base_bind {α β : Type} {x : BaseIO α} {f : α → BaseIO β} {a : α} {b : β}
    {s₀ u₀ t₀ : Token} (hx : x s₀ = .mk a u₀) (hf : f a u₀ = .mk b t₀) :
    (x >>= f) s₀ = .mk b t₀ := by
  generalize hk : f = k
  apply Triple.BaseIO_of
  vcgen
  · rename_i a' u' h1 b' t' h2
    rw [hx] at h1; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h1
    rw [← hk, hf] at h2; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h2; rfl
  · rename_i a' u' h1 b' t' h2
    rw [hx] at h1; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h1
    rw [← hk, hf] at h2; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj h2; rfl

section
omit [BEq Id] [DecidableEq Destination] [DecidableEq Payload]

/-- `EIO.toBaseIO` is a monad homomorphism from `EIO ε` to `ExceptT ε BaseIO`. -/
public theorem isMonadHom_toBaseIO (ε : Type) :
    Cslib.IsMonadHom (EIO ε) (ExceptT ε BaseIO)
      (fun {α} (x : EIO ε α) => (x.toBaseIO : ExceptT ε BaseIO α)) := by
  refine Cslib.IsMonadHom.mk' (fun a => ?_) (fun x y => ?_)
  · change (EIO.toBaseIO (pure a) : BaseIO _) = pure (f := BaseIO) (Except.ok a)
    funext s
    rw [EIO.toBaseIO_eq, Triple.ok_of (x := (pure a : EIO ε _)) (a := a) (s := s) (t := s) (by vcgen)]
    exact (Triple.BaseIO_of (by vcgen)).symm
  · have hbind : (x.toBaseIO >>= fun a => (y a).toBaseIO : ExceptT ε BaseIO _) =
        ((x.toBaseIO : BaseIO _) >>= ExceptT.bindCont (fun a => (y a).toBaseIO)) := rfl
    change (EIO.toBaseIO (x >>= y) : BaseIO _) = _
    rw [hbind]
    funext s
    cases hx : x s with
    | error e s' =>
      rw [EIO.toBaseIO_eq, EIO.bind_of_error _ hx]
      exact (base_bind (EIO.toBaseIO_eq_error.mpr hx)
        (Triple.BaseIO_of (by dsimp only [ExceptT.bindCont]; vcgen))).symm
    | ok a s' =>
      rw [EIO.toBaseIO_eq, EIO.bind_of_ok _ hx]
      cases hy : (y a) s' with
      | error e t =>
        exact (base_bind (EIO.toBaseIO_eq_ok.mpr hx) (EIO.toBaseIO_eq_error.mpr hy)).symm
      | ok b t =>
        exact (base_bind (EIO.toBaseIO_eq_ok.mpr hx) (EIO.toBaseIO_eq_ok.mpr hy)).symm

end

/-- When `store.pending` succeeds, `reconcile` partitions the inventory into the hinted
prefix followed by the unhinted suffix via `List.mapM_append`. -/
public theorem reconcile_partition {store : Store Id Destination Payload Receipt}
    {receiver : Receiver Id Destination Payload Receipt}
    {hints : List Id} {s u : Token} {inventory : List Row}
    (read : store.pending s = .ok inventory u) :
    reconcile store receiver hints s =
      (do
        let hinted ← (inventory.filter fun occ : Row => hints.contains occ.id).mapM
          (oneWithM EIO.toBaseIO store.toM receiver.toM)
        let rest ← (inventory.filter fun occ : Row => !hints.contains occ.id).mapM
          (oneWithM EIO.toBaseIO store.toM receiver.toM)
        pure (Except.ok (hinted ++ rest)) : BaseIO _) u := by
  cases hres : ((prioritize hints inventory).mapM
      (oneWithM EIO.toBaseIO store.toM receiver.toM) : BaseIO _) u with
  | mk out v =>
    have hrun : reconcile store receiver hints s = ⟨.ok out, v⟩ := by
      unfold reconcile
      exact base_bind (EIO.toBaseIO_eq_ok.mpr read)
        (base_bind hres (Triple.BaseIO_of (by vcgen)))
    have hpart :
        ((prioritize hints inventory).mapM (oneWithM EIO.toBaseIO store.toM receiver.toM) >>=
          fun xs => pure (Except.ok (ε := IO.Error) xs) : BaseIO _) =
        (do
          let hinted ← (inventory.filter fun occ : Row => hints.contains occ.id).mapM
            (oneWithM EIO.toBaseIO store.toM receiver.toM)
          let rest ← (inventory.filter fun occ : Row => !hints.contains occ.id).mapM
            (oneWithM EIO.toBaseIO store.toM receiver.toM)
          pure (Except.ok (ε := IO.Error) (hinted ++ rest)) : BaseIO _) := by
      unfold prioritize
      rw [List.mapM_append]
      simp only [bind_assoc, pure_bind]
    have hrhs : (do
        let hinted ← (inventory.filter fun occ : Row => hints.contains occ.id).mapM
          (oneWithM EIO.toBaseIO store.toM receiver.toM)
        let rest ← (inventory.filter fun occ : Row => !hints.contains occ.id).mapM
          (oneWithM EIO.toBaseIO store.toM receiver.toM)
        pure (Except.ok (ε := IO.Error) (hinted ++ rest)) : BaseIO _) u = ⟨.ok out, v⟩ := by
      rw [← hpart]
      exact base_bind hres (Triple.BaseIO_of (by vcgen))
    exact hrun.trans hrhs.symm

end

omit [BEq Id] in
/-- Folding `attemptFree` into any target algebra yields the exact six-branch decision tree. -/
public theorem foldFreeM_attemptFree {β : Type}
    (onValue : AttemptResult → β)
    (onEffect : {ι : Type} → NotifyOp Id Destination Payload Receipt ι → (ι → β) → β)
    (row : Row) :
    Cslib.FreeM.foldFreeM onValue onEffect (attemptFree row) =
      onEffect (.lookup row.id) (fun
        | none => onValue .staleObservation
        | some entry =>
          if entry.binding ≠ row.binding then onValue .staleObservation
          else if entry.receipt.isSome then onValue .alreadyAcknowledged
          else onEffect (.deliver row) (fun
            | none => onValue .noReceipt
            | some receipt => onEffect (.verify row receipt) (fun
              | false => onValue .rejectedReceipt
              | true => onEffect (.acknowledge row receipt) (fun reply =>
                onValue (.acknowledgement reply))))) := by
  simp only [attemptFree, attemptM, freeStore, freeReceiver, Cslib.FreeM.foldFreeM_lift_bind']
  congr 1; funext entry
  cases entry with
  | none => rfl
  | some e =>
    dsimp only
    split
    · rfl
    · split
      · rfl
      · simp only [Cslib.FreeM.foldFreeM_lift_bind']
        congr 1; funext receipt
        cases receipt with
        | none => rfl
        | some rc =>
          simp only [Cslib.FreeM.foldFreeM_lift_bind']
          congr 1; funext ok
          cases ok <;> rfl

end MonadLaws

end Hydra.Controller.Notifications.Runtime
