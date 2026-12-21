module

public import HydraQueue.NamedEvaluationMaterialization.Delivery
public import HydraQueue.NamedEvaluationMaterialization.PlacementSet
public import HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
public import HydraQueue.NamedEvaluationMaterialization.Successor.VisitM
public import HydraCompletionApi.EvidencedCompletion
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraFoundationProof.WP
public import Cslib.Foundations.Control.Monad.IsMonadHom
import all HydraQueue.NamedEvaluationMaterialization.Delivery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.EvidencedCompletion
import all HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
import all HydraQueue.NamedEvaluationMaterialization.Successor.VisitM

namespace Hydra.Controller.NamedEvaluationMaterialization.Delivery

/-- Translating every delivery callback through a monad homomorphism commutes
with `deliverM`. -/
public theorem map_deliverM {m n : Type → Type} [Monad m] [Monad n]
    {Work Page Item Offer Ticket Key Out : Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f) (ops : Ops m Work Page Item Offer Ticket Key Out) :
    f (deliverM ops) = deliverM (ops.map f) := by
  simp only [deliverM, Ops.map, h.map_bind]; congr 1; funext _; congr 1; funext opt
  cases opt with
  | none => exact h.map_pure none
  | some _ => simp only [h.map_bind]; (repeat (congr 1; funext _)); exact h.map_pure _

/-- Running `ReaderT` on `deliverM` applies the environment uniformly across all
callbacks. -/
public theorem deliverM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Work Page Item Offer Ticket Key Out : Type}
    (ops : Ops (ReaderT ρ m) Work Page Item Offer Ticket Key Out) (r : ρ) :
    (deliverM ops).run r = deliverM (ops.map fun {_} x => x.run r) :=
  map_deliverM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

/-- Lifting an underlying monadic delivery into `StateT` leaves state untouched. -/
public theorem deliverM_stateT_lift {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Work Page Item Offer Ticket Key Out : Type}
    (ops : Ops m Work Page Item Offer Ticket Key Out) (s : σ) :
    (deliverM (ops.map (MonadLift.monadLift : ∀ {α}, m α → StateT σ m α))).run s = (·, s) <$> deliverM ops := by
  rw [← map_deliverM MonadLift.monadLift Cslib.IsMonadHom.monadLift ops]
  change (deliverM ops >>= fun x => pure (x, s)) = (·, s) <$> deliverM ops; rw [bind_pure_comp]

namespace Repair

/-- Translating every repair callback through a monad homomorphism commutes
with `repairM`. -/
public theorem map_repairM {m n : Type → Type} [Monad m] [Monad n]
    {Staged Pending Completed Key Out : Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f) (ops : Ops m Staged Pending Completed Key Out) :
    f (repairM ops) = repairM (ops.map f) := by
  simp only [repairM, Ops.map, h.map_bind]; congr 1; funext ⟨_, status⟩
  cases status <;>
    (simp only [h.map_bind, h.map_pure]; congr 1; funext _; congr 1; funext ⟨_, pending'⟩;
      congr 1; funext _; cases pending' <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_bind, h.map_pure])

/-- Running `ReaderT` on `repairM` threads the environment uniformly across all
callbacks. -/
public theorem repairM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Staged Pending Completed Key Out : Type}
    (ops : Ops (ReaderT ρ m) Staged Pending Completed Key Out) (r : ρ) :
    (repairM ops).run r = repairM (ops.map fun {_} x => x.run r) :=
  map_repairM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

/-- Lifting an underlying monadic repair into `ExceptT` preserves outcomes. -/
public theorem repairM_exceptT_lift {ε : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Staged Pending Completed Key Out : Type} (ops : Ops m Staged Pending Completed Key Out) :
    (repairM (ops.map (MonadLift.monadLift : ∀ {α}, m α → ExceptT ε m α))).run = Except.ok <$> repairM ops := by
  rw [← map_repairM MonadLift.monadLift Cslib.IsMonadHom.monadLift ops]; rfl

end Repair

end Hydra.Controller.NamedEvaluationMaterialization.Delivery

/-! ### Placement set resolution laws -/

namespace Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery

open Hydra.Completion
open RealizationHandoff (SelectedIntent)

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Dispatch" => GrantRecovery.Dispatch UInt64 UInt64 String

variable {rule : Rule} {limits : Array ResourceReservation.Limit} {expected retained : SelectedIntent} {key : Key}
  {group : Fin rule.placements.size → Input} (d : Discovery rule limits expected retained) (ok : d.inputs key = .ok group)

/-- First-assignment dispatch supplied to the worker for one alternative. -/
public def Input.initial (row : Input) : Dispatch :=
  ⟨row.call.operation, row.call.request.claimant, 0, row.call.request.descriptor⟩

include ok in
/-- Exactly the selected index can commit at this pending comparison. The
guard compares claimant and assignment. Distinct claimants are essential. -/
public theorem resolve_initial {cut : Ledger} {i : Fin rule.placements.size}
    (selected : cut.pendingDispatch key = some (group i).initial) (j : Fin rule.placements.size) (outcome : Outcome) :
    (cut.resolve key (group j).call.request.claimant 0 outcome).1 = if j = i then .committed else .stale := by
  have pending := cut.pending_dispatch_authority key selected
  unfold GrantRecovery.State.pendingDispatch at selected; rw [pending] at selected
  cases current : cut.currentRecord key with
  | none => simp [current] at selected
  | some pair =>
    simp only [current, Input.initial] at selected pending
    split at selected <;> try contradiction
    rename_i granted; have owner := congrArg (Option.map (·.claimant)) selected; simp only [Option.map_some, Option.some.injEq] at owner
    by_cases same : j = i
    · subst j; simp [GrantRecovery.State.resolve, pending, current, granted, owner, Authorized.State.resolve]
    · simp [GrantRecovery.State.resolve, pending, current, granted, owner, same, Ne.symm (d.separate ok same).2.2.2]

include ok in
/-- With evidence, the selected index commits exactly its proposed decision.
An alternative leaves the whole state unchanged, even with equal evidence. -/
public theorem resolve_evidenced {cut : Evidenced.State UInt64 UInt64 String ByteArray} {i : Fin rule.placements.size}
    (selected : cut.authority.pendingDispatch key = some (group i).initial)
    (j : Fin rule.placements.size) (decision : Evidenced.Decision ByteArray) :
    let result := cut.resolve key (group j).call.request.claimant 0 decision
    if j = i then result.1 = .committed ∧ result.2.read key = .terminal decision else result = (.stale, cut) := by
  have actual := d.resolve_initial ok selected j decision.status; dsimp only; split
  · rename_i same; rw [ite_eq_left same] at actual; exact cut.resolve_committed _ _ _ _ actual
  · rename_i different; rw [ite_eq_right different] at actual; simp [Evidenced.State.resolve, actual]

include ok in
/-- A fresh replacement of this pending dispatch wins assignment one,
even if it reuses the claimant and descriptor. The exact first operation
continues to replay assignment zero but can no longer resolve anything. -/
public theorem replaced {cut : Ledger} {i : Fin rule.placements.size}
    (selected : cut.pendingDispatch key = some (group i).initial)
    (recorded : cut.records (key, (group i).call.operation) = some ⟨(group i).call.request, .granted 0⟩)
    (operation : UInt64) (fresh : cut.records (key, operation) = none) (who : UInt64) (descriptor : String) :
    let replacement : GrantRecovery.Request UInt64 String := ⟨who, some 0, descriptor⟩
    let next := cut.grant key operation replacement
    (∀ outcome, (cut.resolve key (group i).call.request.claimant 0 outcome).1 = .committed) ∧
    next.1 = .recorded (.granted 1) ∧ next.2.pendingDispatch key = some ⟨operation, who, 1, descriptor⟩ ∧
    ∀ last, Relation.ReflTransGen GrantRecovery.State.Step next.2 last →
      ∀ outcome, last.grant key (group i).call.operation (group i).call.request = (.recorded (.granted 0), last) ∧
        last.resolve key (group i).call.request.claimant 0 outcome = (.stale, last) := by
  intro request next
  have pending : cut.authority key = .pending (some 0) := cut.pending_dispatch_authority key selected
  have won : (cut.authority.assign key request.expected).1 = some 1 := by simp [request, Authorized.State.assign, pending]
  have dispatch := cut.fresh_grant_dispatch key operation request 1 fresh won
  refine ⟨fun outcome => by simpa using d.resolve_initial ok selected i outcome,
    by simp [next, GrantRecovery.State.grant, fresh, GrantRecovery.State.remember, won], dispatch, fun last steps outcome => ?_⟩
  have distinct : (group i).call.operation ≠ operation := fun same => by rw [same, fresh] at recorded; contradiction
  exact GrantRecovery.State.replay_superseded steps key _ _ outcome
    (by simp [next, GrantRecovery.State.grant, fresh, GrantRecovery.State.remember, Semantics.WithReceipts.updateKey, distinct, recorded])
    (newer := 1) (by rw [next.2.pending_dispatch_authority key dispatch]; rfl) (by decide)

end Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery

/-! ### Successor reconciliation laws -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

open Hydra.WP Std.WP

/-- A confirmed transfer either reused a ticket or accepted one while
active. Both paths completed repair for that same discovered transfer. -/
public theorem confirmed {a : Actions α} {s t : World} (ok : run a s = .ok true t) :
    (∃ u, a.discover s = .ok none u ∧ a.ordinary u = .ok true t) ∨
    ∃ d u v, a.discover s = .ok (some d) u ∧
      (a.selected d u = .ok true v ∨
        ∃ w, a.selected d u = .ok false w ∧ a.active d = true ∧ a.accept d w = .ok true v) ∧
      a.repair d v = .ok () t := by
  apply Triple.of_ok ok; unfold run runM; set_option experimental.vcgen true in vcgen; all_goals try (exfalso; grind)
  · subst_vars; exact .inr ⟨_, _, _, ‹_›, .inl ‹_›, ‹_›⟩
  · simp only [Bool.not_eq_true] at *; subst_vars; exact .inr ⟨_, _, _, ‹_›, .inr ⟨_, ‹_›, ‹_›, ‹_›⟩, ‹_›⟩
  · subst_vars; cases Option.eq_none_iff_forall_ne_some.mpr ‹_›; exact .inl ⟨_, ‹_›, ‹_›⟩

/-- Without a ticket the inactive path returns at the read cut. -/
public theorem inactive {a : Actions α} {s u t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (empty : a.selected d u = .ok false t) (stale : a.active d = false) :
    run a s = .ok false t := by
  apply Triple.ok_of; unfold run runM; set_option experimental.vcgen true in vcgen <;> simp_all

/-- With a ticket even a terminal transfer uses only repair after the read. -/
public theorem retained {a : Actions α} {s u v t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (seen : a.selected d u = .ok true v) (repaired : a.repair d v = .ok () t) :
    run a s = .ok true t := by
  apply Triple.ok_of; unfold run runM; set_option experimental.vcgen true in vcgen <;> simp_all

/-- Translating every callback through a monad homomorphism commutes with
reconciliation. -/
public theorem map_runM {m n : Type → Type} [Monad m] [Monad n] (f : ∀ {β}, m β → n β) (h : Cslib.IsMonadHom m n f) (a : Ops m α) :
    f (runM a) = runM (a.map f) := by
  simp only [runM, Ops.map, h.map_bind]; congr 1; funext opt; rcases opt with _ | d; · rfl
  simp only [h.map_bind]; congr 1; funext seen; cases seen <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_bind, h.map_pure]
  by_cases act : a.active d <;> simp only [act, Bool.false_eq_true, ↓reduceIte, h.map_bind, h.map_pure]
  congr 1; funext accepted; cases accepted <;> simp [h.map_bind, h.map_pure]

/-- Running `ReaderT` on reconciliation applies the environment uniformly to
every callback. -/
public theorem runM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (a : Ops (ReaderT ρ m) α) (r : ρ) :
    (runM a).run r = runM (a.map fun {_} x => x.run r) :=
  map_runM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) a

/-- Characterization of `ExceptT` reconciliation: any failing step aborts
without invoking subsequent callbacks. -/
public theorem runM_exceptT {ε : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (a : Ops (ExceptT ε m) α) :
    (runM a).run = (a.discover.run >>= fun
      | .error e => pure (.error e) | .ok none => a.ordinary.run
      | .ok (some d) => (a.selected d).run >>= fun
        | .error e => pure (.error e)
        | .ok true => (a.repair d).run >>= fun | .error e => pure (.error e) | .ok () => pure (.ok true)
        | .ok false =>
          if a.active d then (a.accept d).run >>= fun
            | .error e => pure (.error e) | .ok false => pure (.ok false)
            | .ok true => (a.repair d).run >>= fun | .error e => pure (.error e) | .ok () => pure (.ok true)
          else pure (.ok false)) := by
  simp only [runM, ExceptT.run_bind]; congr 1; funext opt; rcases opt with _ | _ | d <;> try rfl
  simp only [ExceptT.run_bind]; congr 1; funext seen; rcases seen with _ | seen <;> try rfl
  cases seen <;> simp only [Bool.false_eq_true, ↓reduceIte, ExceptT.run_bind, ExceptT.run_pure]
  · by_cases act : a.active d <;> simp only [act, Bool.false_eq_true, ↓reduceIte, ExceptT.run_pure, ExceptT.run_bind]
    congr 1; funext accepted; rcases accepted with _ | accepted <;> try rfl
    cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, ExceptT.run_pure, ExceptT.run_bind]
    congr 1; funext rep; cases rep <;> rfl
  · congr 1; funext rep; cases rep <;> rfl

/-- Lifting an underlying effect into `ExceptT` preserves reconciliation. -/
public theorem runM_exceptT_lift {ε : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (a : Ops m α) :
    (runM (a.map (MonadLift.monadLift : ∀ {β}, m β → ExceptT ε m β))).run = Except.ok <$> runM a := by
  rw [← map_runM MonadLift.monadLift Cslib.IsMonadHom.monadLift a]; rfl

/-- Characterization of `StateT` reconciliation threading state strictly in
callback order. -/
public theorem runM_stateT {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (a : Ops (StateT σ m) α) (s : σ) :
    (runM a).run s = (a.discover.run s >>= fun
      | (none, u) => a.ordinary.run u
      | (some d, u) => (a.selected d).run u >>= fun
        | (true, w) => (a.repair d).run w >>= fun ((), t) => pure (true, t)
        | (false, w) => if a.active d then (a.accept d).run w >>= fun
            | (false, v) => pure (false, v) | (true, v) => (a.repair d).run v >>= fun ((), t) => pure (true, t)
          else pure (false, w)) := by
  simp only [runM, StateT.run_bind]; congr 1; funext ⟨opt, u⟩; rcases opt with _ | d; · rfl
  simp only [StateT.run_bind]; congr 1; funext ⟨seen, w⟩; cases seen <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure]
  by_cases act : a.active d <;> simp only [act, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, StateT.run_bind]
  congr 1; funext ⟨accepted, v⟩; cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, StateT.run_bind]

/-- Lifting an underlying effect into `StateT` leaves the initial state intact. -/
public theorem runM_stateT_lift {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (a : Ops m α) (s : σ) :
    (runM (a.map (MonadLift.monadLift : ∀ {β}, m β → StateT σ m β))).run s = (·, s) <$> runM a := by
  rw [← map_runM MonadLift.monadLift Cslib.IsMonadHom.monadLift a]
  change (runM a >>= fun x => pure (x, s)) = (·, s) <$> runM a; rw [bind_pure_comp]

/-- Pure trace events for `Reconciliation.runM`. -/
public inductive TraceEvent (α : Type) where
  | discover | ordinary | selected (transfer : α) | accept (transfer : α) | repair (transfer : α)
  deriving DecidableEq, Repr

/-- Pure execution trace for `Reconciliation.runM`. -/
public abbrev Trace (α : Type) := List (TraceEvent α)

/-- Pure `StateT Trace Id` instance recording each reconciliation callback. -/
@[expose] public def traceOps {α : Type} (discover : Option α) (ordinary : Bool) (selected active accept : α → Bool) :
    Ops (StateT (Trace α) Id) α where
  discover := fun tr => (discover, tr ++ [.discover]); ordinary := fun tr => (ordinary, tr ++ [.ordinary])
  selected := fun d tr => (selected d, tr ++ [.selected d]); active := active
  accept := fun d tr => (accept d, tr ++ [.accept d]); repair := fun d tr => ((), tr ++ [.repair d])

public theorem trace_ordinary {α : Type} (ordinary : Bool) (selected active accept : α → Bool) (tr : Trace α) :
    (runM (traceOps none ordinary selected active accept)).run tr = (ordinary, tr ++ [.discover, .ordinary]) := by
  rw [runM_stateT]; simp [traceOps, StateT.run, Bind.bind, List.append_assoc]

public theorem trace_retained {α : Type} (d : α) (ordinary : Bool) (selected active accept : α → Bool)
    (h : selected d = true) (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr = (true, tr ++ [.discover, .selected d, .repair d]) := by
  rw [runM_stateT]; simp [traceOps, StateT.run, Bind.bind, pure, h, List.append_assoc]

public theorem trace_inactive {α : Type} (d : α) (ordinary : Bool) (selected active accept : α → Bool)
    (hs : selected d = false) (ha : active d = false) (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr = (false, tr ++ [.discover, .selected d]) := by
  rw [runM_stateT]; simp [traceOps, StateT.run, Bind.bind, pure, hs, ha]

public theorem trace_accept_refused {α : Type} (d : α) (ordinary : Bool) (selected active accept : α → Bool)
    (hs : selected d = false) (ha : active d = true) (hc : accept d = false) (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr = (false, tr ++ [.discover, .selected d, .accept d]) := by
  rw [runM_stateT]; simp [traceOps, StateT.run, Bind.bind, pure, hs, ha, hc, List.append_assoc]

public theorem trace_accepted {α : Type} (d : α) (ordinary : Bool) (selected active accept : α → Bool)
    (hs : selected d = false) (ha : active d = true) (hc : accept d = true) (tr : Trace α) :
    (runM (traceOps (some d) ordinary selected active accept)).run tr = (true, tr ++ [.discover, .selected d, .accept d, .repair d]) := by
  rw [runM_stateT]; simp [traceOps, StateT.run, Bind.bind, pure, hs, ha, hc, List.append_assoc]

end Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

/-! ### Visit and poll laws -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor

open Hydra.WP Std.WP

/-- Translating every callback of `visitM` through a monad homomorphism
commutes with `visitM`. -/
public theorem map_visitM {m n : Type → Type} [Monad m] [Monad n]
    {Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : VisitOps m Recovered Store Admission Error Matched Confirmed) : f (visitM ops) = visitM (ops.map f) := by
  simp only [visitM, VisitOps.map, h.map_bind]; congr 1; funext optRec; cases optRec <;> simp only [h.map_bind, h.map_pure]
  congr 1; funext _; congr 1; funext optAdm; cases optAdm <;> simp only [h.map_bind, h.map_pure]
  congr 1; funext cmp; rcases cmp with _ | _ | _ <;> simp only [h.map_bind, h.map_pure]
  congr 1; funext disp; cases disp <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_pure]

/-- Running `ReaderT` on `visitM` threads the environment uniformly across all
callbacks. -/
public theorem visitM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    (ops : VisitOps (ReaderT ρ m) Recovered Store Admission Error Matched Confirmed) (r : ρ) :
    (visitM ops).run r = visitM (ops.map fun {_} x => x.run r) :=
  map_visitM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

/-- Translating every callback of `pollM` through a monad homomorphism commutes
with `pollM`. -/
public theorem map_pollM {m n : Type → Type} [Monad m] [Monad n] {Discovery Visit : Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f) (ops : PollOps m Discovery Visit) :
    f (pollM ops) = pollM (ops.map f) := by
  simp only [pollM, PollOps.map, h.map_bind]; congr 1; funext optD; cases optD with
  | none => exact h.map_pure PollResult.ordinary
  | some d =>
    simp only [h.map_bind]; congr 1; funext hasTicket; cases hasTicket with
    | true => simp only [↓reduceIte, h.map_bind]; congr 1; funext _; exact h.map_pure PollResult.repaired
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; by_cases act : ops.active d
      · simp only [act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h.map_bind]; congr 1; funext v; exact h.map_pure (PollResult.visited v)
      · simp only [Bool.eq_false_iff.mpr act, Bool.not_false, ↓reduceIte, h.map_pure]

/-- Running `ReaderT` on `pollM` threads the environment uniformly across all
callbacks. -/
public theorem pollM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Discovery Visit : Type} (ops : PollOps (ReaderT ρ m) Discovery Visit) (r : ρ) :
    (pollM ops).run r = pollM (ops.map fun {_} x => x.run r) :=
  map_pollM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

section
set_option experimental.vcgen true

/-- If `ops.recover` returns `none`, `visitM` returns `.skipped` immediately. -/
public theorem visitM_ok_skipped_of_recover_none
    {ε Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    {ops : VisitOps (EIO ε) Recovered Store Admission Error Matched Confirmed} {s t : World}
    (h : ops.recover s = .ok none t) : visitM ops s = .ok .skipped t := by
  unfold visitM; rw [EIO.bind_of_ok _ h]; exact EIO.pure_eq VisitResult.skipped t

/-- Invert a successful `visitM` returning `.matched result` in `EIO`. -/
public theorem visitM_ok_matched
    {ε Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    {ops : VisitOps (EIO ε) Recovered Store Admission Error Matched Confirmed} {result : Matched} {s t : World}
    (ok : visitM ops s = .ok (.matched result) t) :
    ∃ rec store admission confirmed a b d f,
      ops.recover s = .ok (some rec) a ∧ ops.reopen rec a = .ok store b ∧ ops.begin store rec b = .ok (some admission) d ∧
      ops.compare rec d = .ok (.ok (some confirmed)) f ∧ ops.dispatched store rec f = .ok true t ∧
      result = ops.finish rec admission confirmed := by
  unfold visitM at ok
  obtain ⟨_ | rec, a, hrec, rest⟩ := EIO.bind_ok ok; · cases (EIO.pure_ok rest).1
  obtain ⟨store, b, hreopen, rest⟩ := EIO.bind_ok rest
  obtain ⟨_ | adm, d, hbegin, rest⟩ := EIO.bind_ok rest; · cases (EIO.pure_ok rest).1
  obtain ⟨_ | _ | conf, f, hcmp, rest⟩ := EIO.bind_ok rest <;> try cases (EIO.pure_ok rest).1
  obtain ⟨_ | _, g, hdisp, done⟩ := EIO.bind_ok rest; · cases (EIO.pure_ok done).1
  obtain ⟨hm, rfl⟩ := EIO.pure_ok done
  exact ⟨rec, store, adm, conf, a, b, d, f, hrec, hreopen, hbegin, hcmp, hdisp, (VisitResult.matched.inj hm).symm⟩

/-- Invert any successful `pollM` in `EIO` into its four outcome branches. -/
public theorem pollM_ok {ε Discovery Visit : Type} {ops : PollOps (EIO ε) Discovery Visit}
    {result : PollResult Visit} {s t : World} (ok : pollM ops s = .ok result t) :
    match result with
    | .ordinary => ops.discover s = .ok none t
    | .repaired => ∃ d a b, ops.discover s = .ok (some d) a ∧ ops.ticket d a = .ok true b ∧ ops.repair d b = .ok () t
    | .inactive => ∃ d a, ops.discover s = .ok (some d) a ∧ ops.ticket d a = .ok false t ∧ ops.active d = false
    | .visited v => ∃ d a b, ops.discover s = .ok (some d) a ∧
        ops.ticket d a = .ok false b ∧ ops.active d = true ∧ ops.visit d b = .ok v t := by
  apply Triple.of_ok ok; unfold pollM; vcgen <;> subst_vars <;> dsimp only
  · exact ⟨_, _, _, ‹_›, ‹_›, ‹_›⟩
  · exact ⟨_, _, ‹_›, by simp_all, by grind⟩
  · refine ⟨_, _, _, ‹_›, ?_, by grind, ‹_›⟩; simp_all
  · cases Option.eq_none_iff_forall_ne_some.mpr ‹_›; exact ‹_›

end

end Hydra.Controller.NamedEvaluationMaterialization.Successor
