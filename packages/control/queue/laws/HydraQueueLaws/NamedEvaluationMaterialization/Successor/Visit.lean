module

public import HydraQueue.NamedEvaluationMaterialization.Successor.VisitM
public import Cslib.Foundations.Control.Monad.IsMonadHom
import all HydraQueue.NamedEvaluationMaterialization.Successor.VisitM

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor

/-- Translating every callback of `visitM` through a monad homomorphism
commutes with `visitM`. -/
public theorem map_visitM {m n : Type → Type} [Monad m] [Monad n]
    {Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : VisitOps m Recovered Store Admission Error Matched Confirmed) :
    f (visitM ops) = visitM (ops.map f) := by
  simp only [visitM, VisitOps.map, h.map_bind]
  congr 1; funext optRec
  cases optRec with
  | none => exact h.map_pure (VisitResult.skipped)
  | some rec =>
    simp only [h.map_bind]
    congr 1; funext store
    congr 1; funext optAdm
    cases optAdm with
    | none => exact h.map_pure (VisitResult.skipped)
    | some admission =>
      simp only [h.map_bind]
      congr 1; funext cmp
      cases cmp with
      | error reason => exact h.map_pure (VisitResult.rejected reason)
      | ok optConf =>
        cases optConf with
        | none => exact h.map_pure (VisitResult.deferred)
        | some confirmed =>
          simp only [h.map_bind]
          congr 1; funext disp
          cases disp <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_pure]

/-- Running `ReaderT` on `visitM` threads the environment uniformly across all
callbacks. -/
public theorem visitM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    (ops : VisitOps (ReaderT ρ m) Recovered Store Admission Error Matched Confirmed) (r : ρ) :
    (visitM ops).run r = visitM (ops.map fun {_} x => x.run r) :=
  map_visitM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

/-- Translating every callback of `pollM` through a monad homomorphism commutes
with `pollM`. -/
public theorem map_pollM {m n : Type → Type} [Monad m] [Monad n]
    {Discovery Visit : Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : PollOps m Discovery Visit) :
    f (pollM ops) = pollM (ops.map f) := by
  simp only [pollM, PollOps.map, h.map_bind]
  congr 1; funext optD
  cases optD with
  | none => exact h.map_pure (PollResult.ordinary)
  | some d =>
    simp only [h.map_bind]
    congr 1; funext hasTicket
    cases hasTicket with
    | true =>
      simp only [↓reduceIte, h.map_bind]
      congr 1; funext _
      exact h.map_pure (PollResult.repaired)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases act : ops.active d
      · simp only [act, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h.map_bind]
        congr 1; funext v
        exact h.map_pure (PollResult.visited v)
      · have act' : ops.active d = false := Bool.eq_false_iff.mpr act
        simp only [act', Bool.not_false, ↓reduceIte, h.map_pure]

/-- Running `ReaderT` on `pollM` threads the environment uniformly across all
callbacks. -/
public theorem pollM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Discovery Visit : Type} (ops : PollOps (ReaderT ρ m) Discovery Visit) (r : ρ) :
    (pollM ops).run r = pollM (ops.map fun {_} x => x.run r) :=
  map_pollM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

/-- Pure trace events for `visitM`. -/
public inductive VisitEvent where
  | recover
  | reopen
  | begin
  | compare
  | dispatched
  deriving DecidableEq, Repr

/-- Pure execution trace for `visitM`. -/
public abbrev VisitTrace := List VisitEvent

/-- Pure `StateT VisitTrace Id` instance for `visitM`. -/
@[expose] public def traceVisitOps {Recovered Store Admission Confirmed Error Matched : Type}
    (recover : Option Recovered) (reopen : Recovered → Store)
    (begin : Store → Recovered → Option Admission)
    (compare : Recovered → Except Error (Option Confirmed))
    (dispatched : Store → Recovered → Bool)
    (finish : Recovered → Admission → Confirmed → Matched) :
    VisitOps (StateT VisitTrace Id) Recovered Store Admission Error Matched (fun _ => Confirmed) where
  recover := fun tr => (recover, tr ++ [.recover])
  reopen := fun r tr => (reopen r, tr ++ [.reopen])
  begin := fun s r tr => (begin s r, tr ++ [.begin])
  compare := fun r tr => (compare r, tr ++ [.compare])
  dispatched := fun s r tr => (dispatched s r, tr ++ [.dispatched])
  finish := finish

private theorem stateT_id_bind {σ α β : Type} (x : StateT σ Id α) (f : α → StateT σ Id β)
    (s : σ) : (x >>= f) s = f (x s).1 (x s).2 := rfl

private theorem stateT_id_pure {σ α : Type} (a : α) (s : σ) :
    (pure a : StateT σ Id α) s = (a, s) := rfl

private theorem stateT_id_map {σ α β : Type} (g : α → β) (x : StateT σ Id α) (s : σ) :
    (g <$> x) s = (g (x s).1, (x s).2) := rfl

/-- When `recover` returns `none`, `visitM` skips immediately without reopening
the store or calling `begin`, `compare`, or `dispatched`. -/
public theorem visitM_trace_skipped_recover
    {Recovered Store Admission Confirmed Error Matched : Type}
    (reopen : Recovered → Store) (begin : Store → Recovered → Option Admission)
    (compare : Recovered → Except Error (Option Confirmed))
    (dispatched : Store → Recovered → Bool)
    (finish : Recovered → Admission → Confirmed → Matched)
    (tr : VisitTrace) :
    (visitM (traceVisitOps none reopen begin compare dispatched finish)).run tr =
      (.skipped, tr ++ [.recover]) := by
  simp [visitM, traceVisitOps, StateT.run, stateT_id_bind, stateT_id_pure]

/-- When `begin` returns `none`, `visitM` skips before calling `compare` or `dispatched`. -/
public theorem visitM_trace_skipped_begin
    {Recovered Store Admission Confirmed Error Matched : Type}
    (rec : Recovered) (reopen : Recovered → Store)
    (compare : Recovered → Except Error (Option Confirmed))
    (dispatched : Store → Recovered → Bool)
    (finish : Recovered → Admission → Confirmed → Matched)
    (tr : VisitTrace) :
    (visitM (traceVisitOps (some rec) reopen (fun _ _ => none) compare dispatched finish)).run tr =
      (.skipped, tr ++ [.recover, .reopen, .begin]) := by
  simp [visitM, traceVisitOps, StateT.run, stateT_id_bind, stateT_id_pure, List.append_assoc]

/-- When `compare` rejects, `visitM` never checks `dispatched`. -/
public theorem visitM_trace_rejected
    {Recovered Store Admission Confirmed Error Matched : Type}
    (rec : Recovered) (reopen : Recovered → Store)
    (adm : Admission) (err : Error)
    (dispatched : Store → Recovered → Bool)
    (finish : Recovered → Admission → Confirmed → Matched)
    (tr : VisitTrace) :
    (visitM (traceVisitOps (some rec) reopen (fun _ _ => some adm)
      (fun _ => .error err) dispatched finish)).run tr =
      (.rejected err, tr ++ [.recover, .reopen, .begin, .compare]) := by
  simp [visitM, traceVisitOps, StateT.run, stateT_id_bind, stateT_id_pure, List.append_assoc]

/-- When `compare` succeeds and `dispatched` is `true`, `visitM` runs all five
steps in exact order and returns `matched`. -/
public theorem visitM_trace_matched
    {Recovered Store Admission Confirmed Error Matched : Type}
    (rec : Recovered) (reopen : Recovered → Store)
    (adm : Admission) (conf : Confirmed)
    (finish : Recovered → Admission → Confirmed → Matched)
    (tr : VisitTrace) :
    (visitM (Error := Error) (traceVisitOps (some rec) reopen (fun _ _ => some adm)
      (fun _ => .ok (some conf)) (fun _ _ => true) finish)).run tr =
      (.matched (finish rec adm conf),
        tr ++ [.recover, .reopen, .begin, .compare, .dispatched]) := by
  simp [visitM, traceVisitOps, StateT.run, stateT_id_bind, stateT_id_pure, List.append_assoc]

/-- Pure trace events for `pollM`. -/
public inductive PollEvent where
  | discover
  | ticket
  | repair
  | visit
  deriving DecidableEq, Repr

/-- Pure execution trace for `pollM`. -/
public abbrev PollTrace := List PollEvent

/-- Pure `StateT PollTrace Id` instance for `pollM`. -/
@[expose] public def tracePollOps {Discovery Visit : Type}
    (discover : Option Discovery) (ticket active : Discovery → Bool)
    (visit : Discovery → Visit) :
    PollOps (StateT PollTrace Id) Discovery Visit where
  discover := fun tr => (discover, tr ++ [.discover])
  ticket := fun d tr => (ticket d, tr ++ [.ticket])
  repair := fun _ tr => ((), tr ++ [.repair])
  active := active
  visit := fun d tr => (visit d, tr ++ [.visit])

/-- An accepted ticket repairs without visiting, even when `active d = true`. -/
public theorem pollM_trace_repaired {Discovery Visit : Type}
    (d : Discovery) (ticket active : Discovery → Bool) (visit : Discovery → Visit)
    (ht : ticket d = true) (tr : PollTrace) :
    (pollM (tracePollOps (some d) ticket active visit)).run tr =
      (.repaired, tr ++ [.discover, .ticket, .repair]) := by
  simp [pollM, tracePollOps, StateT.run, stateT_id_bind, stateT_id_map, ht, List.append_assoc]

/-- Absent ticket and inactive discovery returns `.inactive` without repairing or visiting. -/
public theorem pollM_trace_inactive {Discovery Visit : Type}
    (d : Discovery) (ticket active : Discovery → Bool) (visit : Discovery → Visit)
    (ht : ticket d = false) (ha : active d = false) (tr : PollTrace) :
    (pollM (tracePollOps (some d) ticket active visit)).run tr =
      (.inactive, tr ++ [.discover, .ticket]) := by
  simp [pollM, tracePollOps, StateT.run, stateT_id_bind, stateT_id_pure, ht, ha, List.append_assoc]

/-- Absent ticket and active discovery visits without repairing. -/
public theorem pollM_trace_visited {Discovery Visit : Type}
    (d : Discovery) (ticket active : Discovery → Bool) (visit : Discovery → Visit)
    (ht : ticket d = false) (ha : active d = true) (tr : PollTrace) :
    (pollM (tracePollOps (some d) ticket active visit)).run tr =
      (.visited (visit d), tr ++ [.discover, .ticket, .visit]) := by
  simp [pollM, tracePollOps, StateT.run, stateT_id_bind, stateT_id_map, ht, ha, List.append_assoc]

end Hydra.Controller.NamedEvaluationMaterialization.Successor
