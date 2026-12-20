module

public import HydraQueue.NamedEvaluationMaterialization.Successor.VisitM
public import HydraFoundationProof.WP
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
  | none => exact h.map_pure VisitResult.skipped
  | some _ =>
    simp only [h.map_bind]; congr 1; funext _; congr 1; funext optAdm
    cases optAdm with
    | none => exact h.map_pure VisitResult.skipped
    | some _ =>
      simp only [h.map_bind]; congr 1; funext cmp
      rcases cmp with reason | _ | _
      · exact h.map_pure (VisitResult.rejected reason)
      · exact h.map_pure VisitResult.deferred
      · simp only [h.map_bind]; congr 1; funext disp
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

/-- If `ops.recover` returns `none`, `visitM` returns `.skipped` immediately. -/
public theorem visitM_ok_skipped_of_recover_none
    {ε Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    {ops : VisitOps (EIO ε) Recovered Store Admission Error Matched Confirmed}
    {s t : Hydra.WP.World} (h : ops.recover s = .ok none t) :
    visitM ops s = .ok .skipped t := by
  unfold visitM
  rw [Hydra.WP.EIO.bind_of_ok _ h]
  exact Hydra.WP.EIO.pure_eq (VisitResult.skipped) t

/-- Invert a successful `visitM` returning `.matched result` in `EIO`. -/
public theorem visitM_ok_matched
    {ε Recovered Store Admission Error Matched : Type} {Confirmed : Recovered → Type}
    {ops : VisitOps (EIO ε) Recovered Store Admission Error Matched Confirmed}
    {result : Matched} {s t : Hydra.WP.World}
    (ok : visitM ops s = .ok (.matched result) t) :
    ∃ rec store admission confirmed a b d f,
      ops.recover s = .ok (some rec) a ∧ ops.reopen rec a = .ok store b ∧
      ops.begin store rec b = .ok (some admission) d ∧
      ops.compare rec d = .ok (.ok (some confirmed)) f ∧
      ops.dispatched store rec f = .ok true t ∧
      result = ops.finish rec admission confirmed := by
  unfold visitM at ok
  obtain ⟨_ | rec, a, hrec, rest⟩ := Hydra.WP.EIO.bind_ok ok
  · cases (Hydra.WP.EIO.pure_ok rest).1
  obtain ⟨store, b, hreopen, rest⟩ := Hydra.WP.EIO.bind_ok rest
  obtain ⟨_ | adm, d, hbegin, rest⟩ := Hydra.WP.EIO.bind_ok rest
  · cases (Hydra.WP.EIO.pure_ok rest).1
  obtain ⟨_ | _ | conf, f, hcmp, rest⟩ := Hydra.WP.EIO.bind_ok rest
  · cases (Hydra.WP.EIO.pure_ok rest).1
  · cases (Hydra.WP.EIO.pure_ok rest).1
  obtain ⟨_ | _, g, hdisp, done⟩ := Hydra.WP.EIO.bind_ok rest
  · cases (Hydra.WP.EIO.pure_ok done).1
  · obtain ⟨hm, rfl⟩ := Hydra.WP.EIO.pure_ok done
    exact ⟨rec, store, adm, conf, a, b, d, f, hrec, hreopen, hbegin, hcmp, hdisp,
      (VisitResult.matched.inj hm).symm⟩

/-- Invert any successful `pollM` in `EIO` into its four outcome branches. -/
public theorem pollM_ok {ε Discovery Visit : Type}
    {ops : PollOps (EIO ε) Discovery Visit} {result : PollResult Visit}
    {s t : Hydra.WP.World} (ok : pollM ops s = .ok result t) :
    match result with
    | .ordinary => ops.discover s = .ok none t
    | .repaired => ∃ d a b, ops.discover s = .ok (some d) a ∧
        ops.ticket d a = .ok true b ∧ ops.repair d b = .ok () t
    | .inactive => ∃ d a, ops.discover s = .ok (some d) a ∧
        ops.ticket d a = .ok false t ∧ ops.active d = false
    | .visited v => ∃ d a b, ops.discover s = .ok (some d) a ∧
        ops.ticket d a = .ok false b ∧ ops.active d = true ∧ ops.visit d b = .ok v t := by
  unfold pollM at ok
  obtain ⟨_ | d, a, hdisc, rest⟩ := Hydra.WP.EIO.bind_ok ok
  · obtain ⟨hr, rfl⟩ := Hydra.WP.EIO.pure_ok rest; cases hr; exact hdisc
  obtain ⟨_ | _, b, htick, rest⟩ := Hydra.WP.EIO.bind_ok rest
  · cases hact : ops.active d <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hact, Bool.not_true, Bool.not_false] at rest
    · obtain ⟨hr, rfl⟩ := Hydra.WP.EIO.pure_ok rest; cases hr; exact ⟨d, a, hdisc, htick, hact⟩
    · obtain ⟨v, c, hvis, done⟩ := Hydra.WP.EIO.bind_ok rest
      obtain ⟨hr, rfl⟩ := Hydra.WP.EIO.pure_ok done; cases hr; exact ⟨d, a, b, hdisc, htick, hact, hvis⟩
  · simp only [↓reduceIte] at rest
    obtain ⟨_, c, hrep, done⟩ := Hydra.WP.EIO.bind_ok rest
    obtain ⟨hr, rfl⟩ := Hydra.WP.EIO.pure_ok done; cases hr; exact ⟨d, a, b, hdisc, htick, hrep⟩

end Hydra.Controller.NamedEvaluationMaterialization.Successor
