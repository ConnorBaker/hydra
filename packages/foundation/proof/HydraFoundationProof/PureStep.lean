module

public import HydraFoundation.PureStep
public import HydraFoundationProof.Mutex
import all Init.Control.StateRef
import all Init.System.ST
import all Init.System.IO

/-! A single transition law. `commitStep` acts on the reference supplied
by the caller, directly or by `Mutex.atomically` between lock and unlock. -/

namespace Hydra.WP

open Std.WP

variable {σ δ ε α : Type} (toErr : δ → ε) (step : StateT σ (Except δ) α)
  (cell : IO.Ref σ) (m : Std.Mutex σ)

/-- Read once. Refusal returns in the world of that read; success commits once. -/
public theorem commitStep_eq (s : World) :
    commitStep toErr step cell s =
      let rd := (cell.get : BaseIO σ) s
      match step.run rd.val with
      | .error e => .error (toErr e) rd.state
      | .ok (a, next) => .ok a ((cell.set next : BaseIO Unit) rd.state).state := by
  unfold commitStep
  erw [EIO.bind_of_ok _ (BaseIO.toEIO_eq (cell.get : BaseIO σ) s)]
  dsimp only
  cases step.run ((cell.get : BaseIO σ) s).val with
  | error => rfl
  | ok p =>
    rcases p with ⟨_, next⟩
    dsimp only
    erw [EIO.bind_of_ok _ (BaseIO.toEIO_eq (cell.set next : BaseIO Unit) _), EIO.pure_eq]

public theorem commitStep_ok_iff (a : α) (s t : World) :
    commitStep toErr step cell s = .ok a t ↔
      ∃ st u next, (cell.get : BaseIO σ) s = .mk st u ∧ step.run st = .ok (a, next) ∧
        (cell.set next : BaseIO Unit) u = .mk () t := by
  rw [commitStep_eq]
  cases (cell.get : BaseIO σ) s with
  | mk st u =>
    simp only [ST.Out.mk.injEq, and_assoc, exists_and_left, exists_eq_left']
    cases step.run st with
    | error => simp
    | ok p =>
      rcases p with ⟨_, next⟩
      simp [and_assoc, exists_and_left]
      cases (cell.set next : BaseIO Unit) u with
      | mk x => cases x; simp

public theorem commitStep_error_iff (e : ε) (s t : World) :
    commitStep toErr step cell s = .error e t ↔
      ∃ st err, (cell.get : BaseIO σ) s = .mk st t ∧ step.run st = .error err ∧ toErr err = e := by
  rw [commitStep_eq]
  cases (cell.get : BaseIO σ) s with
  | mk st u =>
    simp only [ST.Out.mk.injEq, and_assoc, exists_and_left, exists_eq_left']
    cases step.run st <;> simp [and_comm]

/-- The intermediate world passed to unlock is the one after writing. -/
public theorem atomically_commitStep_ok_iff (a : α) (s t : World) :
    m.atomically (commitStep toErr step) s = .ok a t ↔
      ∃ v, (∃ st u next, ((Mutex.ref m).get : BaseIO σ) (m.mutex.lock s).state = .mk st u ∧
        step.run st = .ok (a, next) ∧ ((Mutex.ref m).set next : BaseIO Unit) u = .mk () v) ∧
        (m.mutex.unlock v).state = t := by
  simp only [Mutex.atomically_ok_iff, commitStep_ok_iff]

/-- Refusal also unlocks, directly after the read. -/
public theorem atomically_commitStep_error_iff (e : ε) (s t : World) :
    m.atomically (commitStep toErr step) s = .error e t ↔
      ∃ u, (∃ st err, ((Mutex.ref m).get : BaseIO σ) (m.mutex.lock s).state = .mk st u ∧
        step.run st = .error err ∧ toErr err = e) ∧ (m.mutex.unlock u).state = t := by
  simp only [Mutex.atomically_error_iff, commitStep_error_iff]

@[spec]
public theorem Spec.commitStep_ref (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (Hydra.commitStep toErr step cell)
      (fun s => ∀ st u, (cell.get : BaseIO σ) s = .mk st u →
        match step.run st with
        | .error e => eposts (toErr e) u
        | .ok (a, next) => ∀ t, (cell.set next : BaseIO Unit) u = .mk () t → post a t)
      post eposts := by
  refine Triple.intro fun s h => ?_
  rw [EIO.wp_apply_eq, commitStep_eq]
  cases read : (cell.get : BaseIO σ) s with
  | mk st u =>
    specialize h st u read
    dsimp only
    cases hs : step.run st with
    | error => rw [hs] at h; exact h
    | ok p => rcases p with ⟨_, _⟩; rw [hs] at h; exact h _ rfl

/-- Compose with `Spec.atomically_EIO` to thread the unlock on either outcome. -/
@[spec]
public theorem Spec.commitStep (post : α → IO.Ref σ → World → Prop) (eposts : ε → World → Prop) :
    Triple (Hydra.commitStep toErr step)
      (fun r s => ∀ st u, (r.get : BaseIO σ) s = .mk st u →
        match step.run st with
        | .error e => eposts (toErr e) u
        | .ok (a, next) => ∀ t, (r.set next : BaseIO Unit) u = .mk () t → post a r t)
      post eposts :=
  Triple.atomicT fun r => Spec.commitStep_ref toErr step r (fun a => post a r) eposts

end Hydra.WP
