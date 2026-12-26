module

public import HydraFoundation.PureStep
public import HydraFoundationProof.Mutex
import all Init.Control.StateRef
import all Init.System.ST
import all Init.System.IO

/-! Weakest-precondition specifications and exact `ok_iff`/`error_iff`
characterizations for the runtime pure state-machine interpreters in
`HydraFoundation.PureStep`, reducing stateful command proofs from multi-step
`World`-token `vcgen` scripts to pure equations on `step st cmd`. -/

namespace Hydra.WP

open Std.WP

/-- Exact success characterization of `Hydra.runPureStepEIO` over an `IO.Ref`. -/
public theorem runPureStepEIO_ok_iff {State Cmd Err Reply ε : Type}
    (toErr : Err → ε)
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd) (reply : Reply) (s t : World) :
    Hydra.runPureStepEIO toErr step cell cmd s = .ok reply t ↔
      ∃ st st' u,
        (cell.get : BaseIO State) s = .mk st u ∧
        step st cmd = .ok (reply, st') ∧
        (cell.set st' : BaseIO Unit) u = .mk () t := by
  unfold Hydra.runPureStepEIO
  rw [EIO.bind_ok_iff]
  constructor
  · rintro ⟨st, u, hget, hrest⟩
    change (cell.get : BaseIO State).toEIO s = .ok st u at hget
    rw [BaseIO.toEIO_eq_ok] at hget
    cases hstep : step st cmd with
    | error err =>
      rw [hstep] at hrest
      exact (EIO.throw_ok_absurd hrest).elim
    | ok pair =>
      rcases pair with ⟨r, st'⟩
      rw [hstep, EIO.bind_ok_iff] at hrest
      rcases hrest with ⟨⟨⟩, v, hset, hpure⟩
      change (cell.set st' : BaseIO Unit).toEIO u = .ok () v at hset
      rw [BaseIO.toEIO_eq_ok] at hset
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok hpure
      exact ⟨st, st', u, hget, hstep, hset⟩
  · rintro ⟨st, st', u, hget, hstep, hset⟩
    refine ⟨st, u, ?_, ?_⟩
    · change (cell.get : BaseIO State).toEIO s = .ok st u
      exact BaseIO.toEIO_eq_ok.mpr hget
    · rw [hstep, EIO.bind_ok_iff]
      refine ⟨(), t, ?_, EIO.pure_eq reply t⟩
      change (cell.set st' : BaseIO Unit).toEIO u = .ok () t
      exact BaseIO.toEIO_eq_ok.mpr hset

/-- Exact error characterization of `Hydra.runPureStepEIO` over an `IO.Ref`. -/
public theorem runPureStepEIO_error_iff {State Cmd Err Reply ε : Type}
    (toErr : Err → ε)
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd) (e : ε) (s t : World) :
    Hydra.runPureStepEIO toErr step cell cmd s = .error e t ↔
      ∃ st err,
        (cell.get : BaseIO State) s = .mk st t ∧
        step st cmd = .error err ∧
        toErr err = e := by
  unfold Hydra.runPureStepEIO
  rw [EIO.bind_error_iff]
  constructor
  · rintro (hget | ⟨st, u, hget, hrest⟩)
    · change (cell.get : BaseIO State).toEIO s = .error e t at hget
      rw [BaseIO.toEIO_eq] at hget; cases hget
    · change (cell.get : BaseIO State).toEIO s = .ok st u at hget
      rw [BaseIO.toEIO_eq_ok] at hget
      cases hstep : step st cmd with
      | error err =>
        rw [hstep] at hrest
        dsimp only at hrest
        rw [EIO.throw_error_iff] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        exact ⟨st, err, hget, hstep, rfl⟩
      | ok pair =>
        rcases pair with ⟨r, st'⟩
        rw [hstep] at hrest
        dsimp only at hrest
        rw [EIO.bind_error_iff] at hrest
        rcases hrest with (hset | ⟨⟨⟩, v, hset, hpure⟩)
        · change (cell.set st' : BaseIO Unit).toEIO u = .error e t at hset
          rw [BaseIO.toEIO_eq] at hset; cases hset
        · exact (EIO.pure_error_absurd hpure).elim
  · rintro ⟨st, err, hget, hstep, rfl⟩
    refine .inr ⟨st, t, ?_, ?_⟩
    · change (cell.get : BaseIO State).toEIO s = .ok st t
      exact BaseIO.toEIO_eq_ok.mpr hget
    · rw [hstep]
      dsimp only
      rw [EIO.throw_error_iff]
      exact ⟨rfl, rfl⟩

/-- Weakest-precondition specification for `Hydra.runPureStepEIO` so `vcgen`
unfolds the transition in a single step. -/
@[spec]
public theorem Spec.runPureStepEIO {State Cmd Err Reply ε : Type}
    (toErr : Err → ε)
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd)
    (post : Reply → World → Prop) (eposts : ε → World → Prop) :
    Triple (Hydra.runPureStepEIO toErr step cell cmd)
      (fun s => ∀ st u, (cell.get : BaseIO State) s = .mk st u →
        match step st cmd with
        | .error err => eposts (toErr err) u
        | .ok (reply, st') => ∀ t, (cell.set st' : BaseIO Unit) u = .mk () t → post reply t)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [EIO.wp_apply_eq]
  cases hres : Hydra.runPureStepEIO toErr step cell cmd s with
  | ok reply t =>
    obtain ⟨st, st', u, hget, hstep, hset⟩ := (runPureStepEIO_ok_iff toErr step cell cmd reply s t).mp hres
    have h := hs st u hget
    rw [hstep] at h
    exact h t hset
  | error e t =>
    obtain ⟨st, err, hget, hstep, rfl⟩ := (runPureStepEIO_error_iff toErr step cell cmd e s t).mp hres
    have h := hs st t hget
    rw [hstep] at h
    exact h

/-- Exact success characterization of `Hydra.runPureStep` over an `IO.Ref`. -/
public theorem runPureStep_ok_iff {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd) (reply : Reply) (s t : World) :
    Hydra.runPureStep step cell cmd s = .ok reply t ↔
      ∃ st st' u,
        (cell.get : BaseIO State) s = .mk st u ∧
        step st cmd = .ok (reply, st') ∧
        (cell.set st' : BaseIO Unit) u = .mk () t :=
  runPureStepEIO_ok_iff (fun err => IO.userError (toString err)) step cell cmd reply s t

/-- Exact error characterization of `Hydra.runPureStep` over an `IO.Ref`. -/
public theorem runPureStep_error_iff {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd) (ioErr : IO.Error) (s t : World) :
    Hydra.runPureStep step cell cmd s = .error ioErr t ↔
      ∃ st err,
        (cell.get : BaseIO State) s = .mk st t ∧
        step st cmd = .error err ∧
        IO.userError (toString err) = ioErr :=
  runPureStepEIO_error_iff (fun err => IO.userError (toString err)) step cell cmd ioErr s t

/-- Weakest-precondition specification for `Hydra.runPureStep` so `vcgen`
unfolds the transition in a single step. -/
@[spec]
public theorem Spec.runPureStep {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd)
    (post : Reply → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (Hydra.runPureStep step cell cmd)
      (fun s => ∀ st u, (cell.get : BaseIO State) s = .mk st u →
        match step st cmd with
        | .error err => eposts (IO.userError (toString err)) u
        | .ok (reply, st') => ∀ t, (cell.set st' : BaseIO Unit) u = .mk () t → post reply t)
      post eposts :=
  Spec.runPureStepEIO (fun err => IO.userError (toString err)) step cell cmd post eposts

/-- Exact success characterization of `Hydra.mutexRunPureStepEIO` under a `Std.Mutex`. -/
public theorem mutexRunPureStepEIO_ok_iff {State Cmd Err Reply ε : Type}
    (toErr : Err → ε)
    (step : State → Cmd → Except Err (Reply × State))
    (m : Std.Mutex State) (cmd : Cmd) (reply : Reply) (s t : World) :
    Hydra.mutexRunPureStepEIO toErr step m cmd s = .ok reply t ↔
      ∃ st st' u v,
        ((Mutex.ref m).get : BaseIO State) (m.mutex.lock s).state = .mk st u ∧
        step st cmd = .ok (reply, st') ∧
        ((Mutex.ref m).set st' : BaseIO Unit) u = .mk () v ∧
        (m.mutex.unlock v).state = t := by
  unfold Hydra.mutexRunPureStepEIO
  rw [Mutex.atomically_ok_iff]
  constructor
  · rintro ⟨v, hbody, hunlock⟩
    rw [AtomicT.bind_ok] at hbody
    rcases hbody with ⟨st, u, hget, hrest⟩
    rw [AtomicT.get_apply] at hget
    change ((Mutex.ref m).get : BaseIO State).toEIO (m.mutex.lock s).state = .ok st u at hget
    rw [BaseIO.toEIO_eq_ok] at hget
    cases hstep : step st cmd with
    | error err =>
      rw [hstep] at hrest
      dsimp only at hrest
      change EST.throw (toErr err) u = .ok reply v at hrest
      unfold EST.throw at hrest; cases hrest
    | ok pair =>
      rcases pair with ⟨r, st'⟩
      rw [hstep] at hrest
      dsimp only at hrest
      rw [AtomicT.bind_ok] at hrest
      rcases hrest with ⟨⟨⟩, w, hset, hpure⟩
      rw [AtomicT.set_EIO_eq] at hset
      obtain ⟨_, rfl⟩ := EST.Out.ok.inj hset
      obtain ⟨rfl, rfl⟩ := AtomicT.pure_ok hpure
      refine ⟨st, st', u, (((Mutex.ref m).set st' : BaseIO Unit) u).state, hget, hstep, ?_, hunlock⟩
      cases ((Mutex.ref m).set st' : BaseIO Unit) u with
      | mk unitVal stState => cases unitVal; rfl
  · rintro ⟨st, st', u, v, hget, hstep, hset, hunlock⟩
    refine ⟨v, ?_, hunlock⟩
    rw [AtomicT.bind_ok]
    refine ⟨st, u, ?_, ?_⟩
    · rw [AtomicT.get_apply]
      change ((Mutex.ref m).get : BaseIO State).toEIO (m.mutex.lock s).state = .ok st u
      exact BaseIO.toEIO_eq_ok.mpr hget
    · rw [hstep]
      dsimp only
      rw [AtomicT.bind_ok]
      refine ⟨(), v, ?_, ?_⟩
      · rw [AtomicT.set_EIO_eq, hset]
      · exact AtomicT.pure_eq reply (Mutex.ref m) v

/-- Exact error characterization of `Hydra.mutexRunPureStepEIO` under a `Std.Mutex`. -/
public theorem mutexRunPureStepEIO_error_iff {State Cmd Err Reply ε : Type}
    (toErr : Err → ε)
    (step : State → Cmd → Except Err (Reply × State))
    (m : Std.Mutex State) (cmd : Cmd) (e : ε) (s t : World) :
    Hydra.mutexRunPureStepEIO toErr step m cmd s = .error e t ↔
      ∃ st err u,
        ((Mutex.ref m).get : BaseIO State) (m.mutex.lock s).state = .mk st u ∧
        step st cmd = .error err ∧
        toErr err = e ∧
        (m.mutex.unlock u).state = t := by
  unfold Hydra.mutexRunPureStepEIO
  rw [Mutex.atomically_error_iff]
  constructor
  · rintro ⟨u, hbody, hunlock⟩
    rw [AtomicT.bind_apply, EIO.bind_error_iff] at hbody
    rcases hbody with (hget | ⟨st, w, hget, hrest⟩)
    · rw [AtomicT.get_apply] at hget
      change ((Mutex.ref m).get : BaseIO State).toEIO (m.mutex.lock s).state = .error e u at hget
      rw [BaseIO.toEIO_eq] at hget; cases hget
    · rw [AtomicT.get_apply] at hget
      change ((Mutex.ref m).get : BaseIO State).toEIO (m.mutex.lock s).state = .ok st w at hget
      rw [BaseIO.toEIO_eq_ok] at hget
      cases hstep : step st cmd with
      | error err =>
        rw [hstep] at hrest
        dsimp only at hrest
        change EST.throw (toErr err) w = .error e u at hrest
        unfold EST.throw at hrest
        obtain ⟨rfl, rfl⟩ := EST.Out.error.inj hrest
        exact ⟨st, err, w, hget, hstep, rfl, hunlock⟩
      | ok pair =>
        rcases pair with ⟨r, st'⟩
        rw [hstep] at hrest
        dsimp only at hrest
        rw [AtomicT.bind_apply, EIO.bind_error_iff] at hrest
        rcases hrest with (hset | ⟨⟨⟩, v, hset, hpure⟩)
        · rw [AtomicT.set_EIO_eq] at hset; cases hset
        · rw [AtomicT.pure_eq] at hpure; cases hpure
  · rintro ⟨st, err, u, hget, hstep, rfl, hunlock⟩
    refine ⟨u, ?_, hunlock⟩
    rw [AtomicT.bind_apply, EIO.bind_error_iff]
    refine .inr ⟨st, u, ?_, ?_⟩
    · rw [AtomicT.get_apply]
      change ((Mutex.ref m).get : BaseIO State).toEIO (m.mutex.lock s).state = .ok st u
      exact BaseIO.toEIO_eq_ok.mpr hget
    · rw [hstep]
      dsimp only
      rfl

/-- Weakest-precondition specification for `Hydra.mutexRunPureStepEIO` so `vcgen`
unfolds the atomic transition in a single step. -/
@[spec]
public theorem Spec.mutexRunPureStepEIO {State Cmd Err Reply ε : Type}
    (toErr : Err → ε)
    (step : State → Cmd → Except Err (Reply × State))
    (m : Std.Mutex State) (cmd : Cmd)
    (post : Reply → World → Prop) (eposts : ε → World → Prop) :
    Triple (Hydra.mutexRunPureStepEIO toErr step m cmd)
      (fun s => ∀ st u, ((Mutex.ref m).get : BaseIO State) (m.mutex.lock s).state = .mk st u →
        match step st cmd with
        | .error err => eposts (toErr err) (m.mutex.unlock u).state
        | .ok (reply, st') => ∀ v, ((Mutex.ref m).set st' : BaseIO Unit) u = .mk () v →
          post reply (m.mutex.unlock v).state)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [EIO.wp_apply_eq]
  cases hres : Hydra.mutexRunPureStepEIO toErr step m cmd s with
  | ok reply t =>
    obtain ⟨st, st', u, v, hget, hstep, hset, hunlock⟩ :=
      (mutexRunPureStepEIO_ok_iff toErr step m cmd reply s t).mp hres
    have h := hs st u hget
    rw [hstep] at h
    exact hunlock ▸ h v hset
  | error e t =>
    obtain ⟨st, err, u, hget, hstep, rfl, hunlock⟩ :=
      (mutexRunPureStepEIO_error_iff toErr step m cmd e s t).mp hres
    have h := hs st u hget
    rw [hstep] at h
    exact hunlock ▸ h

/-- Exact success characterization of `Hydra.mutexRunPureStep` under a `Std.Mutex`. -/
public theorem mutexRunPureStep_ok_iff {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (m : Std.Mutex State) (cmd : Cmd) (reply : Reply) (s t : World) :
    Hydra.mutexRunPureStep step m cmd s = .ok reply t ↔
      ∃ st st' u v,
        ((Mutex.ref m).get : BaseIO State) (m.mutex.lock s).state = .mk st u ∧
        step st cmd = .ok (reply, st') ∧
        ((Mutex.ref m).set st' : BaseIO Unit) u = .mk () v ∧
        (m.mutex.unlock v).state = t :=
  mutexRunPureStepEIO_ok_iff (fun err => IO.userError (toString err)) step m cmd reply s t

/-- Exact error characterization of `Hydra.mutexRunPureStep` under a `Std.Mutex`. -/
public theorem mutexRunPureStep_error_iff {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (m : Std.Mutex State) (cmd : Cmd) (ioErr : IO.Error) (s t : World) :
    Hydra.mutexRunPureStep step m cmd s = .error ioErr t ↔
      ∃ st err u,
        ((Mutex.ref m).get : BaseIO State) (m.mutex.lock s).state = .mk st u ∧
        step st cmd = .error err ∧
        IO.userError (toString err) = ioErr ∧
        (m.mutex.unlock u).state = t :=
  mutexRunPureStepEIO_error_iff (fun err => IO.userError (toString err)) step m cmd ioErr s t

/-- Weakest-precondition specification for `Hydra.mutexRunPureStep` so `vcgen`
unfolds the atomic transition in a single step. -/
@[spec]
public theorem Spec.mutexRunPureStep {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (m : Std.Mutex State) (cmd : Cmd)
    (post : Reply → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (Hydra.mutexRunPureStep step m cmd)
      (fun s => ∀ st u, ((Mutex.ref m).get : BaseIO State) (m.mutex.lock s).state = .mk st u →
        match step st cmd with
        | .error err => eposts (IO.userError (toString err)) (m.mutex.unlock u).state
        | .ok (reply, st') => ∀ v, ((Mutex.ref m).set st' : BaseIO Unit) u = .mk () v →
          post reply (m.mutex.unlock v).state)
      post eposts :=
  Spec.mutexRunPureStepEIO (fun err => IO.userError (toString err)) step m cmd post eposts

end Hydra.WP
