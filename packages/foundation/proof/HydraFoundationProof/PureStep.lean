module

public import HydraFoundationProof.Mutex
import all Init.Control.StateRef
import all Init.System.ST
import all Init.System.IO

/-! Generic pure state-machine interpreters over `IO.Ref` (`runPureStep`) and
`Std.Mutex` (`mutexRunPureStep`), reducing stateful command proofs from
multi-step `World`-token `vcgen` scripts to pure equations on
`step st cmd = .ok (reply, st')`. -/

namespace Hydra.WP

/-- Execute one pure state-machine transition against an `IO.Ref`. -/
public def runPureStep {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd) : IO Reply := do
  let st ← cell.get
  match step st cmd with
  | .error err => throw (IO.userError (toString err))
  | .ok (reply, st') =>
    cell.set st'
    return reply

/-- Exact success characterization of `runPureStep` over an `IO.Ref`. -/
public theorem runPureStep_ok_iff {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd) (reply : Reply) (s t : World) :
    runPureStep step cell cmd s = .ok reply t ↔
      ∃ st st' u,
        (cell.get : BaseIO State) s = .mk st u ∧
        step st cmd = .ok (reply, st') ∧
        (cell.set st' : BaseIO Unit) u = .mk () t := by
  unfold runPureStep
  rw [EIO.bind_ok_iff]
  constructor
  · rintro ⟨st, u, hget, hrest⟩
    rw [ST.Ref.get_IO_eq_ok] at hget
    cases hstep : step st cmd with
    | error err =>
      rw [hstep] at hrest
      exact (EIO.throw_ok_absurd hrest).elim
    | ok pair =>
      rcases pair with ⟨r, st'⟩
      rw [hstep, EIO.bind_ok_iff] at hrest
      rcases hrest with ⟨⟨⟩, v, hset, hpure⟩
      rw [ST.Ref.set_IO_eq, BaseIO.toIO_eq_ok] at hset
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok hpure
      exact ⟨st, st', u, hget, hstep, hset⟩
  · rintro ⟨st, st', u, hget, hstep, hset⟩
    refine ⟨st, u, ST.Ref.get_IO_eq_ok.mpr hget, ?_⟩
    rw [hstep, EIO.bind_ok_iff]
    refine ⟨(), t, ?_, EIO.pure_eq reply t⟩
    rw [ST.Ref.set_IO_eq, BaseIO.toIO_eq_ok]
    exact hset

/-- Exact error characterization of `runPureStep` over an `IO.Ref`. -/
public theorem runPureStep_error_iff {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (cell : IO.Ref State) (cmd : Cmd) (ioErr : IO.Error) (s t : World) :
    runPureStep step cell cmd s = .error ioErr t ↔
      ∃ st err,
        (cell.get : BaseIO State) s = .mk st t ∧
        step st cmd = .error err ∧
        IO.userError (toString err) = ioErr := by
  unfold runPureStep
  rw [EIO.bind_error_iff]
  constructor
  · rintro (hget | ⟨st, u, hget, hrest⟩)
    · have : (cell.get : IO State) s = (cell.get : BaseIO State).toEIO s := rfl
      rw [this, BaseIO.toEIO_eq] at hget; cases hget
    · rw [ST.Ref.get_IO_eq_ok] at hget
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
        · rw [ST.Ref.set_IO_eq, BaseIO.toIO_eq] at hset; cases hset
        · exact (EIO.pure_error_absurd hpure).elim
  · rintro ⟨st, err, hget, hstep, rfl⟩
    refine .inr ⟨st, t, ST.Ref.get_IO_eq_ok.mpr hget, ?_⟩
    rw [hstep]
    dsimp only
    rw [EIO.throw_error_iff]
    exact ⟨rfl, rfl⟩

/-- Execute one pure state-machine transition atomically under a `Std.Mutex`. -/
public def mutexRunPureStep {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (m : Std.Mutex State) (cmd : Cmd) : IO Reply :=
  m.atomically do
    let st ← get
    match step st cmd with
    | .error err => throw (IO.userError (toString err))
    | .ok (reply, st') =>
      set st'
      return reply

/-- Exact success characterization of `mutexRunPureStep` under a `Std.Mutex`. -/
public theorem mutexRunPureStep_ok_iff {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (m : Std.Mutex State) (cmd : Cmd) (reply : Reply) (s t : World) :
    mutexRunPureStep step m cmd s = .ok reply t ↔
      ∃ st st' u v,
        ((Mutex.ref m).get : BaseIO State) (m.mutex.lock s).state = .mk st u ∧
        step st cmd = .ok (reply, st') ∧
        ((Mutex.ref m).set st' : BaseIO Unit) u = .mk () v ∧
        (m.mutex.unlock v).state = t := by
  unfold mutexRunPureStep
  rw [Mutex.atomically_ok_iff]
  constructor
  · rintro ⟨v, hbody, hunlock⟩
    rw [AtomicT.bind_ok] at hbody
    rcases hbody with ⟨st, u, hget, hrest⟩
    rw [AtomicT.get_apply, ST.Ref.get_IO_eq_ok] at hget
    cases hstep : step st cmd with
    | error err =>
      rw [hstep] at hrest
      dsimp only at hrest
      change EST.throw (IO.userError (toString err)) u = .ok reply v at hrest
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
      refine ⟨st, st', u, ((Mutex.ref m).set st' : BaseIO Unit) u |>.state, hget, hstep, ?_, hunlock⟩
      cases hsetBase : ((Mutex.ref m).set st' : BaseIO Unit) u with
      | mk unitVal stState => cases unitVal; rfl
  · rintro ⟨st, st', u, v, hget, hstep, hset, hunlock⟩
    refine ⟨v, ?_, hunlock⟩
    rw [AtomicT.bind_ok]
    refine ⟨st, u, ?_, ?_⟩
    · rw [AtomicT.get_apply, ST.Ref.get_IO_eq_ok]; exact hget
    · rw [hstep]
      dsimp only
      rw [AtomicT.bind_ok]
      refine ⟨(), v, ?_, ?_⟩
      · rw [AtomicT.set_EIO_eq, hset]
      · exact AtomicT.pure_eq reply (Mutex.ref m) v

/-- Exact error characterization of `mutexRunPureStep` under a `Std.Mutex`. -/
public theorem mutexRunPureStep_error_iff {State Cmd Err Reply : Type} [ToString Err]
    (step : State → Cmd → Except Err (Reply × State))
    (m : Std.Mutex State) (cmd : Cmd) (ioErr : IO.Error) (s t : World) :
    mutexRunPureStep step m cmd s = .error ioErr t ↔
      ∃ st err u,
        ((Mutex.ref m).get : BaseIO State) (m.mutex.lock s).state = .mk st u ∧
        step st cmd = .error err ∧
        IO.userError (toString err) = ioErr ∧
        (m.mutex.unlock u).state = t := by
  unfold mutexRunPureStep
  rw [Mutex.atomically_error_iff]
  constructor
  · rintro ⟨u, hbody, hunlock⟩
    rw [AtomicT.bind_apply, EIO.bind_error_iff] at hbody
    rcases hbody with (hget | ⟨st, w, hget, hrest⟩)
    · rw [AtomicT.get_apply] at hget
      have : ((Mutex.ref m).get : IO State) (m.mutex.lock s).state =
          ((Mutex.ref m).get : BaseIO State).toEIO (m.mutex.lock s).state := rfl
      rw [this, BaseIO.toEIO_eq] at hget; cases hget
    · rw [AtomicT.get_apply, ST.Ref.get_IO_eq_ok] at hget
      cases hstep : step st cmd with
      | error err =>
        rw [hstep] at hrest
        dsimp only at hrest
        change EST.throw (IO.userError (toString err)) w = .error ioErr u at hrest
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
    · rw [AtomicT.get_apply, ST.Ref.get_IO_eq_ok]; exact hget
    · rw [hstep]
      dsimp only
      rfl

end Hydra.WP
