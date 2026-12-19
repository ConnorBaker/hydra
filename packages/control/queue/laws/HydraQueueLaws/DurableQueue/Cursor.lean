module

public import HydraQueue.DurableQueue.Cursor
public import HydraFoundationProof.WP
public import Cslib.Foundations.Control.Monad.IsMonadHom
import all HydraQueue.DurableQueue.Cursor

namespace Hydra.Controller.DurableQueue

/-- `WindowCursor.withPage` agrees with `WindowCursorM.withPageM` after lifting
the observed cursor through `WindowCursor.toM`. -/
public theorem WindowCursor.withPage_eq_withPageM {α β : Type}
    (observe : IO WindowCursor) (read : Option String → IO (Array α × Option String))
    (visit : Array α → (IO β → IO β) → IO β) :
    WindowCursor.withPage observe read visit =
      WindowCursorM.withPageM (WindowCursor.toM <$> observe) read visit := by
  simp only [WindowCursor.withPage, WindowCursorM.withPageM, map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

/-- Translating `observe`, `read`, `visit`, and the cursor's `advance` action
along a monad homomorphism commutes with `WindowCursorM.withPageM`. -/
public theorem WindowCursorM.map_withPageM {m n : Type → Type} [Monad m] [Monad n]
    [LawfulMonad n] {α β : Type} (f : ∀ {γ}, m γ → n γ) (h : Cslib.IsMonadHom m n f)
    (observe : m (WindowCursorM m)) (read : Option String → m (Array α × Option String))
    (visitM : Array α → (m β → m β) → m β) (visitN : Array α → (n β → n β) → n β)
    (hvisit : ∀ rows (kM : m β → m β) (kN : n β → n β),
      (∀ x, f (kM x) = kN (f x)) → f (visitM rows kM) = visitN rows kN) :
    f (WindowCursorM.withPageM observe read visitM) =
      WindowCursorM.withPageM (@WindowCursorM.map m n f <$> f observe)
        (fun after => f (read after)) visitN := by
  simp only [WindowCursorM.withPageM, h.map_bind, map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1
  funext cursor
  simp only [WindowCursorM.map]
  congr 1
  funext ⟨rows, marker⟩
  apply hvisit
  intro next
  cases marker with
  | none => rfl
  | some token =>
    simp only [h.map_bind, discard, h.map_mapConst]

/-- Characterization of `ReaderT` pagination when `visit` preserves the reader
homomorphism. -/
public theorem WindowCursorM.withPageM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (observe : ReaderT ρ m (WindowCursorM (ReaderT ρ m)))
    (read : Option String → ReaderT ρ m (Array α × Option String))
    (visit : Array α → (ReaderT ρ m β → ReaderT ρ m β) → ReaderT ρ m β)
    (visitM : Array α → (m β → m β) → m β) (r : ρ)
    (hvisit : ∀ rows kM kN, (∀ x, (kM x).run r = kN (x.run r)) →
      (visit rows kM).run r = visitM rows kN) :
    (WindowCursorM.withPageM observe read visit).run r =
      WindowCursorM.withPageM
        (@WindowCursorM.map (ReaderT ρ m) m (fun x => x.run r) <$> observe.run r)
        (fun after => (read after).run r) visitM :=
  WindowCursorM.map_withPageM (fun x => x.run r)
    (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl))
    observe read visit visitM hvisit

/-- Characterization of `ExceptT` pagination: an `observe` or `read` error
aborts before any visit or cursor advance. -/
public theorem WindowCursorM.withPageM_exceptT {ε : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (observe : ExceptT ε m (WindowCursorM (ExceptT ε m)))
    (read : Option String → ExceptT ε m (Array α × Option String))
    (visit : Array α → (ExceptT ε m β → ExceptT ε m β) → ExceptT ε m β) :
    (WindowCursorM.withPageM observe read visit).run =
      (observe.run >>= fun
        | .ok cursor => (read cursor.after).run >>= fun
          | .ok (rows, marker) =>
            (visit rows fun next => do
              if let some token := marker then discard <| cursor.advance token
              next).run
          | .error e => pure (.error e)
        | .error e => pure (.error e)) := by
  simp only [WindowCursorM.withPageM, ExceptT.run_bind]
  congr 1
  funext res
  cases res with
  | error e => rfl
  | ok cursor =>
    dsimp only
    congr 1
    funext res
    cases res <;> rfl

/-- Characterization of `StateT` pagination threading state through `observe`,
`read`, and `visit` (including `advance` when a marker is present). -/
public theorem WindowCursorM.withPageM_stateT {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (observe : StateT σ m (WindowCursorM (StateT σ m)))
    (read : Option String → StateT σ m (Array α × Option String))
    (visit : Array α → (StateT σ m β → StateT σ m β) → StateT σ m β) (s : σ) :
    (WindowCursorM.withPageM observe read visit).run s =
      (observe.run s >>= fun (cursor, u) =>
        (read cursor.after).run u >>= fun ((rows, marker), v) =>
          (visit rows fun next => do
            if let some token := marker then discard <| cursor.advance token
            next).run v) := by
  rfl

/-- Pure trace events for bounded cursor pagination. -/
public inductive CursorEvent (α : Type) where
  | observe (after : Option String)
  | read (after : Option String) (rows : Array α) (marker : Option String)
  | visit (rows : Array α)
  | advance (token : String)
  | finish
  deriving DecidableEq, Repr

/-- Pure execution trace for cursor pagination. -/
public abbrev CursorTrace (α : Type) := List (CursorEvent α)

/-- Pagination without a marker never calls `advance`, even in `ExceptT`. -/
public theorem WindowCursorM.trace_no_marker {α : Type}
    (after : Option String) (rows : Array α) (err : String) (tr : CursorTrace α) :
    (WindowCursorM.withPageM
      (m := StateT (CursorTrace α) (Except String))
      (fun t => .ok (⟨after, fun _ _ => .error err, false⟩, t ++ [.observe after]))
      (fun a t => .ok ((rows, none), t ++ [.read a rows none]))
      (fun rs k t => do
        let ((), t') ← k (fun t'' => .ok ((), t'' ++ [.finish])) (t ++ [.visit rs])
        pure ((), t'))).run tr =
      .ok ((), tr ++ [.observe after, .read after rows none, .visit rows, .finish]) := by
  simp [WindowCursorM.withPageM, StateT.run, StateT.bind,
    Except.bind, Except.pure, bind, pure, List.append_assoc]

private theorem stateT_id_bind {σ α β : Type} (x : StateT σ Id α) (f : α → StateT σ Id β)
    (s : σ) : (x >>= f) s = f (x s).1 (x s).2 := rfl

private theorem stateT_id_discard {σ α : Type} (x : StateT σ Id α) (s : σ) :
    (discard x) s = ((), (x s).2) := rfl

/-- Pagination with a marker runs `observe`, `read`, `visit`, `advance`, and
`finish` in exact order. -/
public theorem WindowCursorM.trace_with_marker {α : Type}
    (after : Option String) (rows : Array α) (token : String) (won : Bool)
    (tr : CursorTrace α) :
    (WindowCursorM.withPageM
      (m := StateT (CursorTrace α) Id)
      (fun t => (⟨after, fun tok t' => (won, t' ++ [.advance tok]), false⟩, t ++ [.observe after]))
      (fun a t => ((rows, some token), t ++ [.read a rows (some token)]))
      (fun rs k t =>
        k (fun t'' => ((), t'' ++ [.finish])) (t ++ [.visit rs]))).run tr =
      ((), tr ++ [.observe after, .read after rows (some token), .visit rows, .advance token, .finish]) := by
  simp [WindowCursorM.withPageM, StateT.run, stateT_id_bind, stateT_id_discard, List.append_assoc]

/-- A failing `read` aborts pagination before `visit` or `advance`. -/
public theorem WindowCursorM.trace_read_error {α : Type}
    (after : Option String) (err : String) (tr : CursorTrace α) :
    (WindowCursorM.withPageM
      (m := ExceptT String (StateT (CursorTrace α) Id))
      (ExceptT.lift (fun t =>
        (⟨after, fun tok => ExceptT.lift (fun t' => (true, t' ++ [.advance tok])), false⟩,
          t ++ [.observe after])))
      (fun _ => ExceptT.mk (fun t => (.error err, t)))
      (fun rs k => do
        ExceptT.lift (fun t => ((), t ++ [.visit rs]))
        k (ExceptT.lift (fun t => ((), t ++ [.finish]))))).run.run tr =
      (.error err, tr ++ [.observe after]) := by
  simp [WindowCursorM.withPageM, ExceptT.run_bind, ExceptT.lift, ExceptT.mk, StateT.run]
  rfl

end Hydra.Controller.DurableQueue
