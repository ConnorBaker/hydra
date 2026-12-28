module

public import HydraFoundationProof.WP.Core
public import HydraFoundationProof.WP.Tactic
import all Init.System.IO
import all Init.System.ST

namespace Hydra.WP

open Lean.Order Std.WP

attribute [scoped instance] Std.Internal.Order.instPartialOrderProp
  Std.Internal.Order.instCompleteLatticeProp Lean.Order.instCCPOOfCompleteLattice

@[grind =] public theorem EIO.discard_ok_iff {ε α : Type} {x : EIO ε α} {s t : World} :
    (discard x : EIO ε Unit) s = .ok () t ↔ ∃ a, x s = .ok a t := by
  rw [Functor.discard, LawfulFunctor.map_const]
  change (Function.const α PUnit.unit <$> x) s = .ok () t ↔ _
  rw [map_eq_pure_bind, EIO.bind_ok_iff]; simp [EIO.pure_ok_iff]

public theorem EIO.discard_ok {ε α : Type} {x : EIO ε α} {s t : World}
    (h : discard x s = .ok () t) : ∃ a, x s = .ok a t := EIO.discard_ok_iff.mp h

@[spec]
public theorem Spec.tryFinally_EIO {ε α β : Type} (x : EIO ε α) (cleanup : EIO ε β)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (_root_.tryFinally x cleanup)
      (wp x (fun a s' => wp cleanup (fun _ s'' => post a s'') eposts s')
        (fun e s' => wp cleanup (fun _ s'' => eposts e s'') eposts s'))
      post eposts :=
  Triple.intro fun s hs =>
    (Spec.tryFinally x cleanup post eposts).le_wp s
      ((Spec.tryFinally'_EIO x (fun _ => cleanup) (fun p => post p.1) eposts).le_wp s hs)

/-- Run cleanup in the body's final world. A failing cleanup replaces either outcome. -/
public theorem EIO.tryFinally_eq {ε α β : Type} (x : EIO ε α) (cleanup : EIO ε β) (s : World) :
    tryFinally x cleanup s = match x s with
      | .ok a u => match cleanup u with
        | .ok _ t => .ok a t
        | .error e t => .error e t
      | .error e u => match cleanup u with
        | .ok _ t => .error e t
        | .error e' t => .error e' t := by
  unfold tryFinally
  rw [map_eq_pure_bind, EIO.bind_eq]
  dsimp only [MonadFinally.tryFinally', instMonadFinallyEIO, instMonadFinallyEIO._aux_1]
  cases x s <;> dsimp only <;> cases cleanup _ <;> rfl

public theorem BaseIO.tryFinally_eq {α β : Type} (x : BaseIO α) (cleanup : BaseIO β) (s : World) :
    tryFinally x cleanup s = .mk (x s).val (cleanup (x s).state).state := by
  unfold tryFinally; rfl

public theorem EIO.tryFinally_ok {ε α : Type} {x : EIO ε α} {cleanup : EIO ε Unit}
    {a : α} {s t : World} (h : tryFinally x cleanup s = .ok a t) :
    ∃ u, x s = .ok a u ∧ cleanup u = .ok () t := by
  rw [EIO.tryFinally_eq] at h
  cases hx : x s <;> rw [hx] at h <;> dsimp only at h <;>
    cases hc : cleanup _ <;> rw [hc] at h <;> cases h
  exact ⟨_, rfl, hc⟩

/-- Commute a successful prefix out of `tryFinally`, even if cleanup fails. -/
public theorem EIO.tryFinally_bind_ok {ε α β γ : Type} {f : EIO ε α} {a : α} {s t : World}
    (k : α → EIO ε β) (cleanup : EIO ε γ) (h : f s = .ok a t) :
    tryFinally (f >>= k) cleanup s = tryFinally (k a) cleanup t := by
  rw [EIO.tryFinally_eq, EIO.tryFinally_eq, EIO.bind_of_ok _ h]

/-- A positive result cannot have come from the fallback. -/
public theorem EIO.tryCatch_some {ε α : Type} {x : EIO ε (Option α)} {a : α}
    {s t : World} (h : tryCatch x (fun _ => pure none) s = .ok (some a) t) :
    x s = .ok (some a) t := by
  apply Triple.of_ok h; set_option experimental.vcgen true in vcgen <;> grind

/-- Mapping leaves the action's final world unchanged, on either outcome. -/
public theorem EIO.map_eq {ε α β : Type} (f : α → β) (x : EIO ε α) (s : World) :
    (f <$> x) s = match x s with
      | .ok a t => .ok (f a) t
      | .error e t => .error e t := by
  rw [map_eq_pure_bind, EIO.bind_eq]; cases x s <;> rfl

public theorem EIO.map_ok_iff {ε α β : Type} {f : α → β} {x : EIO ε α} {s t : World} {b : β} :
    (f <$> x) s = .ok b t ↔ ∃ a, x s = .ok a t ∧ f a = b := by
  rw [EIO.map_eq]; cases x s <;> simp [and_assoc]
  exact and_comm

public theorem EIO.map_error_iff {ε α β : Type} {f : α → β} {x : EIO ε α} {s t : World} {e : ε} :
    (f <$> x) s = .error e t ↔ x s = .error e t := by
  rw [EIO.map_eq]; cases x s <;> simp

public theorem IO.ofExcept_eq {ε α : Type} [ToString ε] (e : Except ε α) :
    IO.ofExcept e = match e with | .ok a => pure a | .error err => throw (IO.userError (toString err)) := by
  unfold IO.ofExcept; rfl

public theorem IO.ofExcept_ok_eq {ε α : Type} [ToString ε] (a : α) :
    IO.ofExcept (.ok a : Except ε α) = pure a := by rw [IO.ofExcept_eq]

public theorem IO.ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {a : α} {s t : World}
    (h : IO.ofExcept x s = .ok a t) : x = .ok a ∧ s = t := by
  cases x with
  | ok _ => rw [IO.ofExcept_ok_eq] at h; obtain ⟨rfl, rfl⟩ := EIO.pure_ok h; exact ⟨rfl, rfl⟩
  | error _ => rw [IO.ofExcept_eq] at h; exact (EIO.throw_ok_absurd h).elim

@[grind =] public theorem IO.ofExcept_ok_iff {ε α : Type} [ToString ε] {x : Except ε α} {a : α} {s t : World} :
    IO.ofExcept x s = .ok a t ↔ x = .ok a ∧ s = t :=
  ⟨IO.ofExcept_ok, fun ⟨hx, hs⟩ => hx ▸ hs ▸ (by rw [IO.ofExcept_ok_eq, EIO.pure_eq])⟩

@[grind =] public theorem IO.ofExcept_error_iff {ε α : Type} [ToString ε] {x : Except ε α} {err : IO.Error}
    {s t : World} :
    IO.ofExcept x s = .error err t ↔ ∃ e, x = .error e ∧ IO.userError (toString e) = err ∧ s = t := by
  cases x with
  | ok _ => rw [IO.ofExcept_ok_eq]; exact ⟨fun h => (EIO.pure_error_absurd h).elim, fun ⟨_, h, _⟩ => by cases h⟩
  | error _ => rw [IO.ofExcept_eq]; simp [EIO.throw_error_iff]

@[grind =] public theorem IO.FS.withFile_eq {α : Type} (fn : System.FilePath) (mode : IO.FS.Mode)
    (f : IO.FS.Handle → IO α) : IO.FS.withFile fn mode f = (IO.FS.Handle.mk fn mode >>= f) := by
  unfold IO.FS.withFile; rfl

@[grind =] public theorem IO.FS.withFile_ok_iff {α : Type} {fn : System.FilePath} {mode : IO.FS.Mode}
    {f : IO.FS.Handle → IO α} {a : α} {s t : World} :
    IO.FS.withFile fn mode f s = .ok a t ↔ ∃ hnd u, IO.FS.Handle.mk fn mode s = .ok hnd u ∧ f hnd u = .ok a t := by
  rw [IO.FS.withFile_eq, EIO.bind_ok_iff]

@[grind =] public theorem IO.FS.withFile_error_iff {α : Type} {fn : System.FilePath} {mode : IO.FS.Mode}
    {f : IO.FS.Handle → IO α} {e : IO.Error} {s t : World} :
    IO.FS.withFile fn mode f s = .error e t ↔
      IO.FS.Handle.mk fn mode s = .error e t ∨ ∃ hnd u, IO.FS.Handle.mk fn mode s = .ok hnd u ∧ f hnd u = .error e t := by
  rw [IO.FS.withFile_eq, EIO.bind_error_iff]

@[spec]
public theorem Spec.withFile {α : Type} (fn : System.FilePath) (mode : IO.FS.Mode)
    (f : IO.FS.Handle → IO α) (post : α → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (IO.FS.withFile fn mode f)
      (wp (IO.FS.Handle.mk fn mode) (fun hnd => wp (f hnd) post eposts) eposts) post eposts := by
  rw [IO.FS.withFile_eq]; exact Spec.bind (IO.FS.Handle.mk fn mode) f

@[grind =] public theorem ST.Ref.get_IO_eq_ok {α : Type} {r : IO.Ref α} {a : α} {s t : World} :
    (r.get : IO α) s = .ok a t ↔ (r.get : BaseIO α) s = .mk a t := BaseIO.toIO_eq_ok

public theorem ST.Ref.set_IO_eq {α : Type} (r : IO.Ref α) (a : α) (s : World) :
    (r.set a : IO Unit) s = (r.set a : BaseIO Unit).toIO s := by
  change BaseIO.toEIO (ST.Prim.Ref.set r a) s = _; rfl

@[grind =] public theorem ST.Ref.modifyGet_BaseIO_eq {α β : Type} (r : IO.Ref α) (f : α → β × α) (s : World) :
    (r.modifyGet f : BaseIO β) s =
      let rd := (r.get : BaseIO α) s; let res := f rd.val; let wr := (r.set res.2 : BaseIO Unit) rd.state
      .mk res.1 wr.state := by
  unfold ST.Ref.get ST.Ref.set
  change ST.Prim.Ref.modifyGet r f s = let rd := ST.Prim.Ref.get r s; let res := f rd.val; let wr := ST.Prim.Ref.set r res.2 rd.state; .mk res.1 wr.state
  unfold ST.Prim.Ref.modifyGet
  change (ST.bind (ST.Prim.Ref.get r) fun v => let p := f v; ST.bind (ST.Prim.Ref.set r p.2) fun _ => ST.pure p.1) s = _
  unfold ST.bind ST.pure; cases hget : (ST.Prim.Ref.get r : BaseIO α) s with | mk _ _ => dsimp only

@[grind =] public theorem ST.Ref.modifyGet_IO_eq {α β : Type} (r : IO.Ref α) (f : α → β × α) (s : World) :
    (r.modifyGet f : IO β) s =
      let rd := (r.get : BaseIO α) s; let res := f rd.val; let wr := (r.set res.2 : BaseIO Unit) rd.state
      .ok res.1 wr.state := by
  change BaseIO.toEIO (r.modifyGet f : BaseIO β) s = _; rw [BaseIO.toEIO_eq, ST.Ref.modifyGet_BaseIO_eq]

@[grind =] public theorem ST.Ref.modify_BaseIO_eq {α : Type} (r : IO.Ref α) (f : α → α) (s : World) :
    (r.modify f : BaseIO Unit) s =
      let rd := (r.get : BaseIO α) s; let wr := (r.set (f rd.val) : BaseIO Unit) rd.state
      .mk () wr.state := by
  unfold ST.Ref.get ST.Ref.set
  change ST.Prim.Ref.modify r f s = let rd := ST.Prim.Ref.get r s; let wr := ST.Prim.Ref.set r (f rd.val) rd.state; .mk () wr.state
  unfold ST.Prim.Ref.modify
  change (ST.bind (ST.Prim.Ref.get r) fun v => ST.Prim.Ref.set r (f v)) s = _
  unfold ST.bind; cases hget : (ST.Prim.Ref.get r : BaseIO α) s with | mk _ _ => dsimp only

public theorem Triple.of_BaseIO_lift {ε α : Type} (x : BaseIO α)
    {pre : World → Prop} {post : α → World → Prop} {eposts : ε → World → Prop}
    (ht : Triple x pre post estack⟨⟩) : Triple (MonadLift.monadLift x : EIO ε α) pre post eposts :=
  Triple.intro fun s h => (Spec.monadLift_BaseIO_EIO (ε := ε) x post eposts).le_wp s (ht.le_wp s h)

@[spec] public theorem Spec.stRef_get_BaseIO {α : Type} (r : IO.Ref α) (post : α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.get : BaseIO α) (fun s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a u) post eposts :=
  Spec.call_BaseIO (r.get : BaseIO α) post eposts

@[spec] public theorem Spec.stRef_get_EIO {ε α : Type} (r : IO.Ref α) (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.get : EIO ε α) (fun s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a u) post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_get_BaseIO r post estack⟨⟩)

@[spec] public theorem Spec.stRef_set_BaseIO {α : Type} (r : IO.Ref α) (a : α) (post : PUnit → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.set a : BaseIO Unit) (fun s => ∀ u, (r.set a : BaseIO Unit) s = .mk () u → post () u) post eposts :=
  Triple.intro fun s h => by
    rw [BaseIO.wp_apply_eq]; cases hset : (r.set a : BaseIO Unit) s with | mk u' u => cases u'; exact h u hset

@[spec] public theorem Spec.stRef_set_EIO {ε α : Type} (r : IO.Ref α) (a : α) (post : PUnit → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.set a : EIO ε Unit) (fun s => ∀ u, (r.set a : BaseIO Unit) s = .mk () u → post () u) post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_set_BaseIO r a post estack⟨⟩)

@[spec] public theorem Spec.stRef_modifyGet_BaseIO {α β : Type} (r : IO.Ref α) (f : α → β × α)
    (post : β → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.modifyGet f : BaseIO β)
      (fun s => let rd := (r.get : BaseIO α) s; let res := f rd.val; let wr := (r.set res.2 : BaseIO Unit) rd.state
        post res.1 wr.state) post eposts :=
  Triple.intro fun _ h => by rw [BaseIO.wp_apply_eq, ST.Ref.modifyGet_BaseIO_eq]; exact h

@[spec] public theorem Spec.stRef_modifyGet_EIO {ε α β : Type} (r : IO.Ref α) (f : α → β × α)
    (post : β → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.modifyGet f : EIO ε β)
      (fun s => let rd := (r.get : BaseIO α) s; let res := f rd.val; let wr := (r.set res.2 : BaseIO Unit) rd.state
        post res.1 wr.state) post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_modifyGet_BaseIO r f post estack⟨⟩)

@[spec] public theorem Spec.stRef_modify_BaseIO {α : Type} (r : IO.Ref α) (f : α → α)
    (post : PUnit → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.modify f : BaseIO Unit)
      (fun s => let rd := (r.get : BaseIO α) s; let wr := (r.set (f rd.val) : BaseIO Unit) rd.state
        post () wr.state) post eposts :=
  Triple.intro fun _ h => by rw [BaseIO.wp_apply_eq, ST.Ref.modify_BaseIO_eq]; exact h

@[spec] public theorem Spec.stRef_modify_EIO {ε α : Type} (r : IO.Ref α) (f : α → α)
    (post : PUnit → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.modify f : EIO ε Unit)
      (fun s => let rd := (r.get : BaseIO α) s; let wr := (r.set (f rd.val) : BaseIO Unit) rd.state
        post () wr.state) post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_modify_BaseIO r f post estack⟨⟩)

@[spec] public theorem Spec.io_mkRef_BaseIO {α : Type} (a : α) (post : IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (IO.mkRef a : BaseIO (IO.Ref α))
      (fun s => ∀ r u, (IO.mkRef a : BaseIO (IO.Ref α)) s = .mk r u → post r u) post eposts :=
  Spec.call_BaseIO (IO.mkRef a : BaseIO (IO.Ref α)) post eposts

@[spec] public theorem Spec.io_mkRef_EIO {ε α : Type} (a : α) (post : IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (IO.mkRef a : EIO ε (IO.Ref α))
      (fun s => ∀ r u, (IO.mkRef a : BaseIO (IO.Ref α)) s = .mk r u → post r u) post eposts :=
  Triple.of_BaseIO_lift _ (Spec.io_mkRef_BaseIO a post estack⟨⟩)

@[grind =] public theorem OptionT.bind_some_iff {ε α β : Type} {x : OptionT (EIO ε) α}
    {k : α → OptionT (EIO ε) β} {v : β} {s t : World} :
    (x >>= k).run s = .ok (some v) t ↔ ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  constructor
  · intro ok; obtain ⟨res, m, hx, hk⟩ := EIO.bind_ok ok
    cases res with | none => cases (EIO.pure_ok hk).1 | some a => exact ⟨a, m, hx, hk⟩
  · rintro ⟨a, m, hx, hk⟩
    change (x.run >>= fun | some a => (k a).run | none => pure none) s = .ok (some v) t
    rwa [EIO.bind_of_ok _ hx]

public theorem OptionT.bind_some {ε α β : Type} {x : OptionT (EIO ε) α} {k : α → OptionT (EIO ε) β}
    {v : β} {s t : World} (ok : (x >>= k).run s = .ok (some v) t) :
    ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := OptionT.bind_some_iff.mp ok

@[grind =] public theorem OptionT.lift_some_iff {ε α : Type} {x : EIO ε α} {a : α} {s t : World} :
    (OptionT.lift x).run s = .ok (some a) t ↔ x s = .ok a t := by
  constructor
  · intro ok; obtain ⟨_, _, hx, hp⟩ := EIO.bind_ok ok; obtain ⟨hs, rfl⟩ := EIO.pure_ok hp; cases hs; exact hx
  · intro hx; change (x >>= fun a => pure (some a)) s = .ok (some a) t; rw [EIO.bind_of_ok _ hx, EIO.pure_eq]

public theorem OptionT.lift_some {ε α : Type} {x : EIO ε α} {a : α} {s t : World}
    (ok : (OptionT.lift x).run s = .ok (some a) t) : x s = .ok a t := OptionT.lift_some_iff.mp ok

@[grind =] public theorem OptionT.guard_some_iff {ε : Type} {p : Prop} [Decidable p] {s t : World} :
    (guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t ↔ p ∧ s = t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, OptionT.run, true_and]
    exact EIO.pure_ok_iff.trans (by simp)
  · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run, false_and, iff_false]
    intro h; cases (EIO.pure_ok (h := h)).1

public theorem OptionT.guard_some {ε : Type} {p : Prop} [Decidable p] {s t : World}
    (ok : (guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t) : p ∧ s = t := OptionT.guard_some_iff.mp ok

public theorem OptionT.pure_some {ε α : Type} {o : Option α} {a : α} {s t : World}
    (ok : (OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t) : o = some a ∧ s = t := EIO.pure_ok ok

@[grind =] public theorem OptionT.pure_some_iff {ε α : Type} {o : Option α} {a : α} {s t : World} :
    (OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t ↔ o = some a ∧ s = t := EIO.pure_ok_iff

@[grind =] public theorem ExceptT.bind_ok_iff {ε ε' α β : Type} {x : ExceptT ε' (EIO ε) α}
    {k : α → ExceptT ε' (EIO ε) β} {b : β} {s t : World} :
    (x >>= k).run s = .ok (.ok b) t ↔ ∃ a m, x.run s = .ok (.ok a) m ∧ (k a).run m = .ok (.ok b) t := by
  constructor
  · intro ok; obtain ⟨res, m, hx, hk⟩ := EIO.bind_ok ok
    cases res with | error => cases (EIO.pure_ok hk).1 | ok a => exact ⟨a, m, hx, hk⟩
  · rintro ⟨a, m, hx, hk⟩
    change (x.run >>= fun | Except.ok a => (k a).run | Except.error e => pure (.error e)) s = .ok (.ok b) t
    rwa [EIO.bind_of_ok _ hx]

public theorem ExceptT.bind_ok {ε ε' α β : Type} {x : ExceptT ε' (EIO ε) α}
    {k : α → ExceptT ε' (EIO ε) β} {b : β} {s t : World}
    (ok : (x >>= k).run s = .ok (.ok b) t) :
    ∃ a m, x.run s = .ok (.ok a) m ∧ (k a).run m = .ok (.ok b) t := ExceptT.bind_ok_iff.mp ok

@[grind =] public theorem ExceptT.lift_ok_iff {ε ε' α : Type} {x : EIO ε α} {a : α} {s t : World} :
    (ExceptT.lift x : ExceptT ε' (EIO ε) α).run s = .ok (.ok a) t ↔ x s = .ok a t := by
  constructor
  · intro ok; obtain ⟨_, _, hx, hp⟩ := EIO.bind_ok ok; obtain ⟨ho, rfl⟩ := EIO.pure_ok hp; cases ho; exact hx
  · intro hx; change (x >>= fun a => pure (Except.ok a)) s = EST.Out.ok (Except.ok a) t
    rw [EIO.bind_of_ok _ hx, EIO.pure_eq]

@[grind =] public theorem ReaderT.bind_ok_iff {ρ ε α β : Type} {x : ReaderT ρ (EIO ε) α}
    {k : α → ReaderT ρ (EIO ε) β} {r : ρ} {b : β} {s t : World} :
    (x >>= k).run r s = .ok b t ↔ ∃ a m, x.run r s = .ok a m ∧ (k a).run r m = .ok b t := EIO.bind_ok_iff

@[grind =] public theorem ReaderT.lift_ok_iff {ρ ε α : Type} {x : EIO ε α} {r : ρ} {a : α} {s t : World} :
    (MonadLift.monadLift x : ReaderT ρ (EIO ε) α).run r s = .ok a t ↔ x s = .ok a t := Iff.rfl

public theorem OptionT.run_pure {m : Type → Type} [Monad m] {α : Type} (a : α) :
    (Pure.pure a : OptionT m α).run = pure (some a) := rfl

public theorem OptionT.readerT_monadLift_io_run {ρ α : Type} (x : IO α) (r : ρ) :
    (liftM x : OptionT (ReaderT ρ IO) α).run.run r = (x >>= fun a => pure (some a)) := rfl

public theorem ReaderT.run_bind {ρ : Type} {m : Type → Type} [Monad m] {α β : Type}
    (x : ReaderT ρ m α) (k : α → ReaderT ρ m β) (r : ρ) :
    (x >>= k).run r = (x.run r >>= fun a => (k a).run r) := rfl

public theorem ReaderT.run_pure {ρ : Type} {m : Type → Type} [Monad m] {α : Type}
    (a : α) (r : ρ) : (Pure.pure a : ReaderT ρ m α).run r = pure a := rfl

public theorem ReaderT.run_throw {ρ ε : Type} {m : Type → Type} [Monad m] [MonadExceptOf ε m]
    {α : Type} (e : ε) (r : ρ) : (throw e : ReaderT ρ m α).run r = throw e := rfl

public theorem ReaderT.run_read_bind {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} (r : ρ) (k : ρ → ReaderT ρ m α) :
    (MonadReader.read >>= k).run r = (k r).run r := pure_bind (m := m) r (fun env => (k env).run r)

public theorem ExceptT.run_bind {ε : Type} {m : Type → Type} [Monad m] {α β : Type}
    (x : ExceptT ε m α) (k : α → ExceptT ε m β) :
    (x >>= k).run = (x.run >>= fun | .error e => pure (.error e) | .ok a => (k a).run) :=
  congrArg (x.run >>= ·) (funext fun | .error _ => rfl | .ok _ => rfl)

public theorem ExceptT.run_pure {ε : Type} {m : Type → Type} [Monad m] {α : Type}
    (a : α) : (Pure.pure a : ExceptT ε m α).run = pure (.ok a) := rfl

public theorem ExceptT.run_throw {ε : Type} {m : Type → Type} [Monad m] {α : Type}
    (e : ε) : (throw e : ExceptT ε m α).run = pure (.error e) := rfl

public theorem ReaderT.exceptT_throw_bind_error {ρ ε α β : Type} {r : ρ} {e : ε}
    {k : α → ReaderT ρ (ExceptT ε IO) β} {s t : World} {out : Except ε β}
    (h : ((throw e >>= k).run r).run s = .ok out t) : ∃ err, out = .error err := by
  rw [ReaderT.run_bind, ReaderT.run_throw, ExceptT.run_bind, ExceptT.run_throw, pure_bind] at h
  dsimp only at h; exact ⟨e, (EIO.pure_ok h).1.symm⟩

public theorem EIO.throw_bind_ok_absurd {ε α β : Type} {e : ε} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (throw e >>= f) s = .ok b t) : False := by
  obtain ⟨_, _, ht, _⟩ := EIO.bind_ok h; exact EIO.throw_ok_absurd ht

public theorem OptionT.lift_throw_EIO_some_absurd {ε α : Type} {e : ε} {x : α} {s t : World}
    (h : (OptionT.lift (throw e : EIO ε α)).run s = .ok (some x) t) : False := by
  obtain ⟨_, _, ht, _⟩ := EIO.bind_ok h; exact EIO.throw_ok_absurd ht

public theorem OptionT.ofExcept_IO_some_ok {ε α : Type} [ToString ε] {x : Except ε (Option α)}
    {y : α} {s t : World} (h : OptionT.run (IO.ofExcept x) s = .ok (some y) t) :
    x = .ok (some y) ∧ s = t := IO.ofExcept_ok h

/-- Ordered successful observations, with a separate world transition at
*each occurrence*. Repeated inputs need not return the same answer. -/
public inductive Traversal {α β : Type} (step : α → World → β → World → Prop) :
    List α → World → List β → World → Prop where
  | nil (s) : Traversal step [] s [] s
  | cons {x xs y ys s u t} (head : step x s y u) (tail : Traversal step xs u ys t) :
      Traversal step (x :: xs) s (y :: ys) t

section
variable {ε α β : Type} {f : α → EIO ε β} {xs : List α} {ys : List β} {s t : World}
  {step : α → World → β → World → Prop}

public theorem Traversal.length_eq (h : Traversal step xs s ys t) : xs.length = ys.length := by
  induction h <;> simp_all

public theorem Traversal.getElem? {i : Nat} {y : β}
    (h : Traversal step xs s ys t) (row : ys[i]? = some y) :
    ∃ x u v, xs[i]? = some x ∧ step x u y v := by
  induction h generalizing i with
  | nil => simp at row
  | cons head _ ih =>
    cases i with
    | zero => cases row; exact ⟨_, _, _, rfl, head⟩
    | succ i => exact ih (i := i) row

public theorem List.mapM_ok_iff
    (exactStep : ∀ x u y v, f x u = .ok y v ↔ step x u y v) :
    xs.mapM f s = .ok ys t ↔ Traversal step xs s ys t := by
  induction xs generalizing s ys with
  | nil =>
    rw [List.mapM_nil, EIO.pure_ok_iff]
    exact ⟨fun ⟨rfl, rfl⟩ => .nil _, fun | .nil _ => ⟨rfl, rfl⟩⟩
  | cons x xs ih =>
    rw [List.mapM_cons, EIO.bind_ok_iff]
    simp only [bind_pure_comp, EIO.map_ok_iff, exactStep, ih]
    exact ⟨fun ⟨_, _, head, _, tail, h⟩ => h ▸ .cons head tail,
      fun | .cons head tail => ⟨_, _, head, _, tail, rfl⟩⟩

public theorem Array.mapM_ok_iff {xs : Array α} {ys : Array β}
    (exactStep : ∀ x u y v, f x u = .ok y v ↔ step x u y v) :
    xs.mapM f s = .ok ys t ↔ Traversal step xs.toList s ys.toList t := by
  rw [← List.mapM_ok_iff exactStep, ← Array.toList_mapM, EIO.map_ok_iff]
  simp

end

public theorem List.mapM_EIO_inv {ε α β : Type} {f : α → EIO ε β} {xs : List α} {ys : List β}
    {s t : World} (Inv : List α → List β → World → Prop)
    (hstep : ∀ pref cur suff acc u y v,
      xs = pref ++ cur :: suff → Inv pref acc u → f cur u = .ok y v → Inv (pref ++ [cur]) (acc ++ [y]) v)
    (hinit : Inv [] [] s) (run : xs.mapM f s = .ok ys t) : Inv xs ys t := by
  have trace := (List.mapM_ok_iff (f := f) (step := fun x u y v => f x u = .ok y v)
    (fun _ _ _ _ => Iff.rfl)).mp run
  clear run
  induction trace generalizing Inv with
  | nil => exact hinit
  | @cons x _ y _ _ _ _ first _ ih =>
    exact ih (fun pref acc w => Inv (x :: pref) (y :: acc) w)
      (fun pref cur suff acc w z v' hxs => hstep (x :: pref) cur suff (y :: acc) w z v' (by simpa using hxs))
      (hstep [] x _ [] _ y _ rfl hinit first)

@[spec]
public theorem Spec.ofExcept_ExceptT {ε ε' α : Type} (e : Except ε α)
    (post : α → World → Prop) (eposts : (ε → World → Prop) × (ε' → World → Prop)) :
    Triple (MonadExcept.ofExcept e : ExceptT ε (EIO ε') α)
      (fun s => (∀ a, e = .ok a → post a s) ∧ (∀ err, e = .error err → eposts.1 err s))
      post eposts :=
  Triple.intro fun s ⟨hok, herr⟩ => (Spec.call_ExceptT _ post eposts).le_wp s (by
    cases e <;> (refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩ <;>
      change EST.pure _ s = _ at h <;> unfold EST.pure at h <;> simp_all))

public theorem Triple.of_ExceptT_run {ε ε' α : Type} {x : ExceptT ε (EIO ε') α}
    {a : Except ε α} {s t : World} {P : Prop} (h : x.run s = .ok a t)
    (ht : Triple x (fun u => u = s)
      (fun r u => .ok r = a → u = t → P)
      (fun err u => .error err = a → u = t → P, fun _ _ => True)) : P := by
  have hwp := (Spec.run_ExceptT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp; cases a <;> exact hwp rfl rfl

@[spec low]
public theorem Spec.ofExcept_ExceptT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {ε α : Type} (e : Except ε α) (post : α → Pred) (eposts : (ε → Pred) × EPosts) :
    Triple (MonadExcept.ofExcept e : ExceptT ε m α)
      (match e with | .ok a => post a | .error err => eposts.1 err) post eposts := by
  cases e with | ok a => exact Triple.pure a PartialOrder.rel_refl | error err => exact Spec.throw_ExceptT err post eposts

@[spec low]
public theorem Spec.mk_OptionT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {α : Type} (x : m (Option α)) (post : α → Pred) (eposts : (Unit → Pred) × EPosts) :
    Triple (OptionT.mk x : OptionT m α)
      (wp x (fun r => match r with | some a => post a | none => eposts.1 ()) eposts.2) post eposts := by
  refine Triple.intro ?_
  rw [show (fun r => match r with | some a => post a | none => eposts.1 ()) = pushOption post eposts.1
    from funext fun r => by cases r <;> rfl]
  simp only [WP.wp, WP.trans, PredTrans.pushOptionT, PredTrans.apply_mk]; exact PartialOrder.rel_refl

@[spec]
public theorem Spec.failure_OptionT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {α : Type} (post : α → Pred) (eposts : (Unit → Pred) × EPosts) :
    Triple (failure : OptionT m α) (eposts.1 ()) post eposts :=
  Spec.throw_OptionT.{0, 0, 0} PUnit.unit post eposts

public theorem Spec.guard_OptionT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {p : Prop} [Decidable p] (post : Unit → Pred) (eposts : (Unit → Pred) × EPosts) :
    Triple (guard p : OptionT m Unit) (if p then post () else eposts.1 ()) post eposts := by
  by_cases h : p <;> simp only [guard, h, ↓reduceIte]
  · exact Triple.pure () PartialOrder.rel_refl
  · exact Spec.failure_OptionT_WP post eposts

@[spec low]
public theorem Spec.mk_ReaderT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {ρ α : Type} (f : ρ → m α) (post : α → ρ → Pred) (eposts : EPosts) :
    Triple (ReaderT.mk f : ReaderT ρ m α) (fun r => wp (f r) (fun a => post a r) eposts) post eposts :=
  Triple.intro fun _ => by simp only [WP.wp, WP.trans, PredTrans.apply_mk]; exact PartialOrder.rel_refl

public theorem Array.mapIdxM_BaseIO_getElem? {α β : Type} {xs : Array α} {ys : Array β}
    {f : Nat → α → BaseIO β} {s t : World} (done : xs.mapIdxM f s = ⟨ys, t⟩) :
    ys.size = xs.size ∧
      ∀ (index : Nat) y, ys[index]? = some y → ∃ x a b, xs[index]? = some x ∧ f index x a = ⟨y, b⟩ := by
  have loop (n j : Nat) (h : n + j = xs.size) (acc : Array β) (len : acc.size = j) (u : World)
      (out : Array.mapFinIdxM.map xs (fun i x _ => f i x) n j h acc u = ⟨ys, t⟩) :
      ys.size = xs.size ∧ ∀ (index : Nat) y, ys[index]? = some y →
        acc[index]? = some y ∨ ∃ x a b, xs[index]? = some x ∧ f index x a = ⟨y, b⟩ := by
    induction n generalizing j acc u with
    | zero => rw [Array.mapFinIdxM.map.eq_1, BaseIO.pure_eq] at out; cases out; exact ⟨by omega, fun _ _ => .inl⟩
    | succ n ih =>
      rw [Array.mapFinIdxM.map.eq_2, BaseIO.bind_eq] at out
      obtain ⟨size, entries⟩ := ih (j + 1) (by omega)
        (acc.push (f j xs[j] u).val) (by simp [len]) (f j xs[j] u).state out
      refine ⟨size, fun index y row => (entries index y row).elim (fun first => ?_) .inr⟩
      rw [Array.getElem?_push, len] at first
      split at first
      · cases first; subst index; exact .inr ⟨_, u, _, Array.getElem?_eq_getElem (by omega), rfl⟩
      · exact .inl first
  exact ⟨(loop xs.size 0 rfl _ rfl s done).1,
    fun i y row => ((loop xs.size 0 rfl _ rfl s done).2 i y row).resolve_left (by simp)⟩

public theorem Array.mapM_EIO_getElem? {ε α β : Type} {xs : Array α} {ys : Array β}
    {f : α → EIO ε β} {s t : World} {index : Nat} {y : β}
    (done : xs.mapM f s = .ok ys t) (row : ys[index]? = some y) :
    ∃ x a b, xs[index]? = some x ∧ f x a = .ok y b := by
  have trace := (Array.mapM_ok_iff (f := f) (step := fun x a b t => f x a = .ok b t)
    (fun _ _ _ _ => Iff.rfl)).mp done
  simpa using trace.getElem? (i := index) (y := y) (by simpa using row)

public theorem Array.forIn_EIO_inv {ε α β : Type} {xs : Array α} {init out : β}
    {step : α → β → EIO ε (ForInStep β)} {s t : World}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ x b u y v, P b → step x b u = .ok y v → P y.value)
    (run : forIn xs init step s = .ok out t) : P out :=
  Array.forIn_EIO_ok_inv xs init step (fun b _ => P b) (fun b _ => P b) hinit
    (fun x _ b n u v hb h => hstep x b u (.yield n) v hb h)
    (fun x _ b n u v hb h => hstep x b u (.done n) v hb h)
    (fun _ _ h => h) run

public theorem of_except_ok {ε α : Type} {x : Except ε α} {a : α} {P : Prop}
    (h : x = .ok a) (ht : Triple x True (fun r => r = a → P) (fun _ => True)) : P := by
  have hwp := ht.le_wp trivial; rw [h] at hwp
  simp only [WP.wp, WP.trans, PredTrans.apply_mk, pushExcept] at hwp; exact hwp trivial

public theorem EIO.toBaseIO_ok {ε α : Type} {act : EIO ε α} {a : α} {s t : World}
    (h1 : (EIO.toBaseIO act s).1 = .ok a) (h2 : (EIO.toBaseIO act s).2 = t) : act s = .ok a t :=
  EIO.toBaseIO_eq_ok.mp (by cases heq : EIO.toBaseIO act s; simp_all)

/-- A trailing pure decoder does not introduce an extra world witness. -/
public theorem IO.bind_ofExcept_ok_iff {ε α β : Type} [ToString ε] {x : IO α} {f : α → Except ε β}
    {s t : World} {b : β} :
    (x >>= fun a => IO.ofExcept (f a)) s = .ok b t ↔ ∃ a, x s = .ok a t ∧ f a = .ok b := by
  rw [EIO.bind_ok_iff]
  simp only [IO.ofExcept_ok_iff]
  exact ⟨fun ⟨a, _, h, k, rfl⟩ => ⟨a, h, k⟩, fun ⟨a, h, k⟩ => ⟨a, t, h, k, rfl⟩⟩

/-- Invert straight-line actions. Bind retains the intermediate world;
only pure steps can eliminate a world. Leave branch choices to the caller. -/
macro "peel_eio" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [↓pure_bind, ↓bind_pure, ↓bind_pure_comp, ↓IO.bind_ofExcept_ok_iff,
      EIO.bind_ok_iff, EIO.bind_error_iff,
      EIO.pure_eq, EIO.throw_eq, EST.Out.ok.injEq, EST.Out.error.injEq,
      EIO.map_ok_iff, EIO.map_error_iff, IO.ofExcept_ok_iff, IO.ofExcept_error_iff,
      ExceptT.bind_ok_iff, ExceptT.lift_ok_iff, OptionT.bind_some_iff,
      OptionT.lift_some_iff, OptionT.guard_some_iff, OptionT.readerT_guard_some_iff,
      OptionT.pure_some_iff, ReaderT.bind_ok_iff, ReaderT.lift_ok_iff,
      and_assoc, exists_and_left, exists_eq_left', exists_eq_right, exists_eq_right', true_and, false_and, or_false, false_or] $[$loc]?)

end Hydra.WP
