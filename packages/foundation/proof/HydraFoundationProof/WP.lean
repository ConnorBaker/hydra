module

public import HydraFoundationProof.WP.Core
public import HydraFoundationProof.WP.Tactic
import all Init.System.IO
import all Init.System.ST

namespace Hydra.WP

open Lean.Order Std.WP

attribute [scoped instance] Std.Internal.Order.instPartialOrderProp
  Std.Internal.Order.instCompleteLatticeProp Lean.Order.instCCPOOfCompleteLattice

public theorem EIO.discard_ok {ε α : Type} {x : EIO ε α} {s t : World}
    (h : discard x s = .ok () t) : ∃ a, x s = .ok a t := EST.discard_ok h

@[grind =] public theorem EIO.discard_ok_iff {ε α : Type} {x : EIO ε α} {s t : World} :
    (discard x : EIO ε Unit) s = .ok () t ↔ ∃ a, x s = .ok a t := EST.discard_ok_iff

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

public theorem EIO.tryFinally_ok {ε α : Type} {x : EIO ε α} {cleanup : EIO ε Unit}
    {a : α} {s t : World} (h : tryFinally x cleanup s = .ok a t) :
    ∃ u, x s = .ok a u ∧ cleanup u = .ok () t := EST.tryFinally_ok h

public theorem EIO.tryFinally_ok_of {ε α β : Type} {x : EIO ε α} {cleanup : EIO ε β}
    {a : α} {b : β} {s u t : World} (hx : x s = .ok a u) (hc : cleanup u = .ok b t) :
    tryFinally x cleanup s = .ok a t := EST.tryFinally_ok_of hx hc

public theorem EIO.tryFinally_error_of {ε α β : Type} {x : EIO ε α} {cleanup : EIO ε β}
    {e : ε} {b : β} {s u t : World} (hx : x s = .error e u) (hc : cleanup u = .ok b t) :
    tryFinally x cleanup s = .error e t := EST.tryFinally_error_of hx hc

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

private theorem Triple.of_BaseIO_lift {ε α : Type} (x : BaseIO α)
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

public theorem OptionT.bind_some {ε α β : Type} {x : OptionT (EIO ε) α} {k : α → OptionT (EIO ε) β}
    {v : β} {s t : World} (ok : (x >>= k).run s = .ok (some v) t) :
    ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := OptionT.bind_some_iff_EST.mp ok

@[grind =] public theorem OptionT.bind_some_iff {ε α β : Type} {x : OptionT (EIO ε) α}
    {k : α → OptionT (EIO ε) β} {v : β} {s t : World} :
    (x >>= k).run s = .ok (some v) t ↔ ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t :=
  OptionT.bind_some_iff_EST

public theorem OptionT.lift_some {ε α : Type} {x : EIO ε α} {a : α} {s t : World}
    (ok : (OptionT.lift x).run s = .ok (some a) t) : x s = .ok a t := OptionT.lift_some_iff_EST.mp ok

@[grind =] public theorem OptionT.lift_some_iff {ε α : Type} {x : EIO ε α} {a : α} {s t : World} :
    (OptionT.lift x).run s = .ok (some a) t ↔ x s = .ok a t := OptionT.lift_some_iff_EST

public theorem OptionT.guard_some {ε : Type} {p : Prop} [Decidable p] {s t : World}
    (ok : (guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t) : p ∧ s = t := OptionT.guard_some_iff_EST.mp ok

@[grind =] public theorem OptionT.guard_some_iff {ε : Type} {p : Prop} [Decidable p] {s t : World} :
    (guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t ↔ p ∧ s = t := OptionT.guard_some_iff_EST

public theorem OptionT.pure_some {ε α : Type} {o : Option α} {a : α} {s t : World}
    (ok : (OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t) : o = some a ∧ s = t := EIO.pure_ok ok

@[grind =] public theorem OptionT.pure_some_iff {ε α : Type} {o : Option α} {a : α} {s t : World} :
    (OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t ↔ o = some a ∧ s = t := EIO.pure_ok_iff

public theorem ExceptT.bind_ok {ε ε' α β : Type} {x : ExceptT ε' (EIO ε) α}
    {k : α → ExceptT ε' (EIO ε) β} {b : β} {s t : World}
    (ok : (x >>= k).run s = .ok (.ok b) t) :
    ∃ a m, x.run s = .ok (.ok a) m ∧ (k a).run m = .ok (.ok b) t := ExceptT.bind_ok_iff_EST.mp ok

@[grind =] public theorem ExceptT.bind_ok_iff {ε ε' α β : Type} {x : ExceptT ε' (EIO ε) α}
    {k : α → ExceptT ε' (EIO ε) β} {b : β} {s t : World} :
    (x >>= k).run s = .ok (.ok b) t ↔ ∃ a m, x.run s = .ok (.ok a) m ∧ (k a).run m = .ok (.ok b) t :=
  ExceptT.bind_ok_iff_EST

@[grind =] public theorem ExceptT.lift_ok_iff {ε ε' α : Type} {x : EIO ε α} {a : α} {s t : World} :
    (ExceptT.lift x : ExceptT ε' (EIO ε) α).run s = .ok (.ok a) t ↔ x s = .ok a t := ExceptT.lift_ok_iff_EST

public theorem ReaderT.bind_ok {ρ ε α β : Type} {x : ReaderT ρ (EIO ε) α}
    {k : α → ReaderT ρ (EIO ε) β} {r : ρ} {b : β} {s t : World}
    (ok : (x >>= k).run r s = .ok b t) : ∃ a m, x.run r s = .ok a m ∧ (k a).run r m = .ok b t := EIO.bind_ok ok

@[grind =] public theorem ReaderT.bind_ok_iff {ρ ε α β : Type} {x : ReaderT ρ (EIO ε) α}
    {k : α → ReaderT ρ (EIO ε) β} {r : ρ} {b : β} {s t : World} :
    (x >>= k).run r s = .ok b t ↔ ∃ a m, x.run r s = .ok a m ∧ (k a).run r m = .ok b t := EIO.bind_ok_iff

@[grind =] public theorem ReaderT.lift_ok_iff {ρ ε α : Type} {x : EIO ε α} {r : ρ} {a : α} {s t : World} :
    (MonadLift.monadLift x : ReaderT ρ (EIO ε) α).run r s = .ok a t ↔ x s = .ok a t := Iff.rfl

public theorem OptionT.run_bind {m : Type → Type} [Monad m] {α β : Type} (x : OptionT m α) (k : α → OptionT m β) :
    (x >>= k).run = (x.run >>= fun | none => pure none | some a => (k a).run) :=
  congrArg (x.run >>= ·) (funext fun | none => rfl | some _ => rfl)

public theorem OptionT.run_pure {m : Type → Type} [Monad m] {α : Type} (a : α) :
    (Pure.pure a : OptionT m α).run = pure (some a) := rfl

public theorem OptionT.run_failure {m : Type → Type} [Monad m] {α : Type} :
    (failure : OptionT m α).run = pure none := rfl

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

public theorem OptionT.readerT_read_bind {ρ α : Type} (r : ρ) (k : ρ → OptionT (ReaderT ρ IO) α) :
    ((MonadReader.read : OptionT (ReaderT ρ IO) ρ) >>= k).run.run r = (k r).run.run r := by
  rw [OptionT.run_bind, ReaderT.run_bind]
  change (((Pure.pure r : IO ρ) >>= fun a => pure (some a)) >>= _) = _; rw [pure_bind, pure_bind]

public theorem OptionT.readerT_mk_some_bind {ρ α β : Type} (r : ρ) (a : α) (k : α → OptionT (ReaderT ρ IO) β) :
    (OptionT.mk (pure (some a)) >>= k).run.run r = (k a).run.run r := by
  rw [OptionT.run_bind, ReaderT.run_bind]
  dsimp only [OptionT.run, ReaderT.run, OptionT.mk, ReaderT.pure]; exact pure_bind (m := IO) (some a) _

public theorem EIO.throw_bind_ok_absurd {ε α β : Type} {e : ε} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (throw e >>= f) s = .ok b t) : False := EST.throw_bind_ok_absurd h

public theorem OptionT.fail_EIO_some_absurd {ε α : Type} {x : α} {s t : World}
    (h : (failure : OptionT (EIO ε) α).run s = .ok (some x) t) : False := OptionT.fail_EST_some_absurd h

public theorem OptionT.lift_throw_EIO_some_absurd {ε α : Type} {e : ε} {x : α} {s t : World}
    (h : (OptionT.lift (throw e : EIO ε α)).run s = .ok (some x) t) : False := OptionT.lift_throw_EST_some_absurd h

public theorem OptionT.ofExcept_IO_some_ok {ε α : Type} [ToString ε] {x : Except ε (Option α)}
    {y : α} {s t : World} (h : OptionT.run (IO.ofExcept x) s = .ok (some y) t) :
    x = .ok (some y) ∧ s = t := IO.ofExcept_ok h

public theorem List.mapM_EIO_ok {ε α β : Type} {f : α → EIO ε β} {xs : List α} {ys : List β}
    {s t : World} (R : α → β → Prop)
    (step : ∀ x y (u v : World), f x u = .ok y v → R x y ∧ u = v)
    (run : xs.mapM f s = .ok ys t) :
    xs.length = ys.length ∧ (∀ i (hx : i < xs.length) (hy : i < ys.length), R xs[i] ys[i]) ∧ s = t :=
  List.mapM_EST_ok R step run

public theorem Array.mapM_EIO_ok {ε α β : Type} {f : α → EIO ε β} {xs : Array α} {ys : Array β}
    {s t : World} (R : α → β → Prop)
    (step : ∀ x y (u v : World), f x u = .ok y v → R x y ∧ u = v)
    (run : xs.mapM f s = .ok ys t) :
    xs.size = ys.size ∧ (∀ i (hx : i < xs.size) (hy : i < ys.size), R xs[i] ys[i]) ∧ s = t :=
  Array.mapM_EST_ok R step run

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

public theorem Spec.mk_ExceptT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {ε α : Type} (x : m (Except ε α)) (post : α → Pred) (eposts : (ε → Pred) × EPosts) :
    Triple (ExceptT.mk x : ExceptT ε m α)
      (wp x (fun r => match r with | .ok a => post a | .error err => eposts.1 err) eposts.2) post eposts := by
  refine Triple.intro ?_
  rw [show (fun r => match r with | .ok a => post a | .error err => eposts.1 err) = pushExcept post eposts.1
    from funext fun r => by cases r <;> rfl]
  simp only [WP.wp, WP.trans, PredTrans.pushExceptT, PredTrans.apply_mk]; exact PartialOrder.rel_refl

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

public theorem List.mapM_EIO_inv {ε α β : Type} {f : α → EIO ε β} {xs : List α} {ys : List β}
    {s t : World} (Inv : List α → List β → World → Prop)
    (hstep : ∀ pref cur suff acc u y v,
      xs = pref ++ cur :: suff → Inv pref acc u → f cur u = .ok y v → Inv (pref ++ [cur]) (acc ++ [y]) v)
    (hinit : Inv [] [] s) (run : xs.mapM f s = .ok ys t) : Inv xs ys t :=
  List.mapM_EST_inv Inv hstep hinit run

public theorem Array.mapIdxM_BaseIO_getElem? {α β : Type} {xs : Array α} {ys : Array β}
    {f : Nat → α → BaseIO β} {s t : World} (done : xs.mapIdxM f s = ⟨ys, t⟩) :
    ys.size = xs.size ∧
      ∀ (index : Nat) y, ys[index]? = some y → ∃ x a b, xs[index]? = some x ∧ f index x a = ⟨y, b⟩ :=
  Array.mapIdxM_ST_getElem? done

public theorem Array.mapM_EIO_getElem? {ε α β : Type} {xs : Array α} {ys : Array β}
    {f : α → EIO ε β} {s t : World} {index : Nat} {y : β}
    (done : xs.mapM f s = .ok ys t) (row : ys[index]? = some y) :
    ∃ x a b, xs[index]? = some x ∧ f x a = .ok y b :=
  Array.mapM_EST_getElem? done row

public theorem Array.forIn_EIO_inv {ε α β : Type} {xs : Array α} {init out : β}
    {step : α → β → EIO ε (ForInStep β)} {s t : World}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ x b u y v, P b → step x b u = .ok y v → P y.value)
    (run : forIn xs init step s = .ok out t) : P out :=
  Array.forIn_EST_inv P hinit hstep run

public theorem of_except_ok {ε α : Type} {x : Except ε α} {a : α} {P : Prop}
    (h : x = .ok a) (ht : Triple x True (fun r => r = a → P) (fun _ => True)) : P := by
  have hwp := ht.le_wp trivial; rw [h] at hwp
  simp only [WP.wp, WP.trans, PredTrans.apply_mk, pushExcept] at hwp; exact hwp trivial

public theorem EIO.toBaseIO_ok {ε α : Type} {act : EIO ε α} {a : α} {s t : World}
    (h1 : (EIO.toBaseIO act s).1 = .ok a) (h2 : (EIO.toBaseIO act s).2 = t) : act s = .ok a t :=
  EIO.toBaseIO_eq_ok.mp (by cases heq : EIO.toBaseIO act s; simp_all)

end Hydra.WP
