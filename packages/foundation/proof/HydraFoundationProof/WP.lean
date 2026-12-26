module

public import HydraFoundationProof.WP.Core
public import HydraFoundationProof.WP.Tactic
import all Init.System.IO
import all Init.System.ST

namespace Hydra.WP

open Lean.Order Std.WP

attribute [scoped instance] Std.Internal.Order.instPartialOrderProp
  Std.Internal.Order.instCompleteLatticeProp Lean.Order.instCCPOOfCompleteLattice

/-- Invert `(discard x : EIO ε Unit) s = .ok () t`. -/
public theorem EIO.discard_ok {ε α : Type} {x : EIO ε α} {s t : World}
    (h : discard x s = .ok () t) : ∃ a, x s = .ok a t := by
  rw [Functor.discard, LawfulFunctor.map_const] at h
  change (Function.const α PUnit.unit <$> x) s = .ok () t at h
  rw [map_eq_pure_bind] at h
  obtain ⟨a, _, hx, hp⟩ := EIO.bind_ok h
  obtain ⟨_, rfl⟩ := EIO.pure_ok hp
  exact ⟨a, hx⟩

/-- Characterization of `discard x` in `EIO` returning `.ok () t`. -/
@[grind =]
public theorem EIO.discard_ok_iff {ε α : Type} {x : EIO ε α} {s t : World} :
    (discard x : EIO ε Unit) s = .ok () t ↔ ∃ a, x s = .ok a t :=
  ⟨EIO.discard_ok, fun ⟨a, hx⟩ => by
    rw [Functor.discard, LawfulFunctor.map_const]
    change (Function.const α PUnit.unit <$> x) s = .ok () t
    rw [map_eq_pure_bind, EIO.bind_of_ok _ hx, EIO.pure_eq]⟩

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

/-- Invert a successful `tryFinally` in `EIO`. -/
public theorem EIO.tryFinally_ok {ε α : Type} {x : EIO ε α} {cleanup : EIO ε Unit}
    {a : α} {s t : World} (h : tryFinally x cleanup s = .ok a t) :
    ∃ u, x s = .ok a u ∧ cleanup u = .ok () t := by
  have hwp := (Spec.tryFinally_EIO x cleanup
    (fun r v => r = a → v = t → ∃ u, x s = .ok a u ∧ cleanup u = .ok () t)
    (fun _ _ => True)).le_wp s ?_
  · rw [EIO.wp_apply_eq, h] at hwp; exact hwp rfl rfl
  · rw [EIO.wp_apply_eq]
    cases hxs : x s with
    | error e u => dsimp only; rw [EIO.wp_apply_eq]; cases cleanup u <;> trivial
    | ok r u =>
      dsimp only; rw [EIO.wp_apply_eq]
      cases hcu : cleanup u with
      | error e v => trivial
      | ok u' v => cases u'; intro hr hv; subst hr hv; exact ⟨u, rfl, hcu⟩

/-- Construct a successful `tryFinally` in `EIO`. -/
public theorem EIO.tryFinally_ok_of {ε α β : Type} {x : EIO ε α} {cleanup : EIO ε β}
    {a : α} {b : β} {s u t : World} (hx : x s = .ok a u) (hc : cleanup u = .ok b t) :
    tryFinally x cleanup s = .ok a t := by
  refine Triple.ok_of (Triple.intro fun w hw => ?_)
  cases hw
  refine (Spec.tryFinally_EIO x cleanup (fun r v => r = a ∧ v = t) (fun _ _ => False)).le_wp s ?_
  rw [EIO.wp_apply_eq, hx]; dsimp only; rw [EIO.wp_apply_eq, hc]; exact ⟨rfl, rfl⟩

/-- Construct a failing `tryFinally` in `EIO` when the main action fails and cleanup succeeds. -/
public theorem EIO.tryFinally_error_of {ε α β : Type} {x : EIO ε α} {cleanup : EIO ε β}
    {e : ε} {b : β} {s u t : World} (hx : x s = .error e u) (hc : cleanup u = .ok b t) :
    tryFinally x cleanup s = .error e t := by
  refine Triple.error_of (Triple.intro fun w hw => ?_)
  cases hw
  refine (Spec.tryFinally_EIO x cleanup (fun _ _ => False) (fun err v => err = e ∧ v = t)).le_wp s ?_
  rw [EIO.wp_apply_eq, hx]; dsimp only; rw [EIO.wp_apply_eq, hc]; exact ⟨rfl, rfl⟩

/-- Unfold `IO.ofExcept`. -/
public theorem IO.ofExcept_eq {ε α : Type} [ToString ε] (e : Except ε α) :
    IO.ofExcept e = match e with
      | .ok a => pure a
      | .error err => throw (IO.userError (toString err)) := by
  unfold IO.ofExcept
  rfl

/-- Evaluate `IO.ofExcept (.ok a)` to `pure a`. -/
public theorem IO.ofExcept_ok_eq {ε α : Type} [ToString ε] (a : α) :
    IO.ofExcept (.ok a : Except ε α) = pure a := by
  rw [IO.ofExcept_eq]

/-- Invert `IO.ofExcept x s = .ok a t`. -/
public theorem IO.ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {a : α} {s t : World}
    (h : IO.ofExcept x s = .ok a t) : x = .ok a ∧ s = t := by
  cases x with
  | ok b =>
    rw [IO.ofExcept_ok_eq] at h
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok h
    exact ⟨rfl, rfl⟩
  | error err =>
    rw [IO.ofExcept_eq] at h
    exact (EIO.throw_ok_absurd h).elim

/-- Characterization of `IO.ofExcept x s = .ok a t`. -/
@[grind =]
public theorem IO.ofExcept_ok_iff {ε α : Type} [ToString ε] {x : Except ε α} {a : α} {s t : World} :
    IO.ofExcept x s = .ok a t ↔ x = .ok a ∧ s = t :=
  ⟨IO.ofExcept_ok, fun ⟨hx, hs⟩ => hx ▸ hs ▸ (by rw [IO.ofExcept_ok_eq, EIO.pure_eq])⟩

/-- Characterization of `IO.ofExcept x s = .error err t`. -/
@[grind =]
public theorem IO.ofExcept_error_iff {ε α : Type} [ToString ε] {x : Except ε α} {err : IO.Error}
    {s t : World} :
    IO.ofExcept x s = .error err t ↔ ∃ e, x = .error e ∧ IO.userError (toString e) = err ∧ s = t := by
  cases x with
  | ok a =>
    rw [IO.ofExcept_ok_eq]
    constructor
    · intro h; exact (EIO.pure_error_absurd h).elim
    · rintro ⟨e, h, _⟩; cases h
  | error e =>
    rw [IO.ofExcept_eq]
    simp [EIO.throw_error_iff]

/-- Unfold `IO.FS.withFile` to opening the handle and passing it to `f`. -/
@[grind =]
public theorem IO.FS.withFile_eq {α : Type} (fn : System.FilePath) (mode : IO.FS.Mode)
    (f : IO.FS.Handle → IO α) :
    IO.FS.withFile fn mode f = (IO.FS.Handle.mk fn mode >>= f) := by
  unfold IO.FS.withFile
  rfl

/-- Characterization of `IO.FS.withFile` returning `.ok a t`. -/
@[grind =]
public theorem IO.FS.withFile_ok_iff {α : Type} {fn : System.FilePath} {mode : IO.FS.Mode}
    {f : IO.FS.Handle → IO α} {a : α} {s t : World} :
    IO.FS.withFile fn mode f s = .ok a t ↔
      ∃ hnd u, IO.FS.Handle.mk fn mode s = .ok hnd u ∧ f hnd u = .ok a t := by
  rw [IO.FS.withFile_eq, EIO.bind_ok_iff]

/-- Characterization of `IO.FS.withFile` returning `.error e t`. -/
@[grind =]
public theorem IO.FS.withFile_error_iff {α : Type} {fn : System.FilePath} {mode : IO.FS.Mode}
    {f : IO.FS.Handle → IO α} {e : IO.Error} {s t : World} :
    IO.FS.withFile fn mode f s = .error e t ↔
      IO.FS.Handle.mk fn mode s = .error e t ∨
        ∃ hnd u, IO.FS.Handle.mk fn mode s = .ok hnd u ∧ f hnd u = .error e t := by
  rw [IO.FS.withFile_eq, EIO.bind_error_iff]

@[spec]
public theorem Spec.withFile {α : Type} (fn : System.FilePath) (mode : IO.FS.Mode)
    (f : IO.FS.Handle → IO α) (post : α → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (IO.FS.withFile fn mode f)
      (wp (IO.FS.Handle.mk fn mode) (fun hnd => wp (f hnd) post eposts) eposts)
      post eposts := by
  rw [IO.FS.withFile_eq]
  exact Spec.bind (IO.FS.Handle.mk fn mode) f

/-- Equivalence between `(r.get : IO α) s = .ok a t` and `(r.get : BaseIO α) s = .mk a t`. -/
@[grind =]
public theorem ST.Ref.get_IO_eq_ok {α : Type} {r : IO.Ref α} {a : α} {s t : World} :
    (r.get : IO α) s = .ok a t ↔ (r.get : BaseIO α) s = .mk a t :=
  BaseIO.toIO_eq_ok

/-- Evaluate `(r.set a : IO Unit)` in terms of `(r.set a : BaseIO Unit).toIO`. -/
public theorem ST.Ref.set_IO_eq {α : Type} (r : IO.Ref α) (a : α) (s : World) :
    (r.set a : IO Unit) s = (r.set a : BaseIO Unit).toIO s := by
  change BaseIO.toEIO (ST.Prim.Ref.set r a) s = _
  rfl

/-- Evaluate `(r.modifyGet f : BaseIO β)` in terms of `get` and `set`. -/
@[grind =]
public theorem ST.Ref.modifyGet_BaseIO_eq {α β : Type} (r : IO.Ref α) (f : α → β × α)
    (s : World) :
    (r.modifyGet f : BaseIO β) s =
      let rd := (r.get : BaseIO α) s
      let res := f rd.val
      let wr := (r.set res.2 : BaseIO Unit) rd.state
      .mk res.1 wr.state := by
  unfold ST.Ref.get ST.Ref.set
  change ST.Prim.Ref.modifyGet r f s =
    let rd := ST.Prim.Ref.get r s
    let res := f rd.val
    let wr := ST.Prim.Ref.set r res.2 rd.state
    .mk res.1 wr.state
  unfold ST.Prim.Ref.modifyGet
  change (ST.bind (ST.Prim.Ref.get r) fun v =>
    let p := f v
    ST.bind (ST.Prim.Ref.set r p.2) fun _ => ST.pure p.1) s = _
  unfold ST.bind ST.pure
  cases hget : (ST.Prim.Ref.get r : BaseIO α) s with
  | mk v u => dsimp only

/-- Evaluate `(r.modifyGet f : IO β)` in terms of `get` and `set`. -/
@[grind =]
public theorem ST.Ref.modifyGet_IO_eq {α β : Type} (r : IO.Ref α) (f : α → β × α) (s : World) :
    (r.modifyGet f : IO β) s =
      let rd := (r.get : BaseIO α) s
      let res := f rd.val
      let wr := (r.set res.2 : BaseIO Unit) rd.state
      .ok res.1 wr.state := by
  change BaseIO.toEIO (r.modifyGet f : BaseIO β) s = _
  rw [BaseIO.toEIO_eq, ST.Ref.modifyGet_BaseIO_eq]

/-- Evaluate `(r.modify f : BaseIO Unit)` in terms of `get` and `set`. -/
@[grind =]
public theorem ST.Ref.modify_BaseIO_eq {α : Type} (r : IO.Ref α) (f : α → α) (s : World) :
    (r.modify f : BaseIO Unit) s =
      let rd := (r.get : BaseIO α) s
      let wr := (r.set (f rd.val) : BaseIO Unit) rd.state
      .mk () wr.state := by
  unfold ST.Ref.get ST.Ref.set
  change ST.Prim.Ref.modify r f s =
    let rd := ST.Prim.Ref.get r s
    let wr := ST.Prim.Ref.set r (f rd.val) rd.state
    .mk () wr.state
  unfold ST.Prim.Ref.modify
  change (ST.bind (ST.Prim.Ref.get r) fun v => ST.Prim.Ref.set r (f v)) s = _
  unfold ST.bind
  cases hget : (ST.Prim.Ref.get r : BaseIO α) s with
  | mk v u => dsimp only

private theorem Triple.of_BaseIO_lift {ε α : Type} (x : BaseIO α)
    {pre : World → Prop} {post : α → World → Prop} {eposts : ε → World → Prop}
    (ht : Triple x pre post estack⟨⟩) :
    Triple (MonadLift.monadLift x : EIO ε α) pre post eposts :=
  Triple.intro fun s h => (Spec.monadLift_BaseIO_EIO (ε := ε) x post eposts).le_wp s (ht.le_wp s h)

@[spec]
public theorem Spec.stRef_get_BaseIO {α : Type} (r : IO.Ref α)
    (post : α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.get : BaseIO α)
      (fun s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a u)
      post eposts :=
  Spec.call_BaseIO (r.get : BaseIO α) post eposts

@[spec]
public theorem Spec.stRef_get_EIO {ε α : Type} (r : IO.Ref α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.get : EIO ε α)
      (fun s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a u)
      post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_get_BaseIO r post estack⟨⟩)

@[spec]
public theorem Spec.stRef_set_BaseIO {α : Type} (r : IO.Ref α) (a : α)
    (post : PUnit → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.set a : BaseIO Unit)
      (fun s => ∀ u, (r.set a : BaseIO Unit) s = .mk () u → post () u)
      post eposts := by
  refine Triple.intro fun s h => ?_
  rw [BaseIO.wp_apply_eq]
  cases hset : (r.set a : BaseIO Unit) s with
  | mk u' u => cases u'; exact h u hset

@[spec]
public theorem Spec.stRef_set_EIO {ε α : Type} (r : IO.Ref α) (a : α)
    (post : PUnit → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.set a : EIO ε Unit)
      (fun s => ∀ u, (r.set a : BaseIO Unit) s = .mk () u → post () u)
      post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_set_BaseIO r a post estack⟨⟩)

@[spec]
public theorem Spec.stRef_modifyGet_BaseIO {α β : Type} (r : IO.Ref α) (f : α → β × α)
    (post : β → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.modifyGet f : BaseIO β)
      (fun s =>
        let rd := (r.get : BaseIO α) s
        let res := f rd.val
        let wr := (r.set res.2 : BaseIO Unit) rd.state
        post res.1 wr.state)
      post eposts := by
  refine Triple.intro fun s h => ?_
  rw [BaseIO.wp_apply_eq, ST.Ref.modifyGet_BaseIO_eq]
  exact h

@[spec]
public theorem Spec.stRef_modifyGet_EIO {ε α β : Type} (r : IO.Ref α) (f : α → β × α)
    (post : β → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.modifyGet f : EIO ε β)
      (fun s =>
        let rd := (r.get : BaseIO α) s
        let res := f rd.val
        let wr := (r.set res.2 : BaseIO Unit) rd.state
        post res.1 wr.state)
      post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_modifyGet_BaseIO r f post estack⟨⟩)

@[spec]
public theorem Spec.stRef_modify_BaseIO {α : Type} (r : IO.Ref α) (f : α → α)
    (post : PUnit → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.modify f : BaseIO Unit)
      (fun s =>
        let rd := (r.get : BaseIO α) s
        let wr := (r.set (f rd.val) : BaseIO Unit) rd.state
        post () wr.state)
      post eposts := by
  refine Triple.intro fun s h => ?_
  rw [BaseIO.wp_apply_eq, ST.Ref.modify_BaseIO_eq]
  exact h

@[spec]
public theorem Spec.stRef_modify_EIO {ε α : Type} (r : IO.Ref α) (f : α → α)
    (post : PUnit → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.modify f : EIO ε Unit)
      (fun s =>
        let rd := (r.get : BaseIO α) s
        let wr := (r.set (f rd.val) : BaseIO Unit) rd.state
        post () wr.state)
      post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_modify_BaseIO r f post estack⟨⟩)

@[spec]
public theorem Spec.io_mkRef_BaseIO {α : Type} (a : α)
    (post : IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (IO.mkRef a : BaseIO (IO.Ref α))
      (fun s => ∀ r u, (IO.mkRef a : BaseIO (IO.Ref α)) s = .mk r u → post r u)
      post eposts :=
  Spec.call_BaseIO (IO.mkRef a : BaseIO (IO.Ref α)) post eposts

@[spec]
public theorem Spec.io_mkRef_EIO {ε α : Type} (a : α)
    (post : IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (IO.mkRef a : EIO ε (IO.Ref α))
      (fun s => ∀ r u, (IO.mkRef a : BaseIO (IO.Ref α)) s = .mk r u → post r u)
      post eposts :=
  Triple.of_BaseIO_lift _ (Spec.io_mkRef_BaseIO a post estack⟨⟩)

/-- Invert a successful `OptionT (EIO ε)` bind returning `some v`. -/
public theorem OptionT.bind_some {ε α β : Type} {x : OptionT (EIO ε) α} {k : α → OptionT (EIO ε) β}
    {v : β} {s t : World} (ok : (x >>= k).run s = .ok (some v) t) :
    ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  obtain ⟨res, m, hx, hk⟩ := EIO.bind_ok ok
  cases res with
  | none => cases (EIO.pure_ok hk).1
  | some a => exact ⟨a, m, hx, hk⟩

/-- Characterization of `(x >>= k).run s = .ok (some v) t` in `OptionT (EIO ε)`. -/
@[grind =]
public theorem OptionT.bind_some_iff {ε α β : Type} {x : OptionT (EIO ε) α}
    {k : α → OptionT (EIO ε) β} {v : β} {s t : World} :
    (x >>= k).run s = .ok (some v) t ↔
      ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  constructor
  · exact OptionT.bind_some
  · rintro ⟨a, m, hx, hk⟩
    change (x.run >>= fun | some a => (k a).run | none => pure none) s = .ok (some v) t
    rw [EIO.bind_of_ok _ hx]
    exact hk

/-- Invert `(OptionT.lift x).run s = .ok (some a) t` in `EIO ε`. -/
public theorem OptionT.lift_some {ε α : Type} {x : EIO ε α} {a : α} {s t : World}
    (ok : (OptionT.lift x).run s = .ok (some a) t) : x s = .ok a t := by
  obtain ⟨val, _, hx, hp⟩ := EIO.bind_ok ok
  obtain ⟨hsome, rfl⟩ := EIO.pure_ok hp
  cases hsome
  exact hx

/-- Characterization of `(OptionT.lift x).run s = .ok (some a) t` in `EIO ε`. -/
@[grind =]
public theorem OptionT.lift_some_iff {ε α : Type} {x : EIO ε α} {a : α} {s t : World} :
    (OptionT.lift x).run s = .ok (some a) t ↔ x s = .ok a t := by
  constructor
  · exact OptionT.lift_some
  · intro hx
    change (x >>= fun a => pure (some a)) s = .ok (some a) t
    rw [EIO.bind_of_ok _ hx, EIO.pure_eq]

/-- Invert `(guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t`. -/
public theorem OptionT.guard_some {ε : Type} {p : Prop} [Decidable p] {s t : World}
    (ok : (guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t) : p ∧ s = t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run] at ok
    exact ⟨hp, (EIO.pure_ok ok).2⟩
  · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run] at ok
    cases (EIO.pure_ok ok).1

/-- Characterization of `(guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t`. -/
@[grind =]
public theorem OptionT.guard_some_iff {ε : Type} {p : Prop} [Decidable p] {s t : World} :
    (guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t ↔ p ∧ s = t := by
  constructor
  · exact OptionT.guard_some
  · rintro ⟨hp, rfl⟩
    simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run]
    exact EIO.pure_eq (some ()) _

/-- Invert `(OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t`. -/
public theorem OptionT.pure_some {ε α : Type} {o : Option α} {a : α} {s t : World}
    (ok : (OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t) :
    o = some a ∧ s = t :=
  EIO.pure_ok ok

/-- Characterization of `(OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t`. -/
@[grind =]
public theorem OptionT.pure_some_iff {ε α : Type} {o : Option α} {a : α} {s t : World} :
    (OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t ↔ o = some a ∧ s = t :=
  EIO.pure_ok_iff

/-- Invert a successful `ExceptT ε' (EIO ε)` bind returning `.ok (.ok b) t`. -/
public theorem ExceptT.bind_ok {ε ε' α β : Type} {x : ExceptT ε' (EIO ε) α}
    {k : α → ExceptT ε' (EIO ε) β} {b : β} {s t : World}
    (ok : (x >>= k).run s = .ok (.ok b) t) :
    ∃ a m, x.run s = .ok (.ok a) m ∧ (k a).run m = .ok (.ok b) t := by
  obtain ⟨res, m, hx, hk⟩ := EIO.bind_ok ok
  cases res with
  | error => cases (EIO.pure_ok hk).1
  | ok a => exact ⟨a, m, hx, hk⟩

/-- Characterization of `(x >>= k).run s = .ok (.ok b) t` in `ExceptT ε' (EIO ε)`. -/
@[grind =]
public theorem ExceptT.bind_ok_iff {ε ε' α β : Type} {x : ExceptT ε' (EIO ε) α}
    {k : α → ExceptT ε' (EIO ε) β} {b : β} {s t : World} :
    (x >>= k).run s = .ok (.ok b) t ↔
      ∃ a m, x.run s = .ok (.ok a) m ∧ (k a).run m = .ok (.ok b) t := by
  constructor
  · exact ExceptT.bind_ok
  · rintro ⟨a, m, hx, hk⟩
    change (x.run >>= fun | Except.ok a => (k a).run | Except.error e => pure (.error e)) s = .ok (.ok b) t
    rw [EIO.bind_of_ok _ hx]
    exact hk

/-- Characterization of `(ExceptT.lift x).run s = .ok (.ok a) t` in `EIO ε`. -/
@[grind =]
public theorem ExceptT.lift_ok_iff {ε ε' α : Type} {x : EIO ε α} {a : α} {s t : World} :
    (ExceptT.lift x : ExceptT ε' (EIO ε) α).run s = .ok (.ok a) t ↔ x s = .ok a t := by
  constructor
  · intro ok
    obtain ⟨val, _, hx, hp⟩ := EIO.bind_ok ok
    obtain ⟨hok, rfl⟩ := EIO.pure_ok hp
    cases hok
    exact hx
  · intro hx
    change (x >>= fun a => pure (Except.ok a)) s = EST.Out.ok (Except.ok a) t
    rw [EIO.bind_of_ok _ hx, EIO.pure_eq]

/-- Invert a successful `ReaderT ρ (EIO ε)` bind returning `.ok b t`. -/
public theorem ReaderT.bind_ok {ρ ε α β : Type} {x : ReaderT ρ (EIO ε) α}
    {k : α → ReaderT ρ (EIO ε) β} {r : ρ} {b : β} {s t : World}
    (ok : (x >>= k).run r s = .ok b t) :
    ∃ a m, x.run r s = .ok a m ∧ (k a).run r m = .ok b t :=
  EIO.bind_ok ok

/-- Characterization of `(x >>= k).run r s = .ok b t` in `ReaderT ρ (EIO ε)`. -/
@[grind =]
public theorem ReaderT.bind_ok_iff {ρ ε α β : Type} {x : ReaderT ρ (EIO ε) α}
    {k : α → ReaderT ρ (EIO ε) β} {r : ρ} {b : β} {s t : World} :
    (x >>= k).run r s = .ok b t ↔ ∃ a m, x.run r s = .ok a m ∧ (k a).run r m = .ok b t :=
  EIO.bind_ok_iff

/-- Characterization of `(MonadLift.monadLift x : ReaderT ρ (EIO ε) α).run r s = .ok a t`. -/
@[grind =]
public theorem ReaderT.lift_ok_iff {ρ ε α : Type} {x : EIO ε α} {r : ρ} {a : α} {s t : World} :
    (MonadLift.monadLift x : ReaderT ρ (EIO ε) α).run r s = .ok a t ↔ x s = .ok a t :=
  Iff.rfl

/-- Unfold `(x >>= k).run` in `OptionT m`. -/
public theorem OptionT.run_bind {m : Type → Type} [Monad m] {α β : Type}
    (x : OptionT m α) (k : α → OptionT m β) :
    (x >>= k).run = (x.run >>= fun | none => pure none | some a => (k a).run) :=
  congrArg (x.run >>= ·) (funext fun | none => rfl | some _ => rfl)

/-- Unfold `(pure a : OptionT m α).run`. -/
public theorem OptionT.run_pure {m : Type → Type} [Monad m] {α : Type} (a : α) :
    (Pure.pure a : OptionT m α).run = pure (some a) := rfl

/-- Unfold `(failure : OptionT m α).run`. -/
public theorem OptionT.run_failure {m : Type → Type} [Monad m] {α : Type} :
    (failure : OptionT m α).run = pure none := rfl

/-- Unfold `(liftM x : OptionT (ReaderT ρ IO) α).run.run r`. -/
public theorem OptionT.readerT_monadLift_io_run {ρ α : Type} (x : IO α) (r : ρ) :
    (liftM x : OptionT (ReaderT ρ IO) α).run.run r = (x >>= fun a => pure (some a)) := rfl

/-- Unfold `(x >>= k).run r` in `ReaderT ρ m`. -/
public theorem ReaderT.run_bind {ρ : Type} {m : Type → Type} [Monad m] {α β : Type}
    (x : ReaderT ρ m α) (k : α → ReaderT ρ m β) (r : ρ) :
    (x >>= k).run r = (x.run r >>= fun a => (k a).run r) := rfl

/-- Unfold `(pure a : ReaderT ρ m α).run r`. -/
public theorem ReaderT.run_pure {ρ : Type} {m : Type → Type} [Monad m] {α : Type}
    (a : α) (r : ρ) : (Pure.pure a : ReaderT ρ m α).run r = pure a := rfl

/-- Unfold `(throw e : ReaderT ρ m α).run r`. -/
public theorem ReaderT.run_throw {ρ ε : Type} {m : Type → Type} [Monad m] [MonadExceptOf ε m]
    {α : Type} (e : ε) (r : ρ) : (throw e : ReaderT ρ m α).run r = throw e := rfl

/-- Unfold `(MonadReader.read >>= k).run r` in `ReaderT ρ m`. -/
public theorem ReaderT.run_read_bind {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} (r : ρ) (k : ρ → ReaderT ρ m α) :
    (MonadReader.read >>= k).run r = (k r).run r :=
  pure_bind (m := m) r (fun env => (k env).run r)

/-- Unfold `(x >>= k).run` in `ExceptT ε m`. -/
public theorem ExceptT.run_bind {ε : Type} {m : Type → Type} [Monad m] {α β : Type}
    (x : ExceptT ε m α) (k : α → ExceptT ε m β) :
    (x >>= k).run = (x.run >>= fun | .error e => pure (.error e) | .ok a => (k a).run) :=
  congrArg (x.run >>= ·) (funext fun | .error _ => rfl | .ok _ => rfl)

/-- Unfold `(pure a : ExceptT ε m α).run`. -/
public theorem ExceptT.run_pure {ε : Type} {m : Type → Type} [Monad m] {α : Type}
    (a : α) : (Pure.pure a : ExceptT ε m α).run = pure (.ok a) := rfl

/-- Unfold `(throw e : ExceptT ε m α).run`. -/
public theorem ExceptT.run_throw {ε : Type} {m : Type → Type} [Monad m] {α : Type}
    (e : ε) : (throw e : ExceptT ε m α).run = pure (.error e) := rfl

/-- `ReaderT ρ (ExceptT ε IO)` throwing on the left of `>>=` yields an error. -/
public theorem ReaderT.exceptT_throw_bind_error {ρ ε α β : Type} {r : ρ} {e : ε}
    {k : α → ReaderT ρ (ExceptT ε IO) β} {s t : World} {out : Except ε β}
    (h : ((throw e >>= k).run r).run s = .ok out t) : ∃ err, out = .error err := by
  rw [ReaderT.run_bind, ReaderT.run_throw, ExceptT.run_bind, ExceptT.run_throw, pure_bind] at h
  dsimp only at h
  obtain ⟨he, _⟩ := EIO.pure_ok h
  exact ⟨e, he.symm⟩

/-- Unfold `MonadReader.read >>= k` in `OptionT (ReaderT ρ IO)`. -/
public theorem OptionT.readerT_read_bind {ρ α : Type}
    (r : ρ) (k : ρ → OptionT (ReaderT ρ IO) α) :
    ((MonadReader.read : OptionT (ReaderT ρ IO) ρ) >>= k).run.run r = (k r).run.run r := by
  rw [OptionT.run_bind, ReaderT.run_bind]
  change (((Pure.pure r : IO ρ) >>= fun a => pure (some a)) >>= _) = _
  rw [pure_bind, pure_bind]

/-- Unfold `OptionT.mk (pure (some a)) >>= k` in `OptionT (ReaderT ρ IO)`. -/
public theorem OptionT.readerT_mk_some_bind {ρ α β : Type}
    (r : ρ) (a : α) (k : α → OptionT (ReaderT ρ IO) β) :
    (OptionT.mk (pure (some a)) >>= k).run.run r = (k a).run.run r := by
  rw [OptionT.run_bind, ReaderT.run_bind]
  dsimp only [OptionT.run, ReaderT.run, OptionT.mk, ReaderT.pure]
  exact pure_bind (m := IO) (some a) _

/-- Binding after `throw` in `EIO` cannot return `.ok`. -/
public theorem EIO.throw_bind_ok_absurd {ε α β : Type} {e : ε} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (throw e >>= f) s = .ok b t) : False := by
  obtain ⟨_, _, ht, _⟩ := EIO.bind_ok h
  exact EIO.throw_ok_absurd ht

/-- `failure` in `OptionT (EIO ε)` cannot return `some`. -/
public theorem OptionT.fail_EIO_some_absurd {ε α : Type} {x : α} {s t : World}
    (h : (failure : OptionT (EIO ε) α).run s = .ok (some x) t) : False := by
  cases (EIO.pure_ok (h := h)).1

/-- Lifting a `throw` into `OptionT (EIO ε)` cannot return `some`. -/
public theorem OptionT.lift_throw_EIO_some_absurd {ε α : Type} {e : ε} {x : α} {s t : World}
    (h : (OptionT.lift (throw e : EIO ε α)).run s = .ok (some x) t) : False := by
  obtain ⟨_, _, ht, _⟩ := EIO.bind_ok h
  exact EIO.throw_ok_absurd ht

/-- Invert `OptionT.run (IO.ofExcept x) s = .ok (some y) t`. -/
public theorem OptionT.ofExcept_IO_some_ok {ε α : Type} [ToString ε] {x : Except ε (Option α)}
    {y : α} {s t : World} (h : OptionT.run (IO.ofExcept x) s = .ok (some y) t) :
    x = .ok (some y) ∧ s = t :=
  IO.ofExcept_ok h

/-- Relate `List.mapM` over `EIO` when each step relates its input/output and preserves `World`. -/
public theorem List.mapM_EIO_ok {ε α β : Type} {f : α → EIO ε β} {xs : List α} {ys : List β}
    {s t : World} (R : α → β → Prop)
    (step : ∀ x y (u v : World), f x u = .ok y v → R x y ∧ u = v)
    (run : xs.mapM f s = .ok ys t) :
    xs.length = ys.length ∧ (∀ i (hx : i < xs.length) (hy : i < ys.length), R xs[i] ys[i]) ∧ s = t := by
  induction xs generalizing s ys with
  | nil =>
    rw [List.mapM_nil] at run
    obtain ⟨hm, rfl⟩ := EIO.pure_ok run
    cases hm
    exact ⟨rfl, fun i hx => absurd hx (by simp), rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨y, u, first, rest⟩ := EIO.bind_ok run
    obtain ⟨ys', v, tail, done⟩ := EIO.bind_ok rest
    obtain ⟨hd, rfl⟩ := EIO.pure_ok done
    cases hd
    obtain ⟨h, rfl⟩ := step _ _ _ _ first
    obtain ⟨hlen, hi, rfl⟩ := ih tail
    refine ⟨by simp [hlen], fun i hx hy => ?_, rfl⟩
    cases i with
    | zero => exact h
    | succ j => exact hi j (by simpa using hx) (by simpa using hy)

/-- Relate `Array.mapM` over `EIO` when each step relates its input/output and preserves `World`. -/
public theorem Array.mapM_EIO_ok {ε α β : Type} {f : α → EIO ε β} {xs : Array α} {ys : Array β}
    {s t : World} (R : α → β → Prop)
    (step : ∀ x y (u v : World), f x u = .ok y v → R x y ∧ u = v)
    (run : xs.mapM f s = .ok ys t) :
    xs.size = ys.size ∧ (∀ i (hx : i < xs.size) (hy : i < ys.size), R xs[i] ys[i]) ∧ s = t := by
  have mapped : xs.toList.mapM f s = .ok ys.toList t := by
    rw [← Array.toList_mapM, ← bind_pure_comp]
    exact EIO.bind_ok_iff.mpr ⟨ys, t, run, EIO.pure_eq _ _⟩
  exact List.mapM_EIO_ok R step mapped

/-- WP spec for lifting an `Except` value into `ExceptT ε (EIO ε')`. -/
@[spec]
public theorem Spec.ofExcept_ExceptT {ε ε' α : Type} (e : Except ε α)
    (post : α → World → Prop)
    (eposts : (ε → World → Prop) × (ε' → World → Prop)) :
    Triple (MonadExcept.ofExcept e : ExceptT ε (EIO ε') α)
      (fun s => (∀ a, e = .ok a → post a s) ∧ (∀ err, e = .error err → eposts.1 err s))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => (Spec.call_ExceptT _ post eposts).le_wp s ?_
  cases e with
  | ok a =>
    exact ⟨fun _ _ h => by
      change (pure (Except.ok a) : EIO ε' (Except ε α)) s = _ at h
      simp only [EIO.pure_ok_iff, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hok a rfl,
    fun _ _ h => by
      change (pure (Except.ok a) : EIO ε' (Except ε α)) s = _ at h
      simp [EIO.pure_ok_iff] at h,
    fun _ _ h => (EIO.pure_error_absurd h).elim⟩
  | error err =>
    exact ⟨fun _ _ h => by
      change (pure (Except.error err) : EIO ε' (Except ε α)) s = _ at h
      simp [EIO.pure_ok_iff] at h,
    fun _ _ h => by
      change (pure (Except.error err) : EIO ε' (Except ε α)) s = _ at h
      simp only [EIO.pure_ok_iff, Except.error.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact herr err rfl,
    fun _ _ h => (EIO.pure_error_absurd h).elim⟩

/-- Backward outcome inversion for an `ExceptT` action returning `.ok a t`
for any `Except` outcome `a`. -/
public theorem Triple.of_ExceptT_run {ε ε' α : Type} {x : ExceptT ε (EIO ε') α}
    {a : Except ε α} {s t : World} {P : Prop}
    (h : x.run s = .ok a t)
    (ht : Triple x (fun u => u = s)
      (fun r u => .ok r = a → u = t → P)
      (fun err u => .error err = a → u = t → P, fun _ _ => True)) :
    P := by
  have hwp := (Spec.run_ExceptT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp
  cases a <;> exact hwp rfl rfl

/-- Generic WP spec for lifting an `Except` value into `ExceptT ε m`. -/
@[spec low]
public theorem Spec.ofExcept_ExceptT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {ε α : Type} (e : Except ε α)
    (post : α → Pred) (eposts : (ε → Pred) × EPosts) :
    Triple (MonadExcept.ofExcept e : ExceptT ε m α)
      (match e with | .ok a => post a | .error err => eposts.1 err)
      post eposts := by
  cases e with
  | ok a => exact Triple.pure a PartialOrder.rel_refl
  | error err => exact Spec.throw_ExceptT err post eposts

/-- Generic WP spec for `ExceptT.mk` over any `WPMonad`. -/
public theorem Spec.mk_ExceptT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {ε α : Type} (x : m (Except ε α))
    (post : α → Pred) (eposts : (ε → Pred) × EPosts) :
    Triple (ExceptT.mk x : ExceptT ε m α)
      (wp x (fun r => match r with | .ok a => post a | .error err => eposts.1 err) eposts.2)
      post eposts := by
  refine Triple.intro ?_
  have heq : (fun r => match r with | .ok a => post a | .error err => eposts.1 err) =
      pushExcept post eposts.1 := funext fun r => by cases r <;> rfl
  rw [heq]
  simp only [WP.wp, WP.trans, PredTrans.pushExceptT, PredTrans.apply_mk]
  exact PartialOrder.rel_refl

/-- Generic WP spec for `OptionT.mk` over any `WPMonad`. -/
@[spec low]
public theorem Spec.mk_OptionT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {α : Type} (x : m (Option α))
    (post : α → Pred) (eposts : (Unit → Pred) × EPosts) :
    Triple (OptionT.mk x : OptionT m α)
      (wp x (fun r => match r with | some a => post a | none => eposts.1 ()) eposts.2)
      post eposts := by
  refine Triple.intro ?_
  have heq : (fun r => match r with | some a => post a | none => eposts.1 ()) =
      pushOption post eposts.1 := funext fun r => by cases r <;> rfl
  rw [heq]
  simp only [WP.wp, WP.trans, PredTrans.pushOptionT, PredTrans.apply_mk]
  exact PartialOrder.rel_refl

/-- Generic WP spec for `OptionT.fail` / `failure` over any `WPMonad`. -/
@[spec]
public theorem Spec.failure_OptionT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {α : Type} (post : α → Pred) (eposts : (Unit → Pred) × EPosts) :
    Triple (failure : OptionT m α) (eposts.1 ()) post eposts :=
  Spec.throw_OptionT.{0, 0, 0} PUnit.unit post eposts

/-- Generic WP spec for `guard` in `OptionT m` over any `WPMonad`. -/
public theorem Spec.guard_OptionT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {p : Prop} [Decidable p]
    (post : Unit → Pred) (eposts : (Unit → Pred) × EPosts) :
    Triple (guard p : OptionT m Unit)
      (if p then post () else eposts.1 ())
      post eposts := by
  by_cases h : p
  · simp only [guard, h, ↓reduceIte]
    exact Triple.pure () PartialOrder.rel_refl
  · simp only [guard, h, ↓reduceIte]
    exact Spec.failure_OptionT_WP post eposts

/-- Generic WP spec for `ReaderT.mk` over any `WPMonad`. -/
@[spec low]
public theorem Spec.mk_ReaderT_WP {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {ρ α : Type} (f : ρ → m α)
    (post : α → ρ → Pred) (eposts : EPosts) :
    Triple (ReaderT.mk f : ReaderT ρ m α)
      (fun r => wp (f r) (fun a => post a r) eposts)
      post eposts := by
  refine Triple.intro fun r => ?_
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]
  exact PartialOrder.rel_refl

/-- Stateful invariant induction for `List.mapM` over `EIO`, derived from `Spec.list_mapM`. -/
public theorem List.mapM_EIO_inv {ε α β : Type} {f : α → EIO ε β} {xs : List α} {ys : List β}
    {s t : World} (Inv : List α → List β → World → Prop)
    (hstep : ∀ pref cur suff acc u y v,
      xs = pref ++ cur :: suff →
      Inv pref acc u →
      f cur u = .ok y v →
      Inv (pref ++ [cur]) (acc ++ [y]) v)
    (hinit : Inv [] [] s)
    (run : xs.mapM f s = .ok ys t) :
    Inv xs ys t := by
  have ht : Triple (xs.mapM f)
      (fun u => Inv [] [] u)
      (fun out u => Inv xs out u)
      (fun _ _ => True) := by
    refine Spec.list_mapM (fun pref _ acc u => Inv pref acc u) ?_
    intro pref cur suff hxs acc
    refine Triple.intro fun u hinv => ?_
    rw [EIO.wp_apply_eq]
    cases hf : f cur u with
    | ok y v => exact hstep pref cur suff acc u y v hxs hinv hf
    | error _ _ => trivial
  have hwp := ht.le_wp s hinit
  rw [EIO.wp_apply_eq, run] at hwp
  exact hwp

/-- Elementwise inversion for `Array.mapIdxM` over `BaseIO`. -/
public theorem Array.mapIdxM_BaseIO_getElem? {α β : Type} {xs : Array α} {ys : Array β}
    {f : Nat → α → BaseIO β} {s t : World}
    (done : xs.mapIdxM f s = ⟨ys, t⟩) :
    ys.size = xs.size ∧
      ∀ (index : Nat) y, ys[index]? = some y → ∃ x a b, xs[index]? = some x ∧ f index x a = ⟨y, b⟩ := by
  have loop (n j : Nat) (h : n + j = xs.size) (acc : Array β) (len : acc.size = j) (u : World)
      (out : Array.mapFinIdxM.map xs (fun i x _ => f i x) n j h acc u = ⟨ys, t⟩) :
      ys.size = xs.size ∧ ∀ (index : Nat) y, ys[index]? = some y →
        acc[index]? = some y ∨ ∃ x a b, xs[index]? = some x ∧ f index x a = ⟨y, b⟩ := by
    induction n generalizing j acc u with
    | zero =>
      rw [Array.mapFinIdxM.map.eq_1, BaseIO.pure_eq] at out
      cases out
      exact ⟨by omega, fun _ _ => .inl⟩
    | succ n ih =>
      rw [Array.mapFinIdxM.map.eq_2, BaseIO.bind_eq] at out
      obtain ⟨size, entries⟩ := ih (j + 1) (by omega)
        (acc.push (f j xs[j] u).val) (by simp [len]) (f j xs[j] u).state out
      refine ⟨size, fun index y row => (entries index y row).elim (fun first => ?_) .inr⟩
      rw [Array.getElem?_push, len] at first
      split at first
      · cases first
        subst index
        exact .inr ⟨_, u, _, Array.getElem?_eq_getElem (by omega), rfl⟩
      · exact .inl first
  exact ⟨(loop xs.size 0 rfl _ rfl s done).1,
    fun i y row => ((loop xs.size 0 rfl _ rfl s done).2 i y row).resolve_left (by simp)⟩

/-- Elementwise inversion for `Array.mapM` over `EIO`, proved via `List.mapM_EIO_inv`. -/
public theorem Array.mapM_EIO_getElem? {ε α β : Type} {xs : Array α} {ys : Array β}
    {f : α → EIO ε β} {s t : World} {index : Nat} {y : β}
    (done : xs.mapM f s = .ok ys t) (row : ys[index]? = some y) :
    ∃ x a b, xs[index]? = some x ∧ f x a = .ok y b := by
  have mapped : xs.toList.mapM f s = .ok ys.toList t := by
    rw [← Array.toList_mapM, ← bind_pure_comp]
    exact EIO.bind_ok_iff.mpr ⟨ys, t, done, EIO.pure_eq _ _⟩
  have inv := List.mapM_EIO_inv (f := f) (xs := xs.toList) (ys := ys.toList)
    (fun (pref : List α) (acc : List β) (_ : World) =>
      acc.length = pref.length ∧
      ∀ (i : Nat) (y' : β), acc[i]? = some y' → ∃ x a b, pref[i]? = some x ∧ f x a = .ok y' b)
    (fun pref cur suff acc u y' v _ ⟨hlen, hacc⟩ hf => by
      refine ⟨by simp [hlen], fun i z hz => ?_⟩
      rw [List.getElem?_append] at hz
      split at hz
      · obtain ⟨x, a, b, hx, hfx⟩ := hacc i z hz
        have hlt : i < pref.length := by
          cases Nat.lt_or_ge i pref.length with
          | inl h => exact h
          | inr hge => simp [List.getElem?_eq_none hge] at hx
        exact ⟨x, a, b, by rw [List.getElem?_append_left hlt]; exact hx, hfx⟩
      · rename_i hge
        have hle : i - acc.length < 1 := by
          cases Nat.lt_or_ge (i - acc.length) 1 with
          | inl h => exact h
          | inr hgt =>
            have hge' : [y'].length ≤ i - acc.length := by simpa using hgt
            simp [List.getElem?_eq_none hge'] at hz
        have hidx : i = pref.length := by omega
        subst hidx
        simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hz
        subst hz
        exact ⟨cur, u, v, by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, hf⟩)
    ⟨rfl, fun _ _ h => by simp at h⟩
    mapped
  have rowL : ys.toList[index]? = some y := by simpa using row
  obtain ⟨x, a, b, hx, hfx⟩ := inv.2 index y rowL
  exact ⟨x, a, b, by simpa using hx, hfx⟩

/-- Loop invariant for `forIn` over an `Array` in `EIO`, preserving `P` across
both `ForInStep.yield` and early `ForInStep.done` exits. -/
public theorem Array.forIn_EIO_inv {ε α β : Type} {xs : Array α} {init out : β}
    {step : α → β → EIO ε (ForInStep β)} {s t : World}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ x b u y v, P b → step x b u = .ok y v → P y.value)
    (run : forIn xs init step s = .ok out t) : P out := by
  have inv : ∀ (l : List α) (b : β) (u : World), P b → forIn l b step u = .ok out t → P out := by
    intro l
    induction l with
    | nil =>
      intro b u hb ok
      rw [List.forIn_nil] at ok
      exact (EIO.pure_ok ok).1 ▸ hb
    | cons x l ih =>
      intro b u hb ok
      rw [List.forIn_cons] at ok
      obtain ⟨y, v, first, rest⟩ := EIO.bind_ok ok
      cases y with
      | done b' => exact (EIO.pure_ok rest).1 ▸ hstep x b u (.done b') v hb first
      | yield b' => exact ih b' v (hstep x b u (.yield b') v hb first) rest
  rw [← Array.forIn_toList] at run
  exact inv xs.toList init s hinit run

/-- Extract a postcondition on a known `Except.ok a` outcome from a Hoare triple. -/
public theorem of_except_ok {ε α : Type} {x : Except ε α} {a : α} {P : Prop}
    (h : x = .ok a) (ht : Triple x True (fun r => r = a → P) (fun _ => True)) : P := by
  have hwp := ht.le_wp trivial
  rw [h] at hwp
  simp only [WP.wp, WP.trans, PredTrans.apply_mk, pushExcept] at hwp
  exact hwp trivial

/-- Recover `act s = .ok a t` from projections of `EIO.toBaseIO act s`. -/
public theorem EIO.toBaseIO_ok {ε α : Type} {act : EIO ε α} {a : α} {s t : World}
    (h1 : (EIO.toBaseIO act s).1 = .ok a) (h2 : (EIO.toBaseIO act s).2 = t) :
    act s = .ok a t :=
  EIO.toBaseIO_eq_ok.mp (by cases heq : EIO.toBaseIO act s; simp_all)

end Hydra.WP
