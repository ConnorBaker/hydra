module

public import Cslib.Languages.StatefulProcesses.Network

/-! Facts about individual steps of a synchronous endpoint network.
They apply independently of the source choreography and its projection. -/

namespace Hydra.Protocol.EndpointSteps

open Cslib Cslib.StatefulProcesses

/-- A local signature where every variable name stores values of the same type `Val`. -/
public abbrev uniformLocalSig (Var Val : Type) [DecidableEq Var] : Mech.LocalSig.{0, 0} :=
  ⟨Var, fun _ => Val⟩

/-- A network signature assigning the same uniform local signature to every participant. -/
public abbrev uniformSig (Pid Var Val : Type) [DecidableEq Var] : Mech.Sig.{0, 0, 0} Pid :=
  fun _ => uniformLocalSig Var Val

/-- A variable in a uniform local signature. -/
public abbrev uniformVar {Var Val : Type} [DecidableEq Var] (x : Var) :
    (uniformLocalSig Var Val).Var Val :=
  ⟨x, rfl⟩

variable {Pid : Type _} {S : Mech.Sig Pid} {SelLabel ProcName : Type _}
  {s t : Cfg Pid S SelLabel ProcName}

/-- The endpoint programs and their stores determine the configuration. -/
public theorem cfg_eq (net : s.net = t.net) (store : s.store = t.store) : s = t := by
  cases s; cases t; cases net; cases store; rfl

/-- A literal value expression evaluates only to itself. -/
@[simp] public theorem eval_val_iff {L : Mech.LocalSig} (σ : L.Store) {α} (x v : α) :
    Mech.LocalSig.Expr.Eval σ (.val x) v ↔ v = x := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .val _

/-- A variable expression evaluates to the value stored at its name. -/
@[simp] public theorem eval_var_iff {L : Mech.LocalSig} (σ : L.Store) {α} (x : L.Var α) (v : α) :
    Mech.LocalSig.Expr.Eval σ (.var x) v ↔ v = σ[x] :=
  Mech.LocalSig.Expr.Eval.var_iff σ x v

private def isPairEval {L : Mech.LocalSig} (σ : L.Store) : {γ : _} → L.Expr γ → γ → Prop
  | _, .pair l r => fun p => l.Eval σ p.1 ∧ r.Eval σ p.2
  | _, _ => fun _ => True

/-- A pair expression evaluates componentwise. -/
@[simp] public theorem eval_pair_iff {L : Mech.LocalSig} (σ : L.Store) {α β}
    (left : L.Expr α) (right : L.Expr β) (p : α × β) :
    Mech.LocalSig.Expr.Eval σ (.pair left right) p ↔ left.Eval σ p.1 ∧ right.Eval σ p.2 := by
  constructor
  · intro h
    exact @Mech.LocalSig.Expr.Eval.rec L σ (fun {γ} e v _ => @isPairEval L σ γ e v)
      (fun _ => trivial) (fun _ => trivial) (fun hl hr _ _ => ⟨hl, hr⟩) (fun _ _ _ => trivial)
      (α × β) (.pair left right) p h
  · rintro ⟨hl, hr⟩
    exact .pair hl hr

variable [DecidableEq Pid]

/-- A local step requires an internal action at one endpoint. -/
public theorem no_local {r : Pid}
    (external : ∀ p {a k}, Process.lts.Tr (s.net p) a k → a.isInternal = false)
    (step : Cfg.Tr s (.local r) t) : False := by
  cases step with
  | assign net | condThen net | condElse net =>
    cases net with
    | «local» internal act _ => simp [external r act] at internal

/-- A network of terminated endpoints has no successor. -/
public theorem no_step {l : Cfg.TrLabel Pid SelLabel} (halt : ∀ r, s.net r = .nil)
    (step : Cfg.Tr s l t) : False := by
  have impossible {r a k} (act : Process.lts.Tr (s.net r) a k) : False := by
    rw [halt r] at act
    cases act
  cases step with
  | assign net | condThen net | condElse net =>
    cases net with
    | «local» _ act _ => exact impossible act
  | com net => cases net with
    | com send _ _ => exact impossible send
  | sel net => cases net with
    | sel send _ _ => exact impossible send

end Hydra.Protocol.EndpointSteps
