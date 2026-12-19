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
