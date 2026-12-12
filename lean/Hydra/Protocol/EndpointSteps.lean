module

public import Cslib.Languages.StatefulProcesses.Network

/-! Facts about individual steps of a synchronous endpoint network.
They apply independently of the source choreography and its projection. -/

namespace Hydra.Protocol.EndpointSteps

open Cslib Cslib.StatefulProcesses

variable {Pid Var Val FunId SelLabel ProcName : Type _}
  {s t : Cfg Pid Var Val FunId SelLabel ProcName}

/-- The endpoint programs and their stores determine the configuration. -/
public theorem cfg_eq (net : s.net = t.net) (store : s.store = t.store) : s = t := by
  cases s; cases t; simp_all

variable [DecidableEq Pid] [DecidableEq Var] {test : Val → Bool} {eval : Mech.FunCallEval FunId Val}

/-- A local step requires an internal action at one endpoint. -/
public theorem no_local {r : Pid}
    (external : ∀ p {a k}, Process.lts.Tr (s.net p) a k → a.isInternal = false)
    (step : Cfg.Tr test eval s (.local r) t) : False := by
  cases step with
  | assign net | condThen net | condElse net =>
    cases net with
    | «local» internal act _ => simp [external r act] at internal

/-- A network of terminated endpoints has no successor. -/
public theorem no_step {l : Cfg.TrLabel Pid Val SelLabel} (halt : ∀ r, s.net r = .nil)
    (step : Cfg.Tr test eval s l t) : False := by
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
