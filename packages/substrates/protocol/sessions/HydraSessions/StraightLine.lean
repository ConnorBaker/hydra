module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraSessions.EndpointSteps

/-! Straight-line choreographies of value communications and label selections
between distinct participants, their endpoint projection, and exact trace
soundness and hub-mediated completeness. -/

namespace Hydra.Sessions.StraightLine

open Cslib Cslib.StatefulProcesses Hydra.Protocol.EndpointSteps

/-- A single straight-line local assignment, value communication, or label selection. -/
public inductive Step (Pid : Type) (S : Mech.Sig Pid) (SelLabel : Type) where
  /-- `owner` evaluates `expr` and assigns its value to `target`. -/
  | assign {α : Type} (owner : Pid) (target : S.Var owner α) (expr : S.Expr owner α)
  /-- `sender` evaluates `expr` and sends its value to `receiver`, storing it in `target`. -/
  | com {α : Type} (sender : Pid) (expr : S.Expr sender α)
      (receiver : Pid) (target : S.Var receiver α) (distinct : sender ≠ receiver)
  /-- `sender` sends selection label `signal` to `receiver`. -/
  | sel (sender receiver : Pid) (signal : SelLabel) (distinct : sender ≠ receiver)

/-- Convert a straight-line step into a CSLib choreographic prefix. -/
@[expose] public def Step.toPrefix {Pid : Type} {S : Mech.Sig Pid} {SelLabel : Type} :
    Step Pid S SelLabel → Languages.Mech.Prefix Pid S SelLabel
  | .assign owner target expr => .assign owner target expr
  | .com sender expr receiver target _ => .com sender expr receiver target
  | .sel sender receiver signal _ => .sel sender receiver signal

/-- Assemble a straight-line choreography from a list of steps. -/
@[expose] public def toChoreo {Pid : Type} {S : Mech.Sig Pid} {SelLabel ProcName : Type}
    (steps : List (Step Pid S SelLabel)) :
    Languages.Mech.Choreography Pid S SelLabel ProcName :=
  steps.foldr (fun step rest => .pre step.toPrefix rest) .nil

/-- Project the straight-line assignments, communications, and selections of a choreography
onto `role`. Self-communications and branching/call constructs have no projection here. -/
@[expose] public def project {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} (role : Pid) :
    Languages.Mech.Choreography Pid S SelLabel ProcName →
      Option (Process Pid (S role) SelLabel ProcName)
  | .nil => some .nil
  | .pre (.assign owner target expr) tail => do
    let next ← project role tail
    if h : owner = role then pure (.pre (.assign (h ▸ target) (h ▸ expr)) next)
    else pure next
  | .pre (.com sender expr receiver target) tail => do
    if sender = receiver then none else
      let next ← project role tail
      if h : sender = role then pure (.pre (.sendValue receiver (h ▸ expr)) next)
      else if h : receiver = role then pure (.pre (.recvValue sender (h ▸ target)) next)
      else pure next
  | .pre (.sel sender receiver signal) tail => do
    if sender = receiver then none else
      let next ← project role tail
      if sender = role then pure (.pre (.sendLabel receiver signal) next)
      else if receiver = role then pure (.recvLabel sender [(signal, next)])
      else pure next
  | _ => none

/-- Project one straight-line step onto `role`, prepending to `rest`. -/
@[expose] public def Step.project {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} (role : Pid) (step : Step Pid S SelLabel)
    (rest : Process Pid (S role) SelLabel ProcName) :
    Process Pid (S role) SelLabel ProcName :=
  match step with
  | .assign owner target expr =>
    if h : owner = role then .pre (.assign (h ▸ target) (h ▸ expr)) rest
    else rest
  | .com sender expr receiver target _ =>
    if h : sender = role then .pre (.sendValue receiver (h ▸ expr)) rest
    else if h : receiver = role then .pre (.recvValue sender (h ▸ target)) rest
    else rest
  | .sel sender receiver signal _ =>
    if sender = role then .pre (.sendLabel receiver signal) rest
    else if receiver = role then .recvLabel sender [(signal, rest)]
    else rest

/-- The projected local program for `role` across a list of straight-line steps. -/
@[expose] public def endpoint {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} (steps : List (Step Pid S SelLabel)) (role : Pid) :
    Process Pid (S role) SelLabel ProcName :=
  steps.foldr (Step.project role) .nil

/-- Projection onto a role uniquely determines its local process. -/
public theorem project_deterministic {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {role : Pid}
    {c : Languages.Mech.Choreography Pid S SelLabel ProcName}
    {p₁ p₂ : Process Pid (S role) SelLabel ProcName}
    (h₁ : project role c = some p₁) (h₂ : project role c = some p₂) : p₁ = p₂ :=
  Option.some.inj (h₁.symm.trans h₂)

/-- Projecting an assembled straight-line choreography recovers `endpoint`. -/
public theorem project_toChoreo {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} (steps : List (Step Pid S SelLabel)) (role : Pid) :
    project role (toChoreo (ProcName := ProcName) steps) = some (endpoint steps role) := by
  induction steps with
  | nil => rfl
  | cons step tail ih =>
    cases step with
    | assign owner target expr =>
      change (project role (toChoreo tail) >>= fun next =>
        if h : owner = role then pure (.pre (.assign (h ▸ target) (h ▸ expr)) next) else pure next) = _
      simp [ih, endpoint, Step.project]; split_ifs <;> rfl
    | com sender expr receiver target distinct =>
      change (if sender = receiver then none else project role (toChoreo tail) >>= fun next =>
        if h : sender = role then pure (.pre (.sendValue receiver (h ▸ expr)) next)
        else if h : receiver = role then pure (.pre (.recvValue sender (h ▸ target)) next)
        else pure next) = _
      simp [distinct, ih, endpoint, Step.project]; split_ifs <;> rfl
    | sel sender receiver signal distinct =>
      change (if sender = receiver then none else project role (toChoreo tail) >>= fun next =>
        if sender = role then pure (.pre (.sendLabel receiver signal) next)
        else if receiver = role then pure (.recvLabel sender [(signal, next)])
        else pure next) = _
      simp [distinct, ih, endpoint, Step.project]; split_ifs <;> rfl

/-- Store-level transition semantics of a single straight-line step. -/
public inductive Step.Enabled {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel : Type} :
    Step Pid S SelLabel → S.Store → Cfg.TrLabel.{0} Pid SelLabel → S.Store → Prop where
  /-- An assignment step evaluates `e` in `p`'s store and writes `x`. -/
  | assign {α : Type} {p : Pid} {x : S.Var p α} {e : S.Expr p α}
      {store store' : S.Store} {l : Cfg.TrLabel.{0} Pid SelLabel} {v : α}
      (eval : e.Eval (store p) v) (hl : l = .local p) (hstore : store' = store[⟨p, x⟩ := v]) :
      Step.Enabled (.assign p x e) store l store'
  /-- A communication step evaluates `e` at `p` and writes `x` at `q`. -/
  | com {α : Type} {p : Pid} {e : S.Expr p α} {q : Pid} {x : S.Var q α} (distinct : p ≠ q)
      {store store' : S.Store} {l : Cfg.TrLabel.{0} Pid SelLabel} {v : α}
      (eval : e.Eval (store p) v) (hl : l = .com p q v) (hstore : store' = store[⟨q, x⟩ := v]) :
      Step.Enabled (.com p e q x distinct) store l store'
  /-- A selection step emits label `s` from `p` to `q` without modifying the store. -/
  | sel {p q : Pid} {s : SelLabel} (distinct : p ≠ q) {store store' : S.Store}
      {l : Cfg.TrLabel.{0} Pid SelLabel} (hl : l = .sel p q s) (hstore : store' = store) :
      Step.Enabled (.sel p q s distinct) store l store'

/-- Multi-step store-level trace of a sequence of straight-line steps. -/
public inductive GlobalTrace {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel : Type} :
    List (Step Pid S SelLabel) → S.Store → List (Cfg.TrLabel.{0} Pid SelLabel) → S.Store → Prop where
  /-- Empty trace from an empty list of steps. -/
  | nil (store : S.Store) : GlobalTrace [] store [] store
  /-- One enabled head step followed by a trace of the remaining steps. -/
  | cons {step : Step Pid S SelLabel} {rest : List (Step Pid S SelLabel)}
      {s₀ s₁ s₂ : S.Store} {l : Cfg.TrLabel.{0} Pid SelLabel} {ls : List (Cfg.TrLabel.{0} Pid SelLabel)} :
      step.Enabled s₀ l s₁ → GlobalTrace rest s₁ ls s₂ →
      GlobalTrace (step :: rest) s₀ (l :: ls) s₂

private theorem resume_assign {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {α : Type} {p : Pid} {x : S.Var p α} {e : S.Expr p α}
    (rest : List (Step Pid S SelLabel)) :
    (endpoint (ProcName := ProcName) rest : Network Pid S SelLabel ProcName) =
      Function.update (endpoint (.assign p x e :: rest)) p (endpoint rest p) := by
  funext role
  by_cases hp : p = role
  · subst hp
    rw [Function.update_self]
  · rw [Function.update_of_ne (Ne.symm hp)]
    change endpoint rest role = Step.project role (.assign p x e) (endpoint rest role)
    simp [Step.project, hp]

private theorem resume_pair {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} (p q : Pid) (step : Step Pid S SelLabel)
    (rest : List (Step Pid S SelLabel))
    (hproj : ∀ role, p ≠ role → q ≠ role →
      Step.project (ProcName := ProcName) role step (endpoint rest role) = endpoint rest role) :
    (endpoint (ProcName := ProcName) rest : Network Pid S SelLabel ProcName) =
      Function.update (Function.update (endpoint (step :: rest)) p (endpoint rest p))
        q (endpoint rest q) := by
  funext role
  by_cases hq : q = role
  · subst hq; rw [Function.update_self]
  · rw [Function.update_of_ne (Ne.symm hq)]
    by_cases hp : p = role
    · subst hp; rw [Function.update_self]
    · rw [Function.update_of_ne (Ne.symm hp)]
      exact (hproj role hp hq).symm

/-- An enabled head step induces a synchronous transition of the projected network. -/
public theorem head_step {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {step : Step Pid S SelLabel} {rest : List (Step Pid S SelLabel)}
    {store store' : S.Store} {l : Cfg.TrLabel.{0} Pid SelLabel}
    (enabled : step.Enabled store l store') :
    (Cfg.lts : LTS (Cfg Pid S SelLabel ProcName) (Cfg.TrLabel.{0} Pid SelLabel)).Tr
      ⟨endpoint (step :: rest), store⟩ l ⟨endpoint rest, store'⟩ := by
  cases enabled with
  | @assign α p x e _ _ _ v eval hl hstore =>
    subst hl; subst hstore
    refine .assign (Network.Tr.local (prP := endpoint rest p) rfl ?_
      (resume_assign rest)) eval rfl
    change Process.lts.Tr (Step.project p (.assign p x e) (endpoint rest p)) _ _
    simp [Step.project]
    exact .pre
  | @com α p e q x distinct _ _ _ v eval hl hstore =>
    subst hl; subst hstore
    refine .com (Network.Tr.com (prP := endpoint rest p) (prQ := endpoint rest q) ?_ ?_
      (resume_pair p q (.com p e q x distinct) rest (fun _ hp hq => by simp [Step.project, hp, hq]))) eval rfl
    · change Process.lts.Tr (Step.project p (.com p e q x distinct) (endpoint rest p)) _ _
      simp [Step.project]
      exact .pre
    · change Process.lts.Tr (Step.project q (.com p e q x distinct) (endpoint rest q)) _ _
      simp [Step.project, distinct]
      exact .pre
  | @sel p q s distinct _ _ _ hl hstore =>
    subst hl; subst hstore
    refine .sel (Network.Tr.sel (prP := endpoint rest p) (prQ := endpoint rest q) ?_ ?_
      (resume_pair p q (.sel p q s distinct) rest (fun _ hp hq => by simp [Step.project, hp, hq]))) rfl
    · change Process.lts.Tr (Step.project p (.sel p q s distinct) (endpoint rest p)) _ _
      simp [Step.project]
      exact .pre
    · change Process.lts.Tr (Step.project q (.sel p q s distinct) (endpoint rest q)) _ _
      simp [Step.project, distinct]
      exact .recvLabel (List.mem_cons_self ..)

/-- Every store-level global trace is realized by a synchronous multi-step run
of the projected endpoints. -/
public theorem trace_sound {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {steps : List (Step Pid S SelLabel)}
    {store finalStore : S.Store} {events : List (Cfg.TrLabel.{0} Pid SelLabel)}
    (gt : GlobalTrace steps store events finalStore) :
    (Cfg.lts : LTS (Cfg Pid S SelLabel ProcName) (Cfg.TrLabel.{0} Pid SelLabel)).MTr
      ⟨endpoint steps, store⟩ events ⟨endpoint [], finalStore⟩ := by
  induction gt with
  | nil => exact .refl
  | cons enabled _ ih => exact .stepL (head_step enabled) ih

/-- A role participates in a step as owner, sender, or receiver. -/
@[expose] public def Step.Touches {Pid : Type} {S : Mech.Sig Pid} {SelLabel : Type}
    (role : Pid) : Step Pid S SelLabel → Prop
  | .assign owner _ _ => role = owner
  | .com p _ q _ _ | .sel p q _ _ => role = p ∨ role = q

private theorem endpoint_tr_inv {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {P : Step Pid S SelLabel → Prop} {Q : Prop}
    {steps : List (Step Pid S SelLabel)} {role : Pid}
    {act : Act Pid (S role) SelLabel} {next : Process Pid (S role) SelLabel ProcName}
    (hP : ∀ s ∈ steps, P s)
    (hstep : ∀ step rest, P step →
      Process.lts.Tr (Step.project (ProcName := ProcName) role step (endpoint rest role)) act next →
      Q ∨ Process.lts.Tr (endpoint rest role) act next)
    (tr : Process.lts.Tr (endpoint steps role) act next) : Q := by
  induction steps with
  | nil => cases tr
  | cons step tail ih =>
    rcases hstep step tail (hP step List.mem_cons_self) tr with hQ | htail
    · exact hQ
    · exact ih (fun s hs => hP s (List.mem_cons_of_mem _ hs)) htail

/-- A projected straight-line process performs no internal actions at any role other
than the mediating hub. -/
public theorem no_assign_of_touches {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {hub : Pid} {steps : List (Step Pid S SelLabel)} {role : Pid}
    {act : Act Pid (S role) SelLabel} {next : Process Pid (S role) SelLabel ProcName}
    (touches : ∀ s ∈ steps, s.Touches hub) (ne : role ≠ hub)
    (tr : Process.lts.Tr (endpoint steps role) act next) : act.isInternal = false := by
  refine endpoint_tr_inv touches (fun step rest hhead htr => ?_) tr
  cases step with
  | assign owner _ _ =>
    have hne : owner ≠ role := fun h => ne (h.symm.trans hhead.symm)
    simp only [Step.project, hne, ↓reduceDIte] at htr
    exact .inr htr
  | com _ _ _ _ _ | sel _ _ _ _ =>
    simp only [Step.project] at htr
    split at htr
    · cases htr; exact .inl rfl
    · split at htr
      · cases htr; exact .inl rfl
      · exact .inr htr

private def isSendAct {Pid : Type} {L : Mech.LocalSig} {SelLabel : Type} (r : Pid) :
    Act Pid L SelLabel → Prop
  | .sendValue q _ | .sendLabel q _ => q = r
  | _ => False

private def isRecvAct {Pid : Type} {L : Mech.LocalSig} {SelLabel : Type} (s : Pid) :
    Act Pid L SelLabel → Prop
  | .recvValue p _ | .recvLabel p _ => p = s
  | _ => False

private theorem via_hub_send {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {hub sender receiver : Pid} {steps : List (Step Pid S SelLabel)}
    {act : Act Pid (S sender) SelLabel} {next : Process Pid (S sender) SelLabel ProcName}
    (touches : ∀ s ∈ steps, s.Touches hub)
    (send : Process.lts.Tr (endpoint steps sender) act next) (hs : isSendAct receiver act) :
    sender = hub ∨ receiver = hub := by
  refine endpoint_tr_inv touches (fun step rest hhead htr => ?_) send
  cases step with
  | assign _ _ _ =>
    simp only [Step.project] at htr; split at htr
    · cases htr; cases hs
    · exact .inr htr
  | com p _ q _ _ | sel p q _ _ =>
    simp only [Step.project] at htr
    split at htr
    · rename_i hsp; cases htr; subst hsp
      obtain rfl : q = receiver := hs
      exact .inl (by simpa [Step.Touches, eq_comm] using hhead)
    · split at htr
      · cases htr; cases hs
      · exact .inr htr

/-- In a hub-mediated straight-line script, every value send involves the hub. -/
public theorem via_hub_sendValue {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {hub : Pid} {steps : List (Step Pid S SelLabel)}
    (touches : ∀ s ∈ steps, s.Touches hub)
    {sender receiver : Pid} {α : Type} {expr : S.Expr sender α}
    {next : Process Pid (S sender) SelLabel ProcName}
    (send : Process.lts.Tr (endpoint steps sender) (.sendValue receiver expr) next) :
    sender = hub ∨ receiver = hub :=
  via_hub_send touches send rfl

/-- In a hub-mediated straight-line script, every label send involves the hub. -/
public theorem via_hub_sendLabel {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {hub : Pid} {steps : List (Step Pid S SelLabel)}
    (touches : ∀ s ∈ steps, s.Touches hub)
    {sender receiver : Pid} {signal : SelLabel}
    {next : Process Pid (S sender) SelLabel ProcName}
    (send : Process.lts.Tr (endpoint steps sender) (.sendLabel receiver signal) next) :
    sender = hub ∨ receiver = hub :=
  via_hub_send touches send rfl

private def isCondAct {Pid : Type} {L : Mech.LocalSig} {SelLabel : Type} :
    Act Pid L SelLabel → Prop
  | .condThen (inst := _) _ | .condElse (inst := _) _ => True
  | _ => False

private theorem endpoint_not_cond {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {steps : List (Step Pid S SelLabel)} {role : Pid}
    {act : Act Pid (S role) SelLabel} {next : Process Pid (S role) SelLabel ProcName}
    (hcond : isCondAct act)
    (tr : Process.lts.Tr (endpoint steps role) act next) : False := by
  refine endpoint_tr_inv (P := fun _ => True) (fun _ _ => trivial) (fun step rest _ htr => ?_) tr
  cases step <;> simp only [Step.project] at htr <;> repeat' (split at htr)
  all_goals first | exact .inr htr | (cases htr; cases hcond)

private theorem sync_step_head {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {hub sender receiver : Pid}
    {step : Step Pid S SelLabel} {rest : List (Step Pid S SelLabel)}
    {actS : Act Pid (S sender) SelLabel} {nextS : Process Pid (S sender) SelLabel ProcName}
    {actR : Act Pid (S receiver) SelLabel} {nextR : Process Pid (S receiver) SelLabel ProcName}
    (hhead : step.Touches hub) (involved : sender = hub ∨ receiver = hub)
    (send : Process.lts.Tr (Step.project sender step (endpoint rest sender)) actS nextS)
    (recv : Process.lts.Tr (Step.project receiver step (endpoint rest receiver)) actR nextR)
    (hs : isSendAct receiver actS) (hr : isRecvAct sender actR) :
    (∃ (α : Type) (e : S.Expr sender α) (x : S.Var receiver α) (d : sender ≠ receiver),
      step = .com sender e receiver x d) ∨
    (∃ (s : SelLabel) (d : sender ≠ receiver), step = .sel sender receiver s d) := by
  cases step with
  | assign owner target expr =>
    have hit : sender = owner ∨ receiver = owner := by
      rcases involved with rfl | rfl <;> simp [hhead.symm]
    rcases hit with rfl | rfl
    · simp only [Step.project, ↓reduceDIte] at send; cases send; cases hs
    · simp only [Step.project, ↓reduceDIte] at recv; cases recv; cases hr
  | com p expr q target distinct =>
    have hit : sender = p ∨ sender = q ∨ receiver = p ∨ receiver = q := by
      rcases involved with rfl | rfl <;> rcases hhead with rfl | rfl <;> simp
    rcases hit with rfl | rfl | rfl | rfl
    · simp only [Step.project, ↓reduceDIte] at send; cases send
      obtain rfl : q = receiver := hs
      exact .inl ⟨_, expr, target, distinct, rfl⟩
    · simp only [Step.project, distinct, ↓reduceDIte] at send; cases send; cases hs
    · simp only [Step.project, ↓reduceDIte] at recv; cases recv; cases hr
    · simp only [Step.project, distinct, ↓reduceDIte] at recv; cases recv
      obtain rfl : p = sender := hr
      exact .inl ⟨_, expr, target, distinct, rfl⟩
  | sel p q s distinct =>
    have hit : sender = p ∨ sender = q ∨ receiver = p ∨ receiver = q := by
      rcases involved with rfl | rfl <;> rcases hhead with rfl | rfl <;> simp
    rcases hit with rfl | rfl | rfl | rfl
    · simp only [Step.project, ↓reduceIte] at send; cases send
      obtain rfl : q = receiver := hs
      exact .inr ⟨s, distinct, rfl⟩
    · simp only [Step.project, distinct, ↓reduceIte] at send; cases send; cases hs
    · simp only [Step.project, ↓reduceIte] at recv; cases recv; cases hr
    · simp only [Step.project, distinct, ↓reduceIte] at recv
      cases recv with
      | recvLabel branch =>
        simp only [List.mem_singleton, Prod.mk.injEq] at branch
        obtain ⟨rfl, _⟩ := branch
        obtain rfl : p = sender := hr
        exact .inr ⟨_, distinct, rfl⟩

/-- Under hub mediation, any first synchronous step of the projected network
must execute the head step of the choreography. -/
public theorem head_only {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {hub : Pid} {step : Step Pid S SelLabel}
    {rest : List (Step Pid S SelLabel)} {store : S.Store}
    {l : Cfg.TrLabel.{0} Pid SelLabel} {final : Cfg Pid S SelLabel ProcName}
    (touches : ∀ s ∈ step :: rest, s.Touches hub)
    (tr : (Cfg.lts : LTS (Cfg Pid S SelLabel ProcName) (Cfg.TrLabel.{0} Pid SelLabel)).Tr
      ⟨endpoint (step :: rest), store⟩ l final) :
    step.Enabled store l final.store ∧ final.net = endpoint rest := by
  change Cfg.Tr _ _ _ at tr
  have hhead : step.Touches hub := touches step List.mem_cons_self
  cases l with
  | «local» r =>
    cases tr with
    | condThen net | condElse net =>
      cases net with
      | «local» _ act _ => exact (endpoint_not_cond (by simp [isCondAct]) act).elim
    | assign net eval write =>
      cases net with
      | «local» internal act hn =>
        by_cases hr : r = hub
        · subst hr
          change Process.lts.Tr (Step.project r step (endpoint rest r)) _ _ at act
          cases step with
          | assign owner target expr =>
            obtain rfl : owner = r := hhead.symm
            simp only [Step.project, ↓reduceDIte] at act
            cases act
            refine ⟨.assign eval rfl write, ?_⟩
            rw [hn]
            exact (resume_assign rest).symm
          | com p expr q target distinct | sel p q s distinct =>
            rcases hhead with rfl | rfl
            · simp only [Step.project, ↓reduceDIte, ↓reduceIte] at act; cases act
            · simp only [Step.project, distinct, ↓reduceDIte, ↓reduceIte] at act; cases act
        · have hfalse := no_assign_of_touches touches hr act
          simp [hfalse] at internal
  | com sender receiver v =>
    cases tr with
    | com net eval write =>
      cases net with
      | com send recv hn =>
        have involved := via_hub_sendValue touches send
        rcases sync_step_head hhead involved send recv rfl rfl with
          ⟨_, e, x, distinct, rfl⟩ | ⟨s, distinct, rfl⟩
        · have hresume := (resume_pair (ProcName := ProcName) sender receiver
            (.com sender e receiver x distinct) rest
            (fun _ hp hq => by simp [Step.project, hp, hq])).symm
          change Process.lts.Tr (Step.project sender (.com sender e receiver x distinct) (endpoint rest sender)) _ _ at send
          change Process.lts.Tr (Step.project receiver (.com sender e receiver x distinct) (endpoint rest receiver)) _ _ at recv
          simp only [Step.project, ↓reduceDIte] at send
          cases send
          simp only [Step.project, distinct, ↓reduceDIte] at recv
          cases recv
          refine ⟨.com distinct eval rfl write, ?_⟩
          rw [hn]
          exact hresume
        · change Process.lts.Tr (Step.project sender (.sel sender receiver s distinct) (endpoint rest sender)) _ _ at send
          simp only [Step.project, ↓reduceIte] at send; cases send
  | sel sender receiver sig =>
    cases tr with
    | sel net write =>
      cases net with
      | sel send recv hn =>
        have involved := via_hub_sendLabel touches send
        rcases sync_step_head hhead involved send recv rfl rfl with
          ⟨_, e, x, distinct, rfl⟩ | ⟨s, distinct, rfl⟩
        · change Process.lts.Tr (Step.project sender (.com sender e receiver x distinct) (endpoint rest sender)) _ _ at send
          simp only [Step.project, ↓reduceDIte] at send; cases send
        · have hresume := (resume_pair (ProcName := ProcName) sender receiver
            (.sel sender receiver s distinct) rest
            (fun _ hp hq => by simp [Step.project, hp, hq])).symm
          change Process.lts.Tr (Step.project sender (.sel sender receiver s distinct) (endpoint rest sender)) _ _ at send
          change Process.lts.Tr (Step.project receiver (.sel sender receiver s distinct) (endpoint rest receiver)) _ _ at recv
          simp only [Step.project, ↓reduceIte] at send
          cases send
          simp only [Step.project, distinct, ↓reduceIte] at recv
          cases recv with
          | recvLabel branch =>
            simp only [List.mem_singleton, Prod.mk.injEq] at branch
            obtain ⟨_, rfl⟩ := branch
            refine ⟨.sel distinct rfl write, ?_⟩
            rw [hn]
            exact hresume

/-- Every finite run of a hub-mediated straight-line network consumes a prefix
of the steps with a matching global trace and leaves the projected suffix. -/
public theorem trace_residual {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {hub : Pid} {steps : List (Step Pid S SelLabel)}
    {store : S.Store} {events : List (Cfg.TrLabel.{0} Pid SelLabel)}
    {final : Cfg Pid S SelLabel ProcName}
    (touches : ∀ s ∈ steps, s.Touches hub)
    (run : (Cfg.lts : LTS (Cfg Pid S SelLabel ProcName) (Cfg.TrLabel.{0} Pid SelLabel)).MTr
      ⟨endpoint steps, store⟩ events final) :
    ∃ prior rest, steps = prior ++ rest ∧
      GlobalTrace prior store events final.store ∧
      final.net = endpoint rest := by
  induction steps generalizing store events with
  | nil =>
    cases run with
    | refl => exact ⟨[], [], rfl, .nil _, rfl⟩
    | stepL first _ => exact (no_step (fun _ => rfl) first).elim
  | cons step tail ih =>
    cases run with
    | refl => exact ⟨[], step :: tail, rfl, .nil _, rfl⟩
    | @stepL _ _ mid _ _ first more =>
      obtain ⟨enabled, net⟩ := head_only touches first
      have midEq : mid = ⟨endpoint tail, mid.store⟩ := cfg_eq net rfl
      rw [midEq] at more
      obtain ⟨prior, rest, eq, gt, finalNet⟩ :=
        ih (fun s hs => touches s (List.mem_cons_of_mem _ hs)) more
      exact ⟨step :: prior, rest, by simp [eq], .cons enabled gt, finalNet⟩

private theorem head_sender_nonnil {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} (step : Step Pid S SelLabel)
    (rest : List (Step Pid S SelLabel)) :
    ∃ p, endpoint (ProcName := ProcName) (step :: rest) p ≠ .nil := by
  cases step with
  | assign p _ _ | com p _ _ _ _ | sel p _ _ _ => exact ⟨p, by simp [endpoint, Step.project]⟩

/-- Every terminating run of a hub-mediated straight-line network executes
every step in order. -/
public theorem trace_complete {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {hub : Pid} {steps : List (Step Pid S SelLabel)}
    {store : S.Store} {events : List (Cfg.TrLabel.{0} Pid SelLabel)}
    {final : Cfg Pid S SelLabel ProcName}
    (touches : ∀ s ∈ steps, s.Touches hub)
    (run : (Cfg.lts : LTS (Cfg Pid S SelLabel ProcName) (Cfg.TrLabel.{0} Pid SelLabel)).MTr
      ⟨endpoint steps, store⟩ events final)
    (done : ∀ role, final.net role = .nil) :
    GlobalTrace steps store events final.store := by
  obtain ⟨prior, rest, eq, gt, finalNet⟩ := trace_residual touches run
  cases rest with
  | nil =>
    simp only [List.append_nil] at eq
    subst eq
    exact gt
  | cons s tail =>
    obtain ⟨p, nonnil⟩ := head_sender_nonnil (ProcName := ProcName) s tail
    have stop := done p
    rw [finalNet] at stop
    exact (nonnil stop).elim

/-- Under hub mediation, terminating synchronous network runs coincide
precisely with global store-level traces. -/
public theorem completed_iff_globalTrace {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {hub : Pid} {steps : List (Step Pid S SelLabel)}
    {store : S.Store} {events : List (Cfg.TrLabel.{0} Pid SelLabel)}
    (touches : ∀ s ∈ steps, s.Touches hub) :
    (∃ final : Cfg Pid S SelLabel ProcName,
      (Cfg.lts : LTS (Cfg Pid S SelLabel ProcName) (Cfg.TrLabel.{0} Pid SelLabel)).MTr
        ⟨endpoint steps, store⟩ events final ∧ ∀ role, final.net role = .nil) ↔
    ∃ finalStore, GlobalTrace steps store events finalStore := by
  constructor
  · rintro ⟨final, run, done⟩
    exact ⟨final.store, trace_complete touches run done⟩
  · rintro ⟨finalStore, gt⟩
    exact ⟨⟨endpoint [], finalStore⟩, trace_sound gt, fun _ => rfl⟩

private theorem globalTrace_prefix_det {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel : Type} {prior rest : List (Step Pid S SelLabel)}
    {store s₁ s₂ : S.Store} {e₁ e₂ : List (Cfg.TrLabel.{0} Pid SelLabel)}
    (det : ∀ s ∈ prior ++ rest, ∀ {st l₁ l₂ st₁ st₂},
      s.Enabled st l₁ st₁ → s.Enabled st l₂ st₂ → l₁ = l₂ ∧ st₁ = st₂)
    (gt₁ : GlobalTrace prior store e₁ s₁)
    (gt₂ : GlobalTrace (prior ++ rest) store e₂ s₂) :
    e₁ <+: e₂ := by
  induction gt₁ generalizing e₂ with
  | nil => exact List.nil_prefix
  | @cons step tail st mid₁ _ l₁ ls₁ en₁ _ ih =>
    cases gt₂ with
    | cons en₂ tail₂ =>
      obtain ⟨rfl, rfl⟩ := det step (by simp) en₁ en₂
      exact List.cons_prefix_cons.mpr ⟨rfl, ih (fun s hs => det s (by simp [hs])) tail₂⟩

/-- Under hub mediation and deterministic step semantics, every finite run of the
projected network emits a prefix of the labels of any global trace from the same
initial store. -/
public theorem trace_prefix_of_det {Pid : Type} [DecidableEq Pid] {S : Mech.Sig Pid}
    {SelLabel ProcName : Type} {hub : Pid} {steps : List (Step Pid S SelLabel)}
    {store finalStore : S.Store}
    {fullEvents events : List (Cfg.TrLabel.{0} Pid SelLabel)}
    {final : Cfg Pid S SelLabel ProcName}
    (touches : ∀ s ∈ steps, s.Touches hub)
    (det : ∀ s ∈ steps, ∀ {st l₁ l₂ st₁ st₂},
      s.Enabled st l₁ st₁ → s.Enabled st l₂ st₂ → l₁ = l₂ ∧ st₁ = st₂)
    (gt : GlobalTrace steps store fullEvents finalStore)
    (run : (Cfg.lts : LTS (Cfg Pid S SelLabel ProcName) (Cfg.TrLabel.{0} Pid SelLabel)).MTr
      ⟨endpoint steps, store⟩ events final) :
    events <+: fullEvents := by
  obtain ⟨prior, rest, eq, gtPrefix, _⟩ := trace_residual touches run
  subst eq
  exact globalTrace_prefix_det det gtPrefix gt

end Hydra.Sessions.StraightLine
