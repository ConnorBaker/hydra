module

public import HydraSessions.StraightLine

/-! Two-step request-reply choreography over a uniform cell signature,
instantiated from `Hydra.Sessions.StraightLine`. The client submits its cell
and the server returns any value related by `rel`. -/

namespace Hydra.Sessions.RequestReplyChoreo

open Cslib Cslib.StatefulProcesses Hydra.Protocol.EndpointSteps

/-- Local signature for each participant in a request-reply exchange. -/
public abbrev localSig (Val : Type) : Mech.LocalSig :=
  uniformLocalSig Unit Val

/-- Network signature for a request-reply exchange. -/
public abbrev sig (Role Val : Type) : Mech.Sig Role :=
  uniformSig Role Unit Val

/-- The single local state variable of each participant. -/
public abbrev cell {Val : Type} : (localSig Val).Var Val :=
  uniformVar ()

/-- The two straight-line steps of one synchronous request-reply call. -/
@[expose] public def steps {Role Val : Type} (client server : Role)
    (distinct : client ≠ server) (rel : Val → Val → Prop) :
    List (StraightLine.Step Role (sig Role Val) Empty) :=
  [.com client (.var cell) server cell distinct,
   .com server (.call rel (.var cell)) client cell distinct.symm]

/-- Send the client's cell to the server, then return a related server reply. -/
@[expose] public def exchange {Role Val : Type} (client server : Role)
    (distinct : client ≠ server) (rel : Val → Val → Prop) :
    Languages.Mech.Choreography Role (sig Role Val) Empty Empty :=
  StraightLine.toChoreo (steps client server distinct rel)

/-- Projected local programs for the request-reply exchange. -/
@[expose] public def endpoints {Role Val : Type} [DecidableEq Role]
    (client server : Role) (distinct : client ≠ server) (rel : Val → Val → Prop)
    (role : Role) : Process Role (localSig Val) Empty Empty :=
  StraightLine.endpoint (steps client server distinct rel) role

/-- Projecting the request-reply choreography recovers `endpoints`. -/
public theorem endpoint_projection {Role Val : Type} [DecidableEq Role]
    (client server : Role) (distinct : client ≠ server) (rel : Val → Val → Prop)
    (role : Role) :
    StraightLine.project role (exchange client server distinct rel) =
      some (endpoints client server distinct rel role) :=
  StraightLine.project_toChoreo (steps client server distinct rel) role

private theorem touches_client {Role Val : Type} (client server : Role)
    (distinct : client ≠ server) (rel : Val → Val → Prop) :
    ∀ s ∈ steps client server distinct rel, s.Touches client :=
  List.forall_mem_cons.mpr ⟨.inl rfl, List.forall_mem_singleton.mpr (.inr rfl)⟩

variable {Role Val : Type} [DecidableEq Role] (client server : Role)
  (distinct : client ≠ server) (rel : Val → Val → Prop)
  {store : (sig Role Val).Store} {l : Cfg.TrLabel.{0} Role Empty}
  {next : Cfg Role (sig Role Val) Empty Empty}

-- For either direction, the same evaluated value determines the label and receiver's store.
private theorem sent_value {sender receiver hub : Role} {d : sender ≠ receiver}
    {e : (localSig Val).Expr Val} {tail : List (StraightLine.Step Role (sig Role Val) Empty)}
    (touches : ∀ s ∈ StraightLine.Step.com sender e receiver cell d :: tail, s.Touches hub)
    (step : Cfg.lts.Tr ⟨StraightLine.endpoint (.com sender e receiver cell d :: tail), store⟩ l next) :
    ∃ v, e.Eval (store sender) v ∧ l = .com sender receiver v ∧
      next = ⟨StraightLine.endpoint tail, store[⟨receiver, cell⟩ := v]⟩ := by
  obtain ⟨enabled, net⟩ := StraightLine.head_only touches step
  cases enabled with
  | com _ eval label written => exact ⟨_, eval, label, cfg_eq net written⟩

/-- The only possible first transition delivers the client's cell to the server. -/
public theorem only_request
    (step : Cfg.lts.Tr ⟨endpoints client server distinct rel, store⟩ l next) :
    l = .com client server (store client ()) ∧
      next = ⟨StraightLine.endpoint (steps client server distinct rel).tail,
        store[⟨server, cell⟩ := store client ()]⟩ := by
  obtain ⟨_, eval, label, written⟩ := sent_value (touches_client client server distinct rel) step
  obtain rfl := (eval_var_iff ..).mp eval
  exact ⟨label, written⟩

/-- A reply must be related to the server's stored cell and terminates both endpoints. -/
public theorem only_response
    (step : Cfg.lts.Tr ⟨StraightLine.endpoint (steps client server distinct rel).tail, store⟩ l next) :
    ∃ resp, rel (store server ()) resp ∧ l = .com server client resp ∧
      next = ⟨fun _ => .nil, store[⟨client, cell⟩ := resp]⟩ := by
  have touches := (List.forall_mem_cons.mp (touches_client client server distinct rel)).2
  obtain ⟨resp, eval, label, written⟩ := sent_value touches step
  simp only [Mech.LocalSig.Expr.Eval.call_iff, eval_var_iff, exists_eq_left] at eval
  exact ⟨resp, eval, label, written⟩

/-- All finite runs, including both proper prefixes. The same two writes
pin down the entire final store, not only the communicated values. -/
public theorem trace_iff {req : Val} (hreq : store client () = req)
    {events : List (Cfg.TrLabel.{0} Role Empty)} {final : Cfg Role (sig Role Val) Empty Empty} :
    Cfg.lts.MTr ⟨endpoints client server distinct rel, store⟩ events final ↔
    (events = [] ∧ final = ⟨endpoints client server distinct rel, store⟩) ∨
    (events = [.com client server req] ∧
      final = ⟨StraightLine.endpoint (steps client server distinct rel).tail,
        store[⟨server, cell⟩ := req]⟩) ∨
    ∃ resp, rel req resp ∧ events = [.com client server req, .com server client resp] ∧
      final = ⟨fun _ => .nil, store[⟨server, cell⟩ := req][⟨client, cell⟩ := resp]⟩ := by
  subst req
  have received : store[⟨server, cell⟩ := store client ()] server () = store client () :=
    Mech.Sig.Store.getElem_subst_self store server cell _
  constructor
  · intro run
    rcases events with _ | ⟨_, tail⟩
    · exact .inl ⟨rfl, (LTS.MTr.nil_eq _ run).symm⟩
    obtain ⟨_, first, rest⟩ := LTS.MTr.cons_iff.mp run
    obtain ⟨rfl, rfl⟩ := only_request client server distinct rel first
    rcases tail with _ | ⟨_, tail⟩
    · exact .inr (.inl ⟨rfl, (LTS.MTr.nil_eq _ rest).symm⟩)
    obtain ⟨_, second, last⟩ := LTS.MTr.cons_iff.mp rest
    obtain ⟨resp, allowed, rfl, rfl⟩ := only_response client server distinct rel second
    rw [received] at allowed
    rcases tail with _ | _
    · exact .inr (.inr ⟨resp, allowed, rfl, (LTS.MTr.nil_eq _ last).symm⟩)
    · obtain ⟨_, extra, _⟩ := LTS.MTr.cons_iff.mp last
      exact (no_step (fun _ => rfl) extra).elim
  · have first : (Cfg.lts (S := sig Role Val) (SelLabel := Empty) (ProcName := Empty)).Tr
        ⟨endpoints client server distinct rel, store⟩ (.com client server (store client ()))
        ⟨StraightLine.endpoint (steps client server distinct rel).tail,
          store[⟨server, cell⟩ := store client ()]⟩ :=
      StraightLine.head_step (.com distinct (.var cell) rfl rfl)
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨resp, allowed, rfl, rfl⟩)
    · exact .refl
    · exact .stepL first .refl
    · have answer := (congrArg (fun v => rel v resp) received).mpr allowed
      exact .stepL first (.stepL (StraightLine.head_step
        (.com distinct.symm (.call (.var cell) answer) rfl rfl)) .refl)

private theorem pending_not_done :
    StraightLine.endpoint (ProcName := Empty) (steps client server distinct rel).tail server ≠ .nil := by
  simp only [steps, StraightLine.endpoint, List.tail_cons, List.foldr_cons, List.foldr_nil,
    StraightLine.Step.project, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Reading every input as a request reaches the pending phase exactly for
the single retained request, independently of the answer relation. -/
public theorem request_trace_iff {Role Val Input : Type} [DecidableEq Role]
    (client server : Role) (distinct : client ≠ server) (rel : Val → Val → Prop)
    (encode : Input → Val) (encode_inj : Function.Injective encode)
    {reqInput : Input} {store : (sig Role Val).Store}
    (hreq : store client () = encode reqInput) (messages : Array Input) :
    (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).MTr
      ⟨endpoints client server distinct rel, store⟩
      (messages.toList.map fun q => .com client server (encode q))
      ⟨StraightLine.endpoint (steps client server distinct rel).tail,
        store[⟨server, cell⟩ := encode reqInput]⟩ ↔
    messages = #[reqInput] := by
  rw [trace_iff client server distinct rel hreq]
  constructor
  · rintro (⟨_, eq⟩ | ⟨single, _⟩ | ⟨_, _, _, eq⟩)
    · have clientEq := congrArg (fun c => c.net client) eq
      simp only [endpoints, steps, StraightLine.endpoint, StraightLine.Step.project, List.tail_cons,
        List.foldr_cons, List.foldr_nil, distinct.symm, ↓reduceDIte, Process.pre.injEq,
        reduceCtorEq, and_self] at clientEq
    · obtain ⟨q, qs, label⟩ := List.map_eq_singleton_iff.mp single
      obtain rfl := encode_inj (eq_of_heq (Cfg.TrLabel.com.inj label).2.2.2)
      exact Array.toList_inj.mp qs
    · exact (pending_not_done client server distinct rel (congrArg (fun c => c.net server) eq)).elim
  · rintro rfl
    exact .inr (.inl ⟨rfl, rfl⟩)

include distinct in
private theorem final_cells (store : (sig Role Val).Store) (req resp : Val) :
    let updated := store[⟨server, cell⟩ := req][⟨client, cell⟩ := resp]
    updated client () = resp ∧ updated server () = req := by
  dsimp only
  rw [Mech.Sig.Store.subst_apply_of_ne _ _ _ _ _ distinct.symm]
  exact ⟨Mech.Sig.Store.getElem_subst_self (store[⟨server, cell⟩ := req]) client cell resp,
    Mech.Sig.Store.getElem_subst_self store server cell req⟩

/-- A permitted reply gives a completed exchange from every store with the given request. -/
public theorem trace {req resp : Val} (allowed : rel req resp) (store : (sig Role Val).Store)
    (hreq : store client () = req) :
    ∃ final : Cfg Role (sig Role Val) Empty Empty,
      Cfg.lts.MTr ⟨endpoints client server distinct rel, store⟩
        [.com client server req, .com server client resp] final ∧
      final.store client () = resp ∧ final.store server () = req ∧ ∀ role, final.net role = .nil := by
  obtain ⟨heard, received⟩ := final_cells client server distinct store req resp
  exact ⟨_, (trace_iff client server distinct rel hreq).mpr (.inr (.inr ⟨resp, allowed, rfl, rfl⟩)),
    heard, received, fun _ => rfl⟩

/-- Every terminated run exchanges the client's request and a related reply. -/
public theorem completed_trace {req : Val} {store : (sig Role Val).Store} (hreq : store client () = req)
    {events : List (Cfg.TrLabel.{0} Role Empty)} {final : Cfg Role (sig Role Val) Empty Empty}
    (run : Cfg.lts.MTr ⟨endpoints client server distinct rel, store⟩ events final)
    (done : ∀ role, final.net role = .nil) :
    ∃ resp, rel req resp ∧ events = [.com client server req, .com server client resp] ∧
      final.store client () = resp ∧ final.store server () = req := by
  rcases (trace_iff client server distinct rel hreq).mp run with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨resp, allowed, labels, rfl⟩
  · exact (no_step done (StraightLine.head_step (rest := (steps client server distinct rel).tail)
      (.com distinct (.var cell) rfl rfl))).elim
  · exact (pending_not_done client server distinct rel (done server)).elim
  · exact ⟨resp, allowed, labels, final_cells client server distinct store req resp⟩

end Hydra.Sessions.RequestReplyChoreo
