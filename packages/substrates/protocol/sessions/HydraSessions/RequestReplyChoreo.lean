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
    ∀ s ∈ steps client server distinct rel, s.Touches client := by
  intro s hs
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

private theorem eval_cell {Val : Type} {σ : (localSig Val).Store} {v : Val}
    (h : Mech.LocalSig.Expr.Eval σ (.var cell) v) : v = σ () := by
  cases h; rfl

/-- Any permitted response admits a completed synchronous exchange from any
initial store whose client cell holds `req`. -/
public theorem trace {Role Val : Type} [DecidableEq Role]
    (client server : Role) (distinct : client ≠ server) (rel : Val → Val → Prop)
    {req resp : Val} (allowed : rel req resp) (store : (sig Role Val).Store)
    (hreq : store client () = req) :
    ∃ final : Cfg Role (sig Role Val) Empty Empty,
      (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).MTr
        ⟨endpoints client server distinct rel, store⟩
        [.com client server req, .com server client resp] final ∧
      final.store client () = resp ∧
      final.store server () = req ∧
      ∀ role, final.net role = .nil := by
  let s₁ := store[⟨server, cell⟩ := req]
  let s₂ := s₁[⟨client, cell⟩ := resp]
  have heval1 : Mech.LocalSig.Expr.Eval (store client) (.var cell) req := by
    rw [← hreq]
    exact .var cell
  have step1 : StraightLine.Step.Enabled (SelLabel := Empty)
      (.com client (.var cell) server cell distinct) store (.com client server req) s₁ :=
    .com distinct heval1 rfl rfl
  have heval2 : Mech.LocalSig.Expr.Eval (s₁ server) (.call rel (.var cell)) resp :=
    .call (.var cell) (by simpa [s₁] using allowed)
  have step2 : StraightLine.Step.Enabled (SelLabel := Empty)
      (.com server (.call rel (.var cell)) client cell distinct.symm) s₁
      (.com server client resp) s₂ :=
    .com distinct.symm heval2 rfl rfl
  refine ⟨⟨StraightLine.endpoint [], s₂⟩,
    StraightLine.trace_sound (.cons step1 (.cons step2 (.nil s₂))), ?_, ?_, fun _ => rfl⟩
  · change (s₂ client).read cell = resp
    simp [s₂]
  · change (s₂ server).read cell = req
    simp [s₂, s₁, distinct.symm]

/-- From the initial request-reply network, the only possible transition
delivers the client's cell to the server. -/
public theorem only_request {Role Val : Type} [DecidableEq Role]
    (client server : Role) (distinct : client ≠ server) (rel : Val → Val → Prop)
    {store : (sig Role Val).Store} {l : Cfg.TrLabel.{0} Role Empty}
    {next : Cfg Role (sig Role Val) Empty Empty}
    (step : (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).Tr
      ⟨endpoints client server distinct rel, store⟩ l next) :
    l = .com client server (store client ()) ∧
      next = ⟨StraightLine.endpoint
          [.com server (.call rel (.var cell)) client cell distinct.symm],
        store[⟨server, cell⟩ := store client ()]⟩ := by
  obtain ⟨enabled, net⟩ := StraightLine.head_only (touches_client client server distinct rel) step
  cases enabled with
  | com _ eval hl hstore =>
    obtain rfl := eval_cell eval
    exact ⟨hl, cfg_eq net hstore⟩

/-- From the reply-pending network, the only possible transition delivers a
reply related to the server's stored cell and terminates both endpoints. -/
public theorem only_response {Role Val : Type} [DecidableEq Role]
    (client server : Role) (distinct : client ≠ server) (rel : Val → Val → Prop)
    {store : (sig Role Val).Store} {l : Cfg.TrLabel.{0} Role Empty}
    {next : Cfg Role (sig Role Val) Empty Empty}
    (step : (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).Tr
      ⟨StraightLine.endpoint [.com server (.call rel (.var cell)) client cell distinct.symm], store⟩
      l next) :
    ∃ resp, rel (store server ()) resp ∧
      l = .com server client resp ∧
      next = ⟨fun _ => .nil, store[⟨client, cell⟩ := resp]⟩ := by
  have touches : ∀ s ∈ [StraightLine.Step.com (S := sig Role Val) (SelLabel := Empty)
      server (.call rel (.var cell)) client cell distinct.symm],
      s.Touches client := by
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact .inr rfl
  obtain ⟨enabled, net⟩ := StraightLine.head_only touches step
  cases enabled with
  | com _ eval hl hstore =>
    rw [Mech.LocalSig.Expr.Eval.call_iff] at eval
    obtain ⟨arg, harg, hrel⟩ := eval
    obtain rfl := eval_cell harg
    exact ⟨_, hrel, hl, cfg_eq net hstore⟩

/-- Reading every input as a client-to-server request reaches the reply-pending
phase exactly for the single retained request. -/
public theorem request_trace_iff {Role Val Input : Type} [DecidableEq Role]
    (client server : Role) (distinct : client ≠ server) (rel : Val → Val → Prop)
    (encode : Input → Val) (encode_inj : Function.Injective encode)
    {reqInput : Input} {store : (sig Role Val).Store}
    (hreq : store client () = encode reqInput) (messages : Array Input) :
    (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).MTr
      ⟨endpoints client server distinct rel, store⟩
      (messages.toList.map fun q => .com client server (encode q))
      ⟨StraightLine.endpoint [.com server (.call rel (.var cell)) client cell distinct.symm],
        store[⟨server, cell⟩ := encode reqInput]⟩ ↔
    messages = #[reqInput] := by
  constructor
  · intro run
    obtain ⟨items⟩ := messages
    cases items with
    | nil =>
      have heq := LTS.MTr.nil_eq _ run
      have hclient := congrArg (fun c => c.net client) heq
      simp [endpoints, steps, StraightLine.endpoint, StraightLine.Step.project, distinct.symm] at hclient
    | cons q tail =>
      cases tail with
      | nil =>
        obtain ⟨prior, _, eq, gt, _⟩ :=
          StraightLine.trace_residual (touches_client client server distinct rel) run
        rcases prior with _ | ⟨s₁, _ | _⟩
        · cases gt
        · cases gt with
          | cons enabled restGt =>
            cases restGt
            simp only [steps, List.cons_append, List.nil_append, List.cons.injEq] at eq
            obtain ⟨rfl, _⟩ := eq
            cases enabled with
            | com _ eval hl _ =>
              have hval := eval_cell eval
              rw [hreq] at hval
              simp only [Cfg.TrLabel.com.injEq, heq_eq_eq, true_and] at hl
              have hq : q = reqInput := encode_inj (hl.trans hval)
              subst hq
              rfl
        · cases gt with
          | cons _ restGt => cases restGt
      | cons q₂ tail₂ =>
        obtain ⟨prior, _, eq, gt, _⟩ :=
          StraightLine.trace_residual (touches_client client server distinct rel) run
        rcases prior with _ | ⟨s₁, _ | ⟨s₂, _ | _⟩⟩
        · cases gt
        · cases gt with | cons _ restGt => cases restGt
        · simp only [steps, List.cons_append, List.nil_append, List.cons.injEq] at eq
          obtain ⟨rfl, rfl, _⟩ := eq
          cases gt with
          | cons _ restGt =>
            cases restGt with
            | cons enabled2 _ =>
              cases enabled2 with
              | com d _ hl _ =>
                cases hl
                exact absurd rfl d
        · simp [steps] at eq
  · rintro rfl
    have heval : Mech.LocalSig.Expr.Eval (store client) (.var cell) (encode reqInput) := by
      rw [← hreq]
      exact .var cell
    have step1 : StraightLine.Step.Enabled (SelLabel := Empty)
        (.com client (.var cell) server cell distinct) store (.com client server (encode reqInput))
        (store[⟨server, cell⟩ := encode reqInput]) :=
      .com distinct heval rfl rfl
    exact .stepL (StraightLine.head_step step1) .refl

/-- Every terminated run exchanges the client's request and a related reply. -/
public theorem completed_trace {Role Val : Type} [DecidableEq Role]
    (client server : Role) (distinct : client ≠ server) (rel : Val → Val → Prop)
    {req : Val} {store : (sig Role Val).Store} (hreq : store client () = req)
    {events : List (Cfg.TrLabel.{0} Role Empty)}
    {final : Cfg Role (sig Role Val) Empty Empty}
    (run : (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).MTr
      ⟨endpoints client server distinct rel, store⟩ events final)
    (done : ∀ role, final.net role = .nil) :
    ∃ resp, rel req resp ∧
      events = [.com client server req, .com server client resp] ∧
      final.store client () = resp ∧
      final.store server () = req := by
  have gt := StraightLine.trace_complete (touches_client client server distinct rel) run done
  cases gt with
    | cons enabled1 gt1 =>
      cases gt1 with
      | cons enabled2 gt2 =>
        cases gt2
        cases enabled1 with
        | com _ eval1 hl1 hs1 =>
          have h1 : _ = req := (eval_cell eval1).trans hreq
          cases enabled2 with
          | com _ eval2 hl2 hs2 =>
            rw [Mech.LocalSig.Expr.Eval.call_iff] at eval2
            obtain ⟨arg, harg, hrel⟩ := eval2
            have h2 := eval_cell harg
            have hserv : arg = req := by
              rw [h2, hs1, h1]
              change ((store[⟨server, cell⟩ := req] server).read cell) = req
              simp
            rw [hserv] at hrel
            refine ⟨_, hrel, by simp [hl1, hl2, h1], ?_, ?_⟩
            · change (final.store client).read cell = _
              simp [hs2]
            · change (final.store server).read cell = req
              simp [hs2, hs1, h1, distinct.symm]

/-- Completed request-reply delivery across arbitrary initial stores. -/
@[expose] public def DeliveredWith {Role Val : Type} [DecidableEq Role]
    (client server : Role) (distinct : client ≠ server) (rel : Val → Val → Prop)
    (mkStore : Val → Val → (sig Role Val).Store) (req resp : Val) : Prop :=
  ∀ old : Val, ∃ final events,
    (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).MTr
      ⟨endpoints client server distinct rel, mkStore req old⟩ events final ∧
    (∀ role, final.net role = .nil) ∧ final.store client () = resp

/-- Completed request-reply delivery coincides with the service reply relation. -/
public theorem deliveredWith_iff {Role Val : Type} [DecidableEq Role]
    (client server : Role) (distinct : client ≠ server) (rel : Val → Val → Prop)
    (mkStore : Val → Val → (sig Role Val).Store)
    (hclient : ∀ req old, mkStore req old client () = req)
    {req resp : Val} :
    DeliveredWith client server distinct rel mkStore req resp ↔ rel req resp := by
  constructor
  · intro delivery
    obtain ⟨_, _, run, done, heard⟩ := delivery req
    obtain ⟨_, hrel, _, hstored, _⟩ :=
      completed_trace client server distinct rel (hclient req req) run done
    exact (hstored.symm.trans heard) ▸ hrel
  · intro allowed old
    obtain ⟨final, run, hstored, _, done⟩ :=
      trace client server distinct rel allowed (mkStore req old) (hclient req old)
    exact ⟨final, _, run, done, hstored⟩

end Hydra.Sessions.RequestReplyChoreo
