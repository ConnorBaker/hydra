module

public import HydraElasticitySession.Protocol.WarmPool
import all HydraElasticitySession.Protocol.WarmPool
public import HydraElasticity.WarmPool.Fleet
import all HydraElasticity.WarmPool.Fleet
import HydraFoundationProof.WP
public import HydraElasticityLaws.Protocol.WarmPool

/-! Observations from independently scheduled, serial scaler lanes.
A lane tag records the task context of a protocol step, including replies
without a claimant. The states describe projected communication programs.
The lanes still share the same ledger. -/

namespace Hydra.Protocol.WarmPool.Fleet

open Cslib

variable {Lane : Type} [DecidableEq Lane]

/-- Retain just the communications attributable to one serial lane. -/
@[expose] public def inLane (i : Lane) (events : List (Lane × Label)) : List Label :=
  events.filterMap fun (j, label) => if i = j then some label else none

/-- One tagged rendezvous advances just that lane's projected roles. -/
@[expose] public def parallel (Lane : Type) : LTS (Lane → Configuration) (Lane × Label) where
  Tr x event y := network.Tr (x event.1) event.2 (y event.1) ∧
    ∀ j, j ≠ event.1 → y j = x j

variable {x y : Lane → Configuration} {events : List (Lane × Label)}

/-- A proposed interleaving is admitted exactly when each lane follows
the existing warm-pool network, including for unfinished turns. -/
public theorem run_iff :
    (parallel Lane).MTr x events y ↔
      ∀ i, network.MTr (x i) (inLane i events) (y i) := by
  constructor
  · intro run
    induction run with
    | refl => exact fun _ => .refl
    | @stepL a event b tail c step rest ih =>
      obtain ⟨i, label⟩ := event
      obtain ⟨move, same⟩ := step
      intro j
      by_cases h : j = i
      · subst j
        simpa [inLane] using LTS.MTr.stepL move (ih i)
      · simpa [inLane, h, same j h] using ih j
  · induction events generalizing x with
    | nil =>
      intro lanes
      have : x = y := by
        funext i
        have empty : network.MTr (x i) [] (y i) := lanes i
        exact LTS.MTr.nil_eq network empty
      rw [this]
      exact .refl
    | cons event tail ih =>
      obtain ⟨i, label⟩ := event
      intro lanes
      have first : network.MTr (x i) (label :: inLane i tail) (y i) := by
        simpa [inLane] using lanes i
      obtain ⟨mid, move, more⟩ := LTS.MTr.cons_iff.mp first
      refine .stepL (s2 := Function.update x i mid) ⟨?_, ?_⟩ (ih ?_)
      · simpa using move
      · intro j ne
        exact Function.update_of_ne ne _ _
      intro j
      by_cases h : j = i
      · subst j
        simpa using more
      · simpa [inLane, h, Function.update_of_ne h] using lanes j

variable (messages : Lane → List Message) (stores : Lane → Store)

/-- Start one network per lane on its ordered transcript. -/
@[expose] public def initial (messages : Lane → List Message) (stores : Lane → Store)
    (i : Lane) : Configuration := ⟨endpoint (messages i), stores i⟩

/-- Other lanes cannot make a lane skip an exchange. The suffix describes
its remaining local programs, including when another lane is blocked. -/
public theorem lane_prefix (run : (parallel Lane).MTr (initial messages stores) events y)
    (i : Lane) :
    ∃ prior rest, messages i = prior ++ rest ∧ inLane i events = prior.map Message.label ∧
      (y i).net = endpoint rest :=
  residual (run_iff.mp run i)

/-- All projected roles can terminate on this recording exactly when every
lane records its full transcript in order. No scheduling fairness is assumed. -/
public theorem complete_iff :
    (∃ final, (parallel Lane).MTr (initial messages stores) events final ∧
      ∀ i role, (final i).net role = .nil) ↔
    ∀ i, inLane i events = (messages i).map Message.label := by
  constructor
  · rintro ⟨final, run, done⟩ i
    exact completed_trace (run_iff.mp run i) (done i)
  · intro same
    choose final run done using fun i => trace (messages i) (stores i)
    exact ⟨final, run_iff.mpr (fun i => by rw [same i]; exact run i), done⟩

open Hydra.Controller.WarmPool Hydra.WP Std.WP
open Hydra.Controller.WarmPool.Fleet (State turn)

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem eioBindOk {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {u v : Token} (ok : (x >>= f) u = .ok b v) :
    ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
  apply Triple.of_ok ok
  vcgen
  subst_vars
  rename_i a w hx _ _ hf
  exact ⟨a, w, hx, hf⟩

private theorem eioPureEq {ε α : Type} {a b : α} {u v : Token}
    (ok : (pure a : EIO ε α) u = .ok b v) : a = b ∧ u = v :=
  Triple.of_ok ok (Triple.pure a fun _ hu ha ht => ⟨ha, hu.symm.trans ht⟩)

private theorem pure_run {α : Type} (a : α) (u : Token) :
    (pure a : IO α) u = .ok a u :=
  Triple.ok_of (Triple.pure a fun _ hu => ⟨rfl, hu⟩)

/-- A thrown pressure check has exactly the effect of absent advice
starting after the check's own effects. Reconciliation may itself fail. -/
public theorem turn_check_error {ledger : Ledger} {grace : Nat}
    {check : Pressure.Rule → Worker → Nat → IO (Nat × Option Nat)}
    {state : State} {rule : Pressure.Rule} {s u : Token} {error : IO.Error}
    (linked : state.descriptor.link = some rule)
    (failed : check rule state.descriptor.worker state.seen s = .error error u) :
    turn ledger grace check state s =
      turn ledger grace (fun _ _ seen => pure (seen, none)) state u := by
  unfold turn
  simp only [linked]
  have fallback : (tryCatch (check rule state.descriptor.worker state.seen)
      (fun _ => pure (state.seen, none)) : IO _) s = .ok (state.seen, none) u := by
    apply Triple.ok_of
    vcgen
    · rename_i h; rw [failed] at h; cases h
    · rename_i h; rw [failed] at h; cases h
    · rename_i h; rw [failed] at h; cases h; rfl
  have fallback2 : (tryCatch (pure (state.seen, (none : Option Nat)))
      (fun _ => pure (state.seen, (none : Option Nat))) : IO _) u = .ok (state.seen, none) u := by
    apply Triple.ok_of
    vcgen
  rw [EIO.bind_of_ok _ fallback, EIO.bind_of_ok _ fallback2]

/-- A turn retains its target and the consumed pressure watermark,
including on an uncertain reconciliation. Expose the exact invocation
to which the activation and contraction traces apply. -/
public theorem turn_result {ledger : Ledger} {grace : Nat}
    {check : Pressure.Rule → Worker → Nat → IO (Nat × Option Nat)}
    {state next : State} {hint : Option Nat} {result : Except IO.Error Action} {s t : Token}
    (ok : turn ledger grace check state s = .ok (next, hint, result) t) :
    let worker := state.descriptor.worker
    let pressure := match state.descriptor.link with
      | some rule => check rule worker state.seen
      | none => pure (state.seen, none)
    let call := reconcile ledger state.descriptor.provider grace IO.monoMsNow
      (Pressure.effective worker hint) state.idle
    next.descriptor = state.descriptor ∧ ∃ u,
      (pressure s = .ok (next.seen, hint) u ∨
        (∃ error, pressure s = .error error u) ∧ next.seen = state.seen ∧ hint = none) ∧
      match result with
      | .ok action => call u = .ok (next.idle, action) t
      | .error error => next.idle = none ∧ call u = .error error t := by
  unfold turn at ok
  dsimp only at ok ⊢
  let pressure := match state.descriptor.link with
    | some rule => check rule state.descriptor.worker state.seen
    | none => pure (state.seen, none)
  obtain ⟨⟨seen, signal⟩, u, read, rest⟩ := eioBindOk ok
  have observed : pressure s = .ok (seen, signal) u ∨
      (∃ error, pressure s = .error error u) ∧ seen = state.seen ∧ signal = none := by
    apply Triple.of_ok read
    vcgen
    · rename_i hLink _ _ _ hCall hEq hTok
      subst hTok; cases hEq; exact .inl (by simp [pressure, hLink, hCall])
    · rename_i hLink _ _ hErr hEq hTok
      subst hTok; cases hEq; exact .inr ⟨⟨_, by simp [pressure, hLink]; exact hErr⟩, rfl, rfl⟩
    · rename_i hLink hEq hTok
      subst hTok; cases hEq
      exact .inl (by simp [pressure, hLink, pure_run])
  dsimp only at rest
  change id _
  apply Triple.of_ok rest
  vcgen
  · dsimp only [id]; rename_i idle action _ hCall hEq hTok
    subst hTok; cases hEq; exact ⟨rfl, u, observed, hCall⟩
  · dsimp only [id]; rename_i error _ hCall hEq hTok
    subst hTok; cases hEq; exact ⟨rfl, u, observed, rfl, hCall⟩

end

/-- One projected turn finishes with every other lane still at its
initial program. This asserts no scheduler or provider progress. -/
@[expose] public def Alone (messages : Lane → List Message) (stores : Lane → Store)
    (i : Lane) (turn : List Message) : Prop :=
  ∃ final, (parallel Lane).MTr (initial (Function.update messages i turn) stores)
      (turn.map fun m => (i, m.label)) final ∧
    (∀ role, (final i).net role = .nil) ∧
    ∀ j, j ≠ i → final j = initial messages stores j

private theorem alone (i : Lane) (turn : List Message) :
    Alone messages stores i turn := by
  obtain ⟨done, run, stopped⟩ := trace turn (stores i)
  refine ⟨Function.update (initial messages stores) i done, run_iff.mpr ?_, ?_, ?_⟩
  · intro j
    by_cases same : j = i
    · subst j
      simpa [initial, inLane, List.filterMap_map, Function.comp_def] using run
    · simp [initial, inLane, List.filterMap_map, same, Function.update_of_ne,
        LTS.MTr.nil_iff]
  · simpa using stopped
  · intro j ne
    exact Function.update_of_ne ne _ _

/-- The projected activation of a successful turn needs no intervening
communication in other lanes. The version and serving instance come
from that turn's own provider observations. -/
public theorem activation_alone {ledger : Ledger} {grace : Nat}
    {check : Pressure.Rule → Worker → Nat → IO (Nat × Option Nat)}
    {state next : State} {hint : Option Nat} {s t : Token}
    (ok : turn ledger grace check state s = .ok (next, hint, .ok .activated) t)
    (i : Lane) :
    let worker := Pressure.effective state.descriptor.worker hint
    let provider := state.descriptor.provider
    ∃ demand now view fresh executor u v c w p q,
      ledger.observe worker.claimant u = .ok demand v ∧ (liftM IO.monoMsNow : IO Nat) v = .ok now c ∧
      provider.observe worker.claimant c = .ok view w ∧
      provider.set worker.claimant view.version true w = .ok () p ∧
      provider.observe worker.claimant p = .ok fresh q ∧
      fresh.desired = true ∧ fresh.version ≠ view.version ∧
      fresh.serving = some executor ∧ ledger.reopen worker.claimant executor q = .ok () t ∧
      Alone messages stores i (activation worker demand view fresh executor) := by
  obtain ⟨_, u, _, ran⟩ := turn_result ok
  obtain ⟨demand, now, view, fresh, v, c, w, p, q, read, tick, inspect, _, write, confirmed,
    desired, _, changed, executor, serving, reopened⟩ := activated ran
  exact ⟨demand, now, view, fresh, executor, u, v, c, w, p, q, read, tick,
    inspect, write, confirmed, desired, changed, serving,
    reopened, alone messages stores i _⟩

/-- Erasing attribution hides a swap of two close responses. The same
untagged communications admit opposite answers for the first lane. -/
public theorem crossed_closes (stores : Bool → Store) :
    let requests := [(true, (Message.close 19 1).label), (false, (Message.close 20 2).label)]
    let replies := fun i : Bool => [(i, (Message.closed true).label), (!i, (Message.closed false).label)]
    let programs := fun i : Bool => [Message.close (if i then 19 else 20) (if i then 1 else 2), .closed i]
    let completed := fun i => ∃ final,
      (parallel Bool).MTr (initial programs stores) (requests ++ replies i) final ∧
        ∀ lane role, (final lane).net role = .nil
    (requests ++ replies true).map Prod.snd = (requests ++ replies false).map Prod.snd ∧
      completed true ∧ ¬ completed false := by
  intro requests replies programs completed
  refine ⟨rfl, (complete_iff programs stores).mpr ?_, ?_⟩
  · intro i
    cases i <;> rfl
  · intro bad
    have conflict := (complete_iff programs stores).mp bad true
    change [(Message.close 19 1).label, (Message.closed false).label] =
      [(Message.close 19 1).label, (Message.closed true).label] at conflict
    cases conflict

end Hydra.Protocol.WarmPool.Fleet
