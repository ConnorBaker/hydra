module

public import HydraQueueNixLaws.Planning.WorkerLocality.Roster.Price
public import HydraPlacementLaws.Planning.Binding
import all HydraQueueNixLaws.Planning.WorkerLocality.Roster.Selection
import all HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import all HydraQueueNix.Planning.WorkerLocality
import all HydraPlanning.PhaseAdvice
import HydraFoundationProof.WP

/-! Relate the queue's runtime roster comparison to the exact provider
response, scoped release and minimum on the same captured alternatives. -/

namespace Hydra.Controller.Planning.WorkerLocality.Roster

open Hydra.Scheduler Hydra.Completion Locality.Grouped Snapshot
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Controller.Planning.WorkerLocality.Grouped (destination)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem tryCatch_ok {ε α : Type} {x : EIO ε α} {f : ε → EIO ε α} {a : α} {s t : Token} :
    (tryCatch x f) s = .ok a t ↔
      x s = .ok a t ∨ ∃ e u, x s = .error e u ∧ f e u = .ok a t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen <;> grind
  · rintro (hx | ⟨e, u, hx, hf⟩)
    · apply Triple.ok_of; vcgen <;> grind
    · apply Triple.ok_of; vcgen <;> grind

end

variable {clock : IO Nat} {config : Config} {policy : Policy} {budget : Nat}
  {acquire : Acquire} {lineage : Option LedgerLineage} {pool : String}
  {planner : Snapshot → IO (Except String Plan)} {offers : Capture}
  {inc result : Plan} {s t : Token} {window : Window}

/-- The provider returned the complete rows of this capture, in order.
The last check inside the window succeeds after pricing. -/
public def Priced (clock : IO Nat) (config : Config) (policy : Policy)
    (offers : Capture) (inc result : Plan) (budget : Nat) (window : Window)
    (opened deadline priced : Nat) (s t : Token) : Prop :=
  ∃ q, ∃ rows : Accepted q, ∃ before measured a b c d,
    request? config policy offers inc window.invocation window.cut = some q ∧
    clock s = .ok before a ∧ window.provider q deadline a = .ok (some rows.val) b ∧
    clock b = .ok measured c ∧ selectPlan rows inc config.maxOffers budget = some result ∧
    clock c = .ok priced d ∧ window.current d = .ok true t ∧
    opened ≤ before ∧ before ≤ measured ∧ measured ≤ priced ∧ priced < deadline

private theorem priced_ok {groups : Choices} {opened deadline priced : Nat}
    (built : choices offers.snapshot inc config.maxOffers budget = some groups)
    (done : priceWindow clock config policy offers inc groups window opened deadline s =
      .ok (some (result, priced)) t) :
    Priced clock config policy offers inc result budget window opened deadline priced s t := by
  unfold priceWindow at done
  cases made : request? config policy offers inc window.invocation window.cut <;> rw [made] at done
  case none => dsimp only at done; rw [pure_apply] at done; cases done
  rename_i q
  obtain ⟨response, c, read, done⟩ := bind_ok.mp done
  cases response with
  | none => dsimp only at done; rw [pure_apply] at done; cases done
  | some pair =>
    obtain ⟨rows, measured⟩ := pair
    dsimp only at done
    cases chosen : choose rows groups inc <;> rw [chosen] at done
    case none => dsimp only at done; rw [pure_apply] at done; cases done
    obtain ⟨_, d, tick, done⟩ := bind_ok.mp done
    split at done
    case isFalse => rw [pure_apply] at done; cases done
    rename_i timely
    obtain ⟨current, u, checked, done⟩ := bind_ok.mp done
    cases current <;> simp only [↓reduceIte, Bool.false_eq_true] at done <;>
      rw [pure_apply] at done <;> cases done
    obtain ⟨before, a, b, first, provided, last, lo, order, _⟩ := readTimed_some read
    have same := congrArg Scope.snapshot (captured made rows).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at timely
    refine ⟨q, rows, before, measured, a, b, c, d, made, first, provided, last, ?_,
      tick, checked, lo, order, timely⟩
    change q.scope.snapshot = offers.snapshot at same
    unfold selectPlan
    rw [same, built]
    exact chosen

/-- Cleanup is invoked on the state left by the body, including refusal
and error. A cleanup error takes precedence over the body result. -/
public theorem Window.use_eq {α : Type} (w : Window) (body : IO α) (s : Token) :
    w.use body s = match body s with
      | .ok a u => match w.release u with
        | .ok _ v => .ok a v
        | .error e v => .error e v
      | .error e u => match w.release u with
        | .ok _ v => .error e v
        | .error other v => .error other v := by
  unfold Window.use
  set_option experimental.vcgen true in
  cases hb : body s with
  | ok a u =>
    cases hr : w.release u with
    | ok b v => dsimp only; rw [hr]; dsimp only; apply Triple.ok_of; vcgen <;> simp_all
    | error e v => dsimp only; rw [hr]; dsimp only; apply Triple.error_of; vcgen <;> simp_all
  | error e u =>
    cases hr : w.release u with
    | ok b v => dsimp only; rw [hr]; dsimp only; apply Triple.error_of; vcgen <;> simp_all
    | error other v => dsimp only; rw [hr]; dsimp only; apply Triple.error_of; vcgen <;> simp_all

private theorem finally_ok {α : Type} {x : IO α} {a : α}
    (ok : window.use x s = .ok a t) : ∃ u, x s = .ok a u ∧ window.release u = .ok () t := by
  rw [Window.use_eq] at ok
  split at ok <;> split at ok <;> cases ok
  exact ⟨_, by assumption, by assumption⟩

/-- A comparison that passed both ledger checks, released its acquired
window and was still timely at the final clock reading. -/
public def Compared (clock : IO Nat) (config : Config) (policy : Policy)
    (budget : Nat) (acquire : Acquire) (authority : LedgerLineage)
    (offers : Capture) (inc result : Plan) (s t : Token) : Prop :=
  ∃ start opened window priced closed a b c d e f g,
    let deadline := start + config.timeoutMs
    clock s = .ok start a ∧ authority.verify a = .ok () b ∧
    inc.selected.size ≤ config.maxOffers ∧
    preflight offers.snapshot inc config.maxOffers budget ∧
    clock b = .ok opened c ∧ acquire deadline c = .ok (some window) d ∧
    Priced clock config policy offers inc result budget window opened deadline priced d e ∧
    window.release e = .ok () f ∧ authority.verify f = .ok () g ∧ clock g = .ok closed t ∧
    start ≤ opened ∧ priced ≤ closed ∧ closed < deadline

private theorem compared_ok {authority : LedgerLineage}
    {advice : PhaseAdvice.Advice offers.snapshot inc}
    (ok : compareWindow clock config policy budget acquire authority offers inc s = .ok advice t)
    (changed : advice.result.1 ≠ inc) :
    Compared clock config policy budget acquire authority offers inc advice.result.1 s t := by
  unfold compareWindow at ok
  obtain ⟨start, a, tick, ok⟩ := bind_ok.mp ok
  obtain ⟨_, b, pin, ok⟩ := bind_ok.mp ok
  split at ok
  case isFalse => rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  rename_i limit
  cases built : choices offers.snapshot inc config.maxOffers budget <;> rw [built] at ok
  case none => dsimp only at ok; rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  obtain ⟨opened, c, before, ok⟩ := bind_ok.mp ok
  split at ok
  case isFalse => rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  rename_i timely
  obtain ⟨acquired, d, openedWindow, ok⟩ := bind_ok.mp ok
  cases acquired with
  | none => dsimp only at ok; rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  | some w =>
    obtain ⟨answer, f, inside, ok⟩ := bind_ok.mp ok
    cases answer with
    | none => dsimp only at ok; rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    | some pair =>
      obtain ⟨plan, priced⟩ := pair
      obtain ⟨e, selected, released⟩ := finally_ok inside
      obtain ⟨_, g, verified, ok⟩ := bind_ok.mp ok
      obtain ⟨closed, _, last, ok⟩ := bind_ok.mp ok
      split at ok
      case isFalse => rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
      rename_i final
      rw [pure_apply] at ok
      cases ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at timely final
      have nonempty : inc.selected.isEmpty = false := by
        by_contra! h
        exact changed (by simp [PhaseAdvice.Advice.result, h])
      rw [PhaseAdvice.Advice.direct_result plan nonempty] at changed ⊢
      split at changed <;> rename_i accepted
      · rw [ite_eq_left accepted]
        exact ⟨start, opened, w, priced, closed, a, b, c, d, e, f, g, tick, pin, limit,
          by simp [preflight, built], before, openedWindow, priced_ok built selected,
          released, verified, last, timely.1, final⟩
      · exact False.elim (changed rfl)

private theorem selected_least {q : Request} (rows : Accepted q) {limit : Nat}
    (unique : (q.scope.snapshot.requests.toList.map Snapshot.Request.id).Nodup)
    (valid : q.scope.snapshot.validate inc = .ok ())
    (selected : selectPlan rows inc limit budget = some result)
    (value : Plan → Nat)
    (prices : ∀ p, Eligible q.scope.snapshot (inc.selected.toList.map Selection.requestId) p →
      planCost rows p = some (value p)) :
    Eligible q.scope.snapshot (inc.selected.toList.map Selection.requestId) result ∧
    (value result = value inc → result = inc) ∧
    ∀ p, Eligible q.scope.snapshot (inc.selected.toList.map Selection.requestId) p →
      value result ≤ value p := by
  let work := inc.selected.toList.map Selection.requestId
  have start : Eligible q.scope.snapshot work inc := ⟨rfl, valid⟩
  have priced : ∀ p, Eligible q.scope.snapshot work p → price rows p = some (value p) := prices
  obtain ⟨r, eq, ok, _, tie, optimal⟩ := sweep_minimum rows work value priced
    (stream q.scope.snapshot work) (ordered _ _) inc start
  unfold selectPlan at selected
  obtain ⟨groups, built, chosen⟩ := Option.bind_eq_some_iff.mp selected
  rw [groups_exact _ _ _ _ unique _ built, choose_eq, priced inc start] at chosen
  change (do let best ← sweep rows (stream q.scope.snapshot work) (inc, value inc)
             pure best.1) = some result at chosen
  rw [eq] at chosen
  cases chosen
  refine ⟨ok, tie, ?_⟩
  intro p eligible
  obtain ⟨xs, mem, same⟩ := complete _ _ _ eligible
  have bound := optimal xs mem
  rw [same] at bound
  exact bound eligible.2

/-- The actual response determines an optimum for every common inventory
explaining its rows. No separate reference run is needed. -/
public theorem Priced.least {opened deadline priced : Nat}
    (observed : Priced clock config policy offers inc result budget window opened deadline priced s t)
    (unique : (offers.snapshot.requests.toList.map Snapshot.Request.id).Nodup)
    (valid : offers.snapshot.validate inc = .ok ()) (changed : result ≠ inc) :
    ∃ q, ∃ rows : Accepted q, ∃ before measured a b c,
      request? config policy offers inc window.invocation window.cut = some q ∧
      clock s = .ok before a ∧ window.provider q deadline a = .ok (some rows.val) b ∧
      clock b = .ok measured c ∧ opened ≤ before ∧ before ≤ measured ∧ measured ≤ priced ∧
      ∀ i, Agrees rows i →
        let value := i.cost (destination offers)
        planCost rows result = some (value result) ∧ value result < value inc ∧
        ∀ p, Eligible offers.snapshot (inc.selected.toList.map Selection.requestId) p →
          value result ≤ value p := by
  obtain ⟨q, rows, before, measured, a, b, c, _, made, first, read, last, selected, _, _,
    lo, orderedTime, hi, _⟩ := observed
  refine ⟨q, rows, before, measured, a, b, c, made, first, read, last, lo, orderedTime, hi, ?_⟩
  intro i h value
  have hard : q.scope.snapshot = offers.snapshot := congrArg Scope.snapshot (captured made rows).1
  have prices : ∀ p, Eligible offers.snapshot (inc.selected.toList.map Selection.requestId) p →
      planCost rows p = some (value p) := fun _ hp => eligible_price made h unique hp
  have best := selected_least rows (by rwa [hard]) (by rwa [hard]) selected value (by rwa [hard])
  rw [hard] at best
  exact ⟨prices result best.1, lt_of_le_of_ne (best.2.2 inc ⟨rfl, valid⟩)
    (fun tie => changed (best.2.1 tie)), best.2.2⟩

/-- Failure of the provider, recheck, cleanup or either ledger verification
cannot explain a change of the incumbent. -/
public theorem refine_changed {advice : PhaseAdvice.Advice offers.snapshot inc}
    (ok : refine clock config policy budget acquire lineage pool planner offers inc s = .ok advice t)
    (changed : advice.result.1 ≠ inc) :
    ∃ authority, lineage = some authority ∧
      Compared clock config policy budget acquire authority offers inc advice.result.1 s t := by
  unfold refine attempt at ok
  split at ok
  · rw [pure_apply] at ok
    cases ok
    exact False.elim (changed (by simp [PhaseAdvice.Advice.result]))
  split at ok
  case isFalse => rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  split at ok
  case isTrue => rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  cases lineage with
  | none => dsimp only at ok; rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  | some authority =>
    rcases tryCatch_ok.mp ok with h | ⟨e, u, _, h⟩
    · exact ⟨authority, rfl, compared_ok h changed⟩
    · rw [pure_apply] at h
      cases h
      exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)

/-- At the queue boundary every proposal retains its captured call. If the
ordered placement differs, it came from one checked and released window. -/
public theorem candidates_trace {watch : Option (Observer UInt64 UInt64 String String)}
    {calls : Array (Hydra.GrantProposal.Call UInt64 UInt64 String)}
    (ok : (candidates offers planner watch
      (some (refine clock config policy budget acquire lineage pool planner)) s).val = .ok calls) :
    let first := if watch.isSome then (IO.monoMsNow s).state else s
    ∃ incumbent result u,
      planner offers.snapshot first = .ok (.ok incumbent) u ∧
      offers.snapshot.validate incumbent = .ok () ∧ offers.snapshot.validate result = .ok () ∧
      Planning.Bound offers result calls ∧
      (result = incumbent ∨ result ≠ incumbent ∧ ∃ authority t, lineage = some authority ∧
        Compared clock config policy budget acquire authority offers incumbent result u t) := by
  intro first
  obtain ⟨incumbent, result, u, solved, valid, hard, bound, _, advice, _, compared, samePlan⟩ :=
    candidates_bound ok
  refine ⟨incumbent, result, u, solved, valid, hard, bound, ?_⟩
  rw [← samePlan]
  by_cases same : advice.result.1 = incumbent
  · exact .inl same
  obtain ⟨authority, pin, trace⟩ := refine_changed compared same
  exact .inr ⟨same, authority, _, pin, trace⟩

end Hydra.Controller.Planning.WorkerLocality.Roster
