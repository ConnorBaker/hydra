module

public import HydraPlanningLaws.Forecast.Locality.Grouped.Minimum
public import HydraPlacementLaws.Planning.Binding
public import HydraQueueNixLaws.Planning.WorkerLocality.Grouped
public import HydraQueueNixLaws.Planning.WorkerLocality.Roster.Selection
public import HydraQueueNix.Planning.WorkerLocality.Roster
public import HydraFoundationProof.WP
import all HydraQueue.Planning.WorkerLocality.Roster
import all HydraQueueNix.Planning.WorkerLocality.Roster
import all HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import all HydraQueueNix.Planning.WorkerLocality
import all HydraQueueNixLaws.Planning.WorkerLocality.Roster.Selection
import all HydraPlanningLaws.Forecast.Locality.Grouped.Minimum
import HydraPlanning.PhaseAdvice

/-! Roster observation compatibility, timed readers, and bounded window execution laws. -/

namespace Hydra.Controller.Planning.WorkerLocality.Roster

open Hydra.Scheduler Hydra.Completion Locality.Grouped Snapshot
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Controller.Planning.WorkerLocality.Grouped (destination)
open Hydra.WP Std.WP

/-- Exactly when finite requirements per root and registration sets per
receiver explain the reported gaps. The witnesses need not be the actual
reference graph or the physical inventories. -/
public theorem compatible_iff (rows : Array Reply) :
    compatible rows = true ↔
      ∃ (required : String → Finset String) (registered : UInt64 → Finset String),
        ∀ row ∈ rows, (row.missing.toList.map Prod.fst).toFinset =
          required row.item.root \ registered row.item.grant.request.claimant := by
  simp only [compatible, Array.all_eq_true_iff_forall_mem, List.all_eq_true, ite_eq_right_iff,
    Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList,
    List.contains_iff_mem, List.mem_flatMap, Array.mem_toList_iff, List.mem_map, Prod.mk.injEq]
  constructor
  · intro consistent
    let seen := (rows.toList.flatMap names).toFinset
    let paths (f : Reply → Bool) := ((rows.toList.filter f).flatMap names).toFinset
    refine ⟨fun root => paths (·.item.root == root),
      fun k => seen \ paths (·.item.grant.request.claimant == k), fun row hr => ?_⟩
    ext p
    change p ∈ (names row).toFinset ↔ _
    simp only [paths, seen, List.mem_toFinset, List.mem_flatMap, List.mem_filter,
      Array.mem_toList_iff, beq_iff_eq, Finset.mem_sdiff]
    refine ⟨fun hp => ⟨⟨row, ⟨hr, rfl⟩, hp⟩, fun bad => bad.2 ⟨row, ⟨hr, rfl⟩, hp⟩⟩, ?_⟩
    rintro ⟨⟨source, ⟨hs, same⟩, hp⟩, absent⟩
    obtain ⟨other, ⟨ho, store⟩, missing⟩ := of_not_not fun no => absent ⟨⟨source, hs, hp⟩, no⟩
    exact consistent row hr source hs same p hp ⟨other, ho, p, missing, store, rfl⟩
  · rintro ⟨required, registered, agrees⟩ row hr source hs same p hp ⟨other, ho, _, missing, store, rfl⟩
    have mem (r : Reply) (h : r ∈ rows) (path : String) :
        path ∈ names r ↔ path ∈ required r.item.root ∧
          path ∉ registered r.item.grant.request.claimant := by
      rw [← Finset.mem_sdiff, ← agrees r h, List.mem_toFinset]; rfl
    rw [mem row hr, ← same, ← store]
    exact ⟨((mem source hs _).mp hp).1, ((mem other ho _).mp missing).2⟩

section
set_option experimental.vcgen true

variable {config : Config} {policy : Policy} {offers : Capture} {inc : Plan}
  {invocation cut : String} {q : Request} {r : Accepted q}

/-- A successful read came from this exact provider invocation in the
given monotonic comparison window. A missing reply cannot supply rows. -/
public theorem readTimed_some {clock : IO Nat} {provider : Provider} {start deadline : Nat}
    {s t : World} {after : Nat} (ok : readTimed clock provider q start deadline s = .ok (some (r, after)) t) :
    ∃ before a b, clock s = .ok before a ∧ provider q deadline a = .ok (some r.val) b ∧
      clock b = .ok after t ∧ start ≤ before ∧ before ≤ after ∧ after < deadline := by
  apply Triple.of_ok ok
  unfold readTimed
  vcgen
  all_goals subst_vars
  all_goals try grind
  · simp_all [check, Option.bind_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq]
    grind

/-- The optional check preserves the underlying call and its clock bounds.
The finite witnesses also give a pricing inventory for any interpretation
of the reported NAR lengths. -/
public theorem readTimed_commonSource {clock : IO Nat} {provider : Provider}
    {start deadline : Nat} {s t : World} {after : Nat}
    (ok : readTimed clock (commonSource provider) q start deadline s = .ok (some (r, after)) t) :
    (∃ before a b, clock s = .ok before a ∧ provider q deadline a = .ok (some r.val) b ∧
      clock b = .ok after t ∧ start ≤ before ∧ before ≤ after ∧ after < deadline) ∧
    ∃ (required : String → Finset String) (registered : UInt64 → Finset String),
      (∀ row ∈ r.val, (row.missing.toList.map Prod.fst).toFinset =
        required row.item.root \ registered row.item.grant.request.claimant) ∧
      ∀ size : String → Nat, (∀ row ∈ r.val, ∀ pair ∈ row.missing, pair.2 = size pair.1) →
        Agrees r ⟨fun k root => required root \ registered k, size⟩ := by
  obtain ⟨before, a, b, first, response, last, bounds⟩ := readTimed_some ok
  apply Triple.of_ok response
  unfold commonSource
  vcgen
  all_goals subst_vars
  all_goals try grind
  rename_i rows hIf hProv
  split at hIf <;> cases hIf
  rename_i hTest
  simp only [Bool.and_eq_true] at hTest
  obtain ⟨required, registered, gaps⟩ := (compatible_iff r.val).mp hTest.2
  exact ⟨required, registered, gaps, fun _ sizes row h => ⟨gaps row h, sizes row h⟩⟩

/-- The row-only reader has the same ordered observation and provider call. -/
public theorem read_some {clock : IO Nat} {provider : Provider} {start deadline : Nat}
    {s t : World} (ok : read clock provider q start deadline s = .ok (some r) t) :
    ∃ before after a b, clock s = .ok before a ∧ provider q deadline a = .ok (some r.val) b ∧
      clock b = .ok after t ∧ start ≤ before ∧ before ≤ after ∧ after < deadline := by
  apply Triple.of_ok ok
  unfold read
  vcgen
  subst_vars
  rename_i res u hTimed hMap
  rcases res with _ | ⟨rows, finish⟩ <;> cases hMap
  obtain ⟨before, seen⟩ := readTimed_some hTimed
  exact ⟨before, finish, seen⟩

end

/-- The bounded reference uses the exact hard capture which issued the
read. With a single inventory explaining every returned row, the winner
passes the unchanged hard proposal check and reports the least joint cost
for this ordered work. The caller still controls ties and admission. -/
public theorem minimum_checked {config : Config} {policy : Policy} {offers : Capture} {inc : Plan}
    {invocation cut : String} {q : Request} {r : Accepted q} {i : Inventory}
    {answer : Minimum} {budget : Nat}
    (made : request? config policy offers inc invocation cut = some q)
    (h : Agrees r i)
    (ok : minimum offers.snapshot (inc.selected.toList.map Selection.requestId)
      (observation offers r) budget = .ok answer) :
    q.scope.snapshot = offers.snapshot ∧
    (PhaseAdvice.checkProposal offers.snapshot inc answer.plan).map Subtype.val = some answer.plan ∧
    answer.bytes = i.cost (destination offers) answer.plan ∧
    ∀ p, Eligible offers.snapshot (inc.selected.toList.map Selection.requestId) p →
      answer.bytes ≤ i.cost (destination offers) p := by
  obtain ⟨_, _, _, _, win, bytes, least⟩ := minimum_ok ok
  refine ⟨congrArg Scope.snapshot (captured made r).1, ?_, bytes.trans (cost h (least _ win).1), ?_⟩
  · have eq : answer.plan.selected.map Selection.requestId = inc.selected.map Selection.requestId := by
      apply Array.toList_inj.mp
      simpa only [Array.toList_map] using win.1
    rw [PhaseAdvice.checkProposal_eq, ite_eq_left ⟨eq, win.2⟩]
  · intro p hp
    rw [← cost h (least p hp).1]
    exact (least p hp).2

section Window

variable {clock : IO Nat} {config : Config} {policy : Policy} {budget : Nat}
  {acquire : Acquire} {lineage : Option LedgerLineage} {pool : String}
  {planner : Snapshot → IO (Except String Plan)} {offers : Capture}
  {inc result : Plan} {s t : World} {window : Window}

/-- The provider returned the complete rows of this capture, in order.
The last check inside the window succeeds after pricing. -/
public def Priced (clock : IO Nat) (config : Config) (policy : Policy)
    (offers : Capture) (inc result : Plan) (budget : Nat) (window : Window)
    (opened deadline priced : Nat) (s t : World) : Prop :=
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
  apply Triple.of_ok done
  unfold priceWindow
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars
  all_goals try grind
  · rename_i q hMade u rows measured winner hChosen c hTick hFin _ hEq hRead hCur
    cases hEq
    obtain ⟨before, a, b, first, provided, last, lo, order, _⟩ := readTimed_some hRead
    have same := congrArg Scope.snapshot (captured hMade rows).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hFin
    refine ⟨q, rows, before, measured, a, b, u, c, hMade, first, provided, last, ?_,
      hTick, hCur, lo, order, hFin⟩
    unfold selectPlan
    rw [show q.scope.snapshot = offers.snapshot from same, built]
    exact hChosen

/-- Cleanup is invoked on the state left by the body, including refusal
and error. A cleanup error takes precedence over the body result. -/
public theorem Window.use_eq {α : Type} (w : Window) (body : IO α) (s : World) :
    w.use body s = match body s with
      | .ok a u => match w.release u with
        | .ok _ v => .ok a v
        | .error e v => .error e v
      | .error e u => match w.release u with
        | .ok _ v => .error e v
        | .error other v => .error other v := by
  unfold Window.use
  set_option experimental.vcgen true in
  cases hb : body s <;> cases hr : w.release _ <;> dsimp only <;> rw [hr] <;>
    first
    | exact EIO.tryFinally_ok_of hb hr
    | exact EIO.tryFinally_error_of hb hr
    | (apply Triple.error_of; vcgen <;> simp_all)

/-- A comparison that passed both ledger checks, released its acquired
window and was still timely at the final clock reading. -/
public def Compared (clock : IO Nat) (config : Config) (policy : Policy)
    (budget : Nat) (acquire : Acquire) (authority : LedgerLineage)
    (offers : Capture) (inc result : Plan) (s t : World) : Prop :=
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
  have nonempty : inc.selected.isEmpty = false := by
    by_contra! h
    exact changed (by simp [PhaseAdvice.Advice.result, h])
  apply Triple.of_ok ok
  unfold compareWindow
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars
  all_goals try exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  rename_i a hTick _ b hPin hLimit groups hBuilt c hBefore hTimely
    d w f plan priced' _ g hVer _ hLast hFin hAcq hUse
  obtain ⟨e, selected, released⟩ := EIO.tryFinally_ok hUse
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hTimely hFin
  rw [PhaseAdvice.Advice.direct_result plan nonempty] at changed ⊢
  split at changed <;> rename_i accepted
  · rw [ite_eq_left accepted]
    exact ⟨start, opened, w, priced', closed, a, b, c, d, e, f, g, hTick, hPin, hLimit,
      by simp [preflight, hBuilt], hBefore, hAcq, priced_ok hBuilt selected,
      released, hVer, hLast, hTimely.1, hFin⟩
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
  rw [eq] at chosen; cases chosen
  refine ⟨ok, tie, fun p eligible => ?_⟩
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
  apply Triple.of_ok ok
  unfold refine attempt
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars
  all_goals try (exfalso; apply changed; simp_all [PhaseAdvice.Advice.result]; done)
  exact ⟨_, rfl, compared_ok (by assumption) changed⟩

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

end Window

end Hydra.Controller.Planning.WorkerLocality.Roster
