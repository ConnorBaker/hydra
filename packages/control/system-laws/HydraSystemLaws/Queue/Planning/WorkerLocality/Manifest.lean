module

public import HydraPlanningFiles.Planning.LocalityFile
public import HydraPlanningLaws.Forecast.Locality.Coverage
public import HydraPlanningFiles.Planning.RecordingFile
public import HydraAdmission.RemoteEvaluationWork.Descriptor
public import HydraAdmission.RemoteEvaluationWork.NamedCapacity.InputQuote
public import HydraCompletionApi.ResourceReservation.Json
public import HydraEvaluationApi.InputQuote
import all HydraSystemLaws.Placement.Planning.RecordingFile.Trace
import all HydraPlanningFiles.Planning.LocalityFile
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity.InputQuote
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
import all HydraPlanning.Locality
import all HydraPlanning.Planning.LocalityFile
import all HydraPlanning.PhaseAdvice
import HydraFoundationProof.WP
import all Init.Data.Stream

/-! Interpret the protected locality file read by the scheduler. The live
worker RPC uses a separate path restricted to realization requests. -/

namespace Hydra.Controller.Planning.LocalityFile

open Hydra.Scheduler Hydra.Completion Lean
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption
local notation "Capture" => Offers UInt64 UInt64 String

private theorem success {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (done : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases done
  | ok a => exact ⟨_, rfl, done⟩

/-- The named queue requires a matching logical authority,
profile and launch binding. Physical store identity remains external. -/
public theorem evaluation_quote {descriptor : String} {value : Json} {cost : InputCost}
    (accepted : RemoteEvaluationWork.NamedCapacity.inputCost descriptor value = .ok cost) :
    ∃ named work, ∃ (quote : Hydra.Evaluator.InputQuote),
      ResourceReservation.Binding.decode descriptor = .ok named ∧
      RemoteEvaluationWork.Descriptor.decode named.work = .ok work ∧
      fromJson? value = .ok quote ∧ work.requiresAuthority = true ∧
      quote.authority = work.authority ∧ quote.profile = work.profile ∧
      quote.profileBinding = work.profileBinding ∧
      cost = ⟨quote.startedMs, quote.finishedMs, quote.transferBytes⟩ := by
  unfold RemoteEvaluationWork.NamedCapacity.inputCost at accepted
  obtain ⟨work, interpreted, accepted⟩ := success accepted
  unfold RemoteEvaluationWork.NamedCapacity.interpret at interpreted
  obtain ⟨named, decoded, parsed⟩ := success interpreted
  obtain ⟨quote, quoted, accepted⟩ := success accepted
  split at accepted
  · rename_i fields
    cases accepted
    simp only [Bool.and_eq_true, beq_iff_eq] at fields
    exact ⟨_, _, _, decoded, parsed, quoted, fields.1.1.1, fields.1.1.2, fields.1.2, fields.2, rfl⟩
  · cases accepted

/-- An explicit operator price or one checked input observation from the
named evaluation reader. The quote must finish by the first clock read. -/
@[expose] public def Price (input : Option InputReader) (origin ready : Nat) (descriptor : String)
    (row : Json) (kind : Hydra.Usage.PhaseProfile.Kind) (bytes : Nat) : Prop :=
  ∃ fields, row.getObj? = .ok fields ∧
    ((∃ value, fields.get? "evaluationInput" = none ∧ fields.get? "transferBytes" = some value ∧
      fromJson? value = .ok bytes) ∨
     ∃ value resolve cost, fields.get? "evaluationInput" = some value ∧
       fields.get? "transferBytes" = none ∧ input = some resolve ∧ kind = .evaluation ∧
       resolve descriptor value = .ok cost ∧ origin ≤ cost.startedMs ∧
       cost.startedMs ≤ cost.finishedMs ∧ cost.finishedMs ≤ ready ∧ bytes = cost.transferBytes)

/-- For the installed named reader an evaluation input field fixes both
the source of the price and its measurement interval. The enclosing
manifest row independently binds the operation and claimant. -/
public theorem Price.named {origin ready descriptor row kind bytes fields value}
    (price : Price (some RemoteEvaluationWork.NamedCapacity.inputCost) origin ready descriptor row kind bytes)
    (object : row.getObj? = .ok fields) (typed : fields.get? "evaluationInput" = some value) :
    kind = .evaluation ∧ fields.get? "transferBytes" = none ∧
    ∃ named work, ∃ quote : Hydra.Evaluator.InputQuote,
      ResourceReservation.Binding.decode descriptor = .ok named ∧
      RemoteEvaluationWork.Descriptor.decode named.work = .ok work ∧
      fromJson? value = .ok quote ∧ work.requiresAuthority = true ∧
      quote.authority = work.authority ∧ quote.profile = work.profile ∧
      quote.profileBinding = work.profileBinding ∧ origin ≤ quote.startedMs ∧
      quote.startedMs ≤ quote.finishedMs ∧ quote.finishedMs ≤ ready ∧ bytes = quote.transferBytes := by
  obtain ⟨obj, parsed, cases⟩ := price
  cases (Except.ok.inj (parsed.symm.trans object))
  rcases cases with ⟨_, missing, _⟩ | ⟨_, _, _, read, exclusive, reader, eval, ok, low, ordered, high, eq⟩
  · rw [missing] at typed
    contradiction
  cases (Option.some.inj (read.symm.trans typed))
  cases reader
  obtain ⟨_, _, _, decoded, named, quote, requires, journal, profile, binding, rfl⟩ := evaluation_quote ok
  exact ⟨eval, exclusive, _, _, _, decoded, named, quote, requires, journal, profile, binding, low, ordered, high, eq⟩

private theorem Price.later {input origin ready descriptor row kind bytes finish}
    (price : Price input origin ready descriptor row kind bytes) (le : ready ≤ finish) :
    Price input origin finish descriptor row kind bytes := by
  obtain ⟨fields, obj, cases⟩ := price
  refine ⟨_, obj, cases.imp_right ?_⟩
  rintro ⟨value, resolve, cost, ev, tr, found, k, ok, since, ordered, done, eq⟩
  exact ⟨_, _, _, ev, tr, found, k, ok, since, ordered, done.trans le, eq⟩

private abbrev State := Nat × Std.HashMap (String × String) (Cost × Nat) × Subarray Json

private theorem collect {calls : List RecordingFile.Expected} {init out : State}
    {step : RecordingFile.Expected → State → Except String (ForInStep State)}
    {origin : Nat} {input : Option InputReader}
    (decoded : init.2.2.toList.mapM fromJson? = .ok calls)
    (done : forIn calls init step = .ok out)
    (each : ∀ call a row rest next, Std.Stream.next? a.2.2 = some (row, rest) →
      step call a = .ok next → ∃ ready cost bytes,
        a.1 ≤ ready ∧ fromJson? row = .ok cost ∧ Price input origin ready call.descriptor row cost.kind bytes ∧
        next = .yield (ready, a.2.1.insert (call.request, call.alternative) (cost, bytes), rest)) :
    init.1 ≤ out.1 ∧ ∀ key cost bytes, out.2.1[key]? = some (cost, bytes) →
      init.2.1[key]? = some (cost, bytes) ∨ ∃ call ∈ calls, ∃ row ∈ init.2.2.toList,
        fromJson? row = .ok call ∧ key = (call.request, call.alternative) ∧
        fromJson? row = .ok cost ∧ Price input origin out.1 call.descriptor row cost.kind bytes := by
  induction calls generalizing init with
  | nil =>
    rw [List.forIn_nil] at done
    cases done
    exact ⟨le_rfl, fun _ _ _ hit => .inl hit⟩
  | cons call calls ih =>
    obtain ⟨row, rest, front, eq⟩ := RecordingFile.uncons init.2.2 (by
      intro empty; rw [empty, List.mapM_nil] at decoded; cases decoded)
    rw [eq, List.mapM_cons] at decoded
    obtain ⟨item, parsed, decoded⟩ := success decoded
    obtain ⟨tail, more, decoded⟩ := success decoded
    cases decoded
    rw [List.forIn_cons] at done
    obtain ⟨next, first, done⟩ := success done
    obtain ⟨ready, cost, bytes, le, found, price, rfl⟩ := each _ _ _ _ _ front first
    obtain ⟨later, fromTail⟩ := ih (init := (_, _, rest)) more done
    refine ⟨le.trans later, ?_⟩
    intro key c b hit
    rcases fromTail _ _ _ hit with old | ⟨other, member, r, belongs, info⟩
    · dsimp only at old
      rw [Std.HashMap.getElem?_insert] at old
      split at old
      · rename_i same
        cases old
        exact .inr ⟨_, .head _, row, by simp [eq], parsed, (eq_of_beq same).symm, found, price.later later⟩
      · exact .inl old
    · exact .inr ⟨other, .tail _ member, r, by simp [eq, belongs], info⟩

private theorem cost_fields {row : Json} {cost : Cost} (ok : fromJson? row = .ok cost) :
    row.getObjValAs? String "machine" = .ok cost.machine ∧
    row.getObjValAs? Hydra.Usage.PhaseProfile.Kind "kind" = .ok cost.kind := by
  change instFromJsonCost.fromJson _ = _ at ok
  unfold instFromJsonCost.fromJson at ok
  cases m : row.getObjValAs? String "machine" <;> rw [m] at ok
  · cases ok
  cases k : row.getObjValAs? Hydra.Usage.PhaseProfile.Kind "kind" <;> rw [k] at ok <;> cases ok
  exact ⟨rfl, rfl⟩

/-- One estimate hit supplies a listed row for that offer and a call
whose operation, claimant and descriptor agree with the local capture. -/
@[expose] public def Listed (input : Option InputReader) (offers : Capture) (rows : Array Json)
    (origin ready : Nat) (choice : Snapshot.Selection) (bytes : Nat) : Prop :=
  let kind : Hydra.Usage.PhaseProfile.Kind := match choice.kind with
    | .evaluation => .evaluation
    | .realization => .realization
  ∃ row ∈ rows, ∃ entry : RecordingFile.Expected, ∃ call,
    fromJson? row = .ok entry ∧ entry.request = choice.requestId ∧
    entry.alternative = choice.alternative.id ∧
    offers.callFor entry.request entry.alternative = some call ∧ call.val.request.expected = none ∧
    toString call.val.operation = entry.operation ∧ toString call.val.request.claimant = entry.claimant ∧
    call.val.request.descriptor = entry.descriptor ∧
    row.getObjValAs? String "machine" = .ok choice.alternative.machine ∧
    row.getObjValAs? Hydra.Usage.PhaseProfile.Kind "kind" = .ok kind ∧
    Price input origin ready entry.descriptor row kind bytes

variable {input : Option InputReader} {offers : Capture} {pool : String}
    {authority : LedgerLineage} {raw : Json} {validity : ForecastGuard} {estimate : Locality.Estimate}

private theorem sameKind {a b : Hydra.Usage.PhaseProfile.Kind} (eq : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases eq

private theorem read_spec
    (readOk : read input raw authority pool offers = .ok (validity, estimate)) :
    ∃ guard origin ready stop rows,
      ForecastGuard.parse raw = .ok guard ∧ guard.snapshotId = some offers.snapshot.id ∧
      guard.originMs = some origin ∧ guard.validUntilMs = some stop ∧
      raw.getObjValAs? String "domain" = .ok authority.domain ∧
      raw.getObjValAs? String "ledger" = .ok authority.identity ∧
      raw.getObjValAs? String "pool" = .ok pool ∧
      raw.getObjValAs? (Array Json) "offers" = .ok rows ∧
      validity = { guard with originMs := some ready } ∧ origin ≤ ready ∧
      ∀ choice bytes, estimate choice = some bytes → Listed input offers rows origin ready choice bytes := by
  unfold read at readOk
  obtain ⟨guard, parsed, readOk⟩ := success readOk
  obtain ⟨rows, listed, readOk⟩ := success readOk
  obtain ⟨calls, mapped, readOk⟩ := success readOk
  obtain ⟨domain, named, readOk⟩ := success readOk
  obtain ⟨ledger, identity, readOk⟩ := success readOk
  obtain ⟨key, configured, readOk⟩ := success readOk
  dsimp only at readOk
  split at readOk
  case isFalse => cases readOk
  rename_i matched
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists, and_assoc] at matched
  obtain ⟨hd, hl, hp, snapshot, ⟨stop, expires⟩, bound⟩ := matched
  rw [hd] at named
  rw [hl] at identity
  rw [hp] at configured
  split at readOk
  case h_2 => cases readOk
  rename_i origin start
  obtain ⟨state, loop, result⟩ := success readOk
  cases result
  rw [Array.mapM_eq_mapM_toList] at mapped
  cases decoded : rows.toList.mapM (fromJson? (α := RecordingFile.Expected)) <;> rw [decoded] at mapped
  · cases mapped
  cases mapped
  rw [← Array.forIn_toList, List.toList_toArray] at loop
  have stream : (Std.ToStream.toStream rows : Subarray Json).toList = rows.toList := by
    simp [Std.ToStream.toStream, Std.Rii.Sliceable.mkSlice, Subarray.toList_eq_drop_take]
  have collected := collect (input := input) (origin := origin) (by rw [stream]; exact decoded) loop
  have priced := collected (by
    intro call a row rest next front step
    rw [front] at step
    dsimp only at step
    split at step
    case isTrue => cases step
    obtain ⟨cost, parsedCost, step⟩ := success step
    obtain ⟨fields, obj, step⟩ := success step
    split at step
    · rename_i value ev tr
      obtain ⟨bytes, explicit, returned⟩ := success step
      cases returned
      exact ⟨_, _, _, le_rfl, parsedCost, ⟨_, obj, .inl ⟨_, ev, tr, explicit⟩⟩, rfl⟩
    · rename_i value ev tr
      split at step
      case h_2 => cases step
      split at step
      case isFalse => cases step
      rename_i evaluation
      obtain ⟨observed, resolved, step⟩ := success step
      split at step
      case isFalse => cases step
      rename_i ordered
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ordered
      cases step
      exact ⟨_, _, _, le_max_left _ _, parsedCost, ⟨_, obj, .inr ⟨_, _, _, ev, tr, rfl,
        sameKind evaluation, resolved, ordered.1, ordered.2, le_max_right _ _, rfl⟩⟩, rfl⟩
    · cases step)
  refine ⟨_, _, _, _, _, parsed, snapshot, start, expires, named, identity, configured, listed, rfl, priced.1, ?_⟩
  intro choice bytes hit
  simp only [bind, Option.bind_eq_some_iff] at hit
  obtain ⟨⟨cost, amount⟩, found, hit⟩ := hit
  obtain ⟨_, accepted, eq⟩ := hit
  cases eq
  simp at accepted
  rcases priced.2 _ _ _ found with old | ⟨call, mem, row, belongs, decodedCall, eq, decodedCost, price⟩
  · simp at old
  rw [stream] at belongs
  obtain ⟨grant, capture, fresh, operation, claimant, descriptor⟩ :=
    (RecordingFile.matchesCalls_iff _ _).mp bound call (by simpa using mem)
  obtain ⟨machine, kind⟩ := cost_fields decodedCost
  rw [accepted.1] at machine
  rw [sameKind accepted.2] at kind price
  exact ⟨row, by simpa using belongs, call, grant, decodedCall, (congrArg Prod.fst eq).symm,
    (congrArg Prod.snd eq).symm, capture, fresh, operation, claimant, descriptor, machine, kind, price⟩

variable {incumbent : Snapshot.Plan} {advice : PhaseAdvice.Advice offers.snapshot incumbent}
    {clock : IO Nat} {file : System.FilePath} {lineage : Option LedgerLineage}
    {planner : Snapshot → IO (Except String Snapshot.Plan)} {s t : Token}

private abbrev Returns {α : Type} (act : IO α) (s : Token) (x : α) (t : Token) : Prop :=
  act s = .ok x t

/-- A changed result requires an accepted reply to the actual projection. -/
private theorem accepted {grid : PhaseAdvice.Forecast}
    {comparison : PhaseAdvice.Comparison} {projected : Snapshot} {reply : Except String Snapshot.Plan}
    (prepared : PhaseAdvice.prepare offers.snapshot incumbent grid = .ok comparison)
    (sent : comparison.projection = some projected)
    (changed : (Locality.prefer estimate (.compared comparison ⟨grid, prepared⟩ reply.toOption)).result.1 ≠ incumbent) :
    ∃ plan, reply = .ok plan ∧ projected.validate plan = .ok () := by
  have same : comparison.incumbent = incumbent := by
    unfold PhaseAdvice.prepare at prepared
    split at prepared <;> cases prepared
    rfl
  suffices keep : PhaseAdvice.finish comparison reply.toOption ≠ comparison.incumbent by
    cases reply with
    | error => exact False.elim (keep (PhaseAdvice.finish_none comparison))
    | ok plan =>
      cases valid : projected.validate plan with
      | error message =>
        exact False.elim (keep (PhaseAdvice.finish_rejected comparison projected plan message sent valid))
      | ok => exact ⟨plan, rfl, valid⟩
  intro rejected
  apply changed
  unfold Locality.prefer
  dsimp only
  have eq : (PhaseAdvice.Advice.compared comparison ⟨grid, prepared⟩ reply.toOption).result.1 =
      incumbent := by
    unfold PhaseAdvice.Advice.result
    split
    · rfl
    · exact rejected.trans same
  split
  · rename_i reported
    exact False.elim ((PhaseAdvice.Advice.changed_iff _).mp reported eq)
  · exact eq

/-- The checked UTC window encloses the second planner call. The file
and parsed estimates belong to this local capture. Even the alternatives
which neither plan selected require a matching row for each chosen request. -/
@[expose] public def Compared (input : Option InputReader) (clock : IO Nat) (file : System.FilePath)
    (authority : LedgerLineage) (pool : String) (planner : Snapshot → IO (Except String Snapshot.Plan))
    (offers : Capture) (incumbent result : Snapshot.Plan) (s t : Token) : Prop :=
  ∃ text raw rows guard origin ready before after stop estimate grid comparison projected plan a b c d e,
    authority.verify s = .ok () a ∧ IO.FS.readFile file a = .ok text b ∧
    Json.parse text = .ok raw ∧ ForecastGuard.parse raw = .ok guard ∧
    guard.snapshotId = some offers.snapshot.id ∧ guard.originMs = some origin ∧
    guard.validUntilMs = some stop ∧ raw.getObjValAs? String "domain" = .ok authority.domain ∧
    raw.getObjValAs? String "ledger" = .ok authority.identity ∧ raw.getObjValAs? String "pool" = .ok pool ∧
    raw.getObjValAs? (Array Json) "offers" = .ok rows ∧
    (∀ choice bytes, estimate choice = some bytes → Listed input offers rows origin ready choice bytes) ∧
    (∀ chosen ∈ incumbent.selected,
      ∃ request, offers.snapshot.requests.find? (·.id == chosen.requestId) = some request ∧
        ∀ offer ∈ request.alternatives, ∃ bytes, estimate ⟨request.id, request.kind, offer⟩ = some bytes) ∧
    Locality.forecast estimate incumbent = some grid ∧
    ∃ prepared : PhaseAdvice.prepare offers.snapshot incumbent grid = .ok comparison,
      comparison.projection = some projected ∧ clock b = .ok before c ∧
      planner projected c = .ok (.ok plan) d ∧ authority.verify d = .ok () e ∧ clock e = .ok after t ∧
      origin ≤ ready ∧ ready ≤ before ∧ before ≤ after ∧ after < stop ∧
      projected.validate plan = .ok () ∧
      result = (Locality.prefer estimate (.compared comparison ⟨grid, prepared⟩ (some plan))).result.1 ∧
      result.selected.map Snapshot.Selection.requestId = incumbent.selected.map Snapshot.Selection.requestId ∧
      offers.snapshot.validate result = .ok () ∧
      ∃ old new, incumbent.selected.toList.mapM estimate = some old ∧
        result.selected.toList.mapM estimate = some new ∧ new.sum < old.sum

/-- An exception or missing price on a selected request blocks a change.
For a named evaluation, specialize the reader to `some RemoteEvaluationWork.NamedCapacity.inputCost`. -/
public theorem changed_manifest
    (run : refineWithInput input clock file lineage pool planner offers incumbent s = .ok advice t)
    (valid : offers.snapshot.validate incumbent = .ok ())
    (changed : advice.result.1 ≠ incumbent) :
    ∃ authority, lineage = some authority ∧
      Compared input clock file authority pool planner offers incumbent advice.result.1 s t := by
  have unavailable : advice ≠ .unavailable := by
    rintro rfl
    exact changed PhaseAdvice.Advice.unavailable_plan
  generalize action : refineWithInput input clock file lineage pool planner offers incumbent = io at run
  unfold refineWithInput at action
  dsimp only at action
  split at action
  · subst io; obtain ⟨hEq, _⟩ := eio_pure_ok run; cases hEq; exfalso; exact changed (by simp [PhaseAdvice.Advice.result])
  split at action
  swap
  · subst io; obtain ⟨hEq, _⟩ := eio_pure_ok run; cases hEq; contradiction
  rename_i authority
  subst io
  obtain ⟨_, _, attempted, finished⟩ := eio_bind_ok run
  obtain ⟨result, body, done⟩ := RecordingFile.caught attempted finished unavailable
  obtain ⟨_, a, verified, body⟩ := eio_bind_ok body
  obtain ⟨text, b, fileRead, body⟩ := eio_bind_ok body
  obtain ⟨raw, _, json, body⟩ := eio_bind_ok body
  obtain ⟨parse, rfl⟩ := RecordingFile.parsed json
  cases manifest : read input raw authority pool offers <;> rw [manifest] at body <;> dsimp only at body
  · cases (eio_pure_ok body).1; exact absurd done.symm unavailable
  rename_i record
  obtain ⟨validity, estimate⟩ := record
  dsimp only at body
  cases built : Locality.forecast estimate incumbent <;> rw [built] at body <;> dsimp only at body
  · cases (eio_pure_ok body).1; exact absurd done.symm unavailable
  rename_i grid
  change Returns _ b result t at body
  split at body
  · cases (eio_pure_ok body).1; exact absurd done.symm unavailable
  rename_i comparison prepared
  unfold Returns at body
  cases sent : comparison.projection <;> rw [sent] at body <;> dsimp only at body
  · cases (eio_pure_ok body).1; exact absurd done.symm unavailable
  rename_i projected
  obtain ⟨before, c, initial, body⟩ := eio_bind_ok body
  split at body
  case isFalse => cases (eio_pure_ok body).1; exact absurd done.symm unavailable
  rename_i start
  obtain ⟨reply, d, solved, body⟩ := eio_bind_ok body
  obtain ⟨_, e, again, body⟩ := eio_bind_ok body
  obtain ⟨after, f, final, body⟩ := eio_bind_ok body
  split at body
  case isFalse => cases (eio_pure_ok body).1; exact absurd done.symm unavailable
  rename_i finish
  obtain ⟨hEq, rfl⟩ := eio_pure_ok body
  cases hEq
  cases done
  obtain ⟨guard, origin, ready, stop, rows, parsed, snapshot, since, expiry, domain, identity, scope,
    listed, rfl, earlier, priced⟩ := read_spec manifest
  simp only [Bool.and_eq_true, decide_eq_true_eq] at finish
  obtain ⟨_, _, same, first, _⟩ := (ForecastGuard.accepts_expiring_iff { guard with originMs := some ready } _ _ _ expiry).mp start
  obtain ⟨_, _, _, _, late⟩ := (ForecastGuard.accepts_expiring_iff { guard with originMs := some ready } _ _ _ expiry).mp finish.2
  cases same
  obtain ⟨plan, rfl, admissible⟩ := accepted prepared sent changed
  obtain ⟨order, hard, cheaper⟩ := Locality.prefer_spec estimate
    (.compared comparison ⟨grid, prepared⟩ (some plan)) valid
  obtain ⟨old, new, was, now, less⟩ := cheaper changed
  obtain ⟨xs, prior, rfl⟩ := Locality.total_sum was
  obtain ⟨ys, next, rfl⟩ := Locality.total_sum now
  exact ⟨authority, rfl, text, raw, rows, guard, origin, ready, before, after, stop, estimate,
    grid, comparison, _, plan, a, b, c, d, e, verified, fileRead, parse, parsed, snapshot, since, expiry,
    domain, identity, scope, listed, priced, fun _ => Locality.coverage built prepared sent,
    built, prepared, sent, initial, solved, again, final, earlier, first, finish.1, late,
    admissible, rfl, order, hard, xs, ys, prior, next, less⟩

end Hydra.Controller.Planning.LocalityFile
