module

public import HydraQueueLaws.BuildIngress.Binding
import all HydraQueueLaws.BuildIngress.Binding
public import HydraCompletionApi.AuthorizedCompletion
public import HydraAdmission.LiveAdmission.Placement
import all HydraQueueLaws.BuildIngress.SQLite
import all HydraQueueSQLite.BuildIngress
import all HydraCompletionSQLite.ResourceReserved
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all Init.System.IO
import all HydraFoundation.EST
import all HydraQueue.DurableQueue.Capacity.Placements
import all HydraCompletionSQLite.History

/-! Trace an observed grant to one frozen named offer. SQL read fidelity
remains a premise of any interpretation as a durable grant. -/

namespace Hydra.Controller.BuildIngress.Session
open Hydra.Completion
local notation "Input" => Unit × UInt64 × GrantRecovery.Request UInt64 String
local notation "Output" => Unit × UInt64 × Option GrantRecovery.Result
local notation "World" => ST.Internal.Void IO.RealWorld

private theorem read_operations {f : Input → List String × Array Output → IO (ForInStep (List String × Array Output))}
    (step : ∀ req lines rows s t out, f req (lines, rows) s = .ok out t →
      ∃ tail result, out = .yield (tail, rows.push ((), req.2.1, result)))
    {xs : List Input} {lines rest : List String} {rows seen : Array Output} {s t : World}
    (loop : (forIn xs (lines, rows) f : IO _) s = .ok (rest, seen) t) :
    seen.toList.map (fun x => x.2.1) =
      rows.toList.map (fun x => x.2.1) ++ xs.map (fun x => x.2.1) := by
  induction xs generalizing lines rows s with
  | nil => rw [List.forIn_nil] at loop; cases loop; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨out, _, one, more⟩ := Hydra.EST.bind_ok.mp loop
    obtain ⟨_, _, rfl⟩ := step _ _ _ _ _ _ one
    simpa using ih more

private theorem singleton_page {sqlite database : System.FilePath}
    {lineage : Hydra.Completion.LedgerLineage} {identity binding : String}
    {key k : Key} {requests : Array Input} {s t : World}
    {entry : Hydra.Completion.Authorized.Entry} {g : Grant} {reads : List Output}
    (ok : ResourceReservedSQLite.decisionPage sqlite database lineage identity binding
      #[(key, requests)] (some SQLite.winner) s = .ok [(k, entry, some (some g), reads)] t) :
    k = key ∧ (∃ row a b, SQLite.winner key entry row a = .ok (some g) b) ∧
      reads.map (fun x => x.2.1) = requests.toList.map (fun x => x.2.1) := by
  unfold ResourceReservedSQLite.decisionPage at ok
  dsimp only at ok
  split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := Hydra.EST.bind_ok.mp ok; cases bad
  obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨reply, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
  generalize reply.splitOn "\n" = lines at ok
  cases lines
  · cases ok
  rename_i got lines
  dsimp only at ok
  split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := Hydra.EST.bind_ok.mp ok; cases bad
  obtain ⟨res, _, loop, done⟩ := Hydra.EST.bind_ok.mp ok
  rw [← Array.forIn_toList, List.forIn_cons] at loop
  obtain ⟨_, _, one, more⟩ := Hydra.EST.bind_ok.mp loop
  cases lines
  · obtain ⟨_, _, bad, _⟩ := Hydra.EST.bind_ok.mp one; cases bad
  rename_i line lines
  obtain ⟨e, _, _, read⟩ := Hydra.EST.bind_ok.mp one
  cases lines
  · obtain ⟨_, _, bad, _⟩ := Hydra.EST.bind_ok.mp read; cases bad
  rename_i row lines
  obtain ⟨decoded, _, win, read⟩ := Hydra.EST.bind_ok.mp read
  obtain ⟨⟨rest, seen⟩, _, readsLoop, final⟩ := Hydra.EST.bind_ok.mp read
  cases final
  dsimp only at more
  rw [List.forIn_nil] at more
  cases more
  dsimp only at done
  split at done
  case isFalse => obtain ⟨_, _, bad, _⟩ := Hydra.EST.bind_ok.mp done; cases bad
  cases done
  refine ⟨rfl, ⟨row, _, _, win⟩, ?_⟩
  rw [← Array.forIn_toList] at readsLoop
  have h := read_operations (by
    rintro ⟨⟨⟩, op, req⟩ (_|⟨hd, tl⟩) rows s t out ok
    · obtain ⟨_, _, bad, _⟩ := Hydra.EST.bind_ok.mp ok; cases bad
    · obtain ⟨result, _, _, final⟩ := Hydra.EST.bind_ok.mp ok
      cases final
      exact ⟨tl, result, rfl⟩) readsLoop
  simpa using h

private theorem winner_fields {key : Key} {entry : Authorized.Entry} {g : Grant} {row : String} {s t : World}
    (ok : SQLite.winner key entry row s = .ok (some g) t) :
    entry.assignment = some g.assignment ∧
      ∃ op who, row.splitOn ":" = [op, who, toString g.assignment, if g.chargeHeld then "1" else "0"] ∧
        RegistrationSql.decodeUInt64 op s = .ok g.operation t := by
  unfold SQLite.winner at ok
  split at ok
  · cases ok
  generalize eq : row.splitOn ":" = parts at ok
  rcases parts with _ | ⟨op, _ | ⟨who, _ | ⟨assigned, _ | ⟨held, _ | _⟩⟩⟩⟩ <;> try cases ok
  cases ha : entry.assignment with
  | none => rw [ha] at ok; cases ok
  | some a =>
    rw [ha] at ok
    dsimp only at ok
    split at ok
    case isFalse => obtain ⟨_, _, bad, _⟩ := Hydra.EST.bind_ok.mp ok; cases bad
    rename_i valid
    obtain ⟨_, _, decoded, done⟩ := Hydra.EST.bind_ok.mp ok
    cases done
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at valid
    obtain ⟨rfl, rfl | rfl⟩ := valid
    all_goals exact ⟨rfl, op, who, by simp, decoded⟩

private theorem matching_receipt {g : Grant} {reads : List Output}
    (found : reads.any (fun (_, op, r) =>
      op == g.operation && r == some (.recorded (.granted g.assignment)))) :
    ((), g.operation, some (.recorded (.granted g.assignment))) ∈ reads := by
  obtain ⟨⟨⟨⟩, op, r⟩, mem, h⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases r with _ | ⟨(_|_|_)⟩
  all_goals try cases h.2
  rename_i receipt
  cases receipt with
  | rejected => cases h.2
  | granted a =>
    have same : a = g.assignment := by
      have yes := h.2
      change (a == g.assignment) = true at yes
      exact eq_of_beq yes
    simpa [same, h.1] using mem

local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String

private def requestFor (p : Offer) : Input := ((), p.operation, ⟨p.claimant, none, p.descriptor⟩)

private theorem at_offer {g : Grant} {reads : List Output} {offers : Array Offer}
    (aligned : reads.map (fun x => x.2.1) =
      (offers.map requestFor).toList.map (fun x => x.2.1))
    (hit : ((), g.operation, some (.recorded (.granted g.assignment))) ∈ reads) :
    ∃ p ∈ offers, p.operation = g.operation ∧ ∃ i : Nat, offers[i]? = some p ∧
      reads[i]? = some ((), g.operation, some (GrantRecovery.Result.recorded (.granted g.assignment))) := by
  obtain ⟨i, hi, same⟩ := List.mem_iff_getElem.mp hit
  have eq := congrArg (·[i]?) aligned
  simp [List.getElem?_eq_getElem hi, same] at eq
  cases ho : offers[i]? with
  | none => simp [ho] at eq
  | some p =>
    refine ⟨p, Array.mem_of_getElem? ho, ?_, i, ho, ?_⟩
    · simpa [ho, requestFor] using eq
    · exact (List.getElem?_eq_getElem hi).trans (congrArg some same)

/-- The indexed placement and the corresponding receipt check in the same
invocation. This records the SQLite page result, without assuming that its
rows reflect one authorized history. -/
public def Compared (config : Lean.Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray)
    (entry : Authorized.Entry) (g : Grant) (p : Offer) (a b : World) : Prop :=
  ∃ db targets mid json offers evaluation realization suffix reads, ∃ i : Nat,
    Configured config scope service db targets ∧
    SQLite.lookup db id a = .ok (some (build, key, json)) mid ∧ Stored db build json bytes ∧
    (DurableQueue.Capacity.Mode.named db.limits).decodePlacements json = .ok offers ∧
    db.source.splitOn ":" = [evaluation, realization, suffix] ∧
    ResourceReservedSQLite.decisionPage db.sqlite db.queue.ledger
      (SQLiteHistory.atIdentity "hydra_resource_reserved" id.history db.sqlite db.queue.ledger)
      id.scope (evaluation ++ ":" ++ realization) #[(key, offers.map requestFor)]
      (some SQLite.winner) mid = .ok [(key, entry, some (some g), reads)] b ∧
    offers[i]? = some p ∧
    reads[i]? = some ((), g.operation, some (GrantRecovery.Result.recorded (.granted g.assignment)))

/-- A checked grant comes from the assignment of the returned entry. The
matching receipt is at the position of the named offer in the saved target. -/
public theorem grant_read {config scope service id expected key build decision g} {u v a b : World}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.observe id expected
      (.registered key build decision (some g)) a b) :
    ∃ bytes entry p, ObservedBy config scope service id build key bytes a ∧
      Compared config scope service id build key bytes entry g p a b ∧
      p.operation = g.operation ∧ entry.assignment = some g.assignment ∧ entry.observe = decision := by
  obtain ⟨db, targets, opened⟩ := selected configured
  have read := invoked.2
  rw [opened.2.1] at read
  change SQLite.observe db id expected a = _ at read
  unfold SQLite.observe at read
  obtain ⟨binding, mid, lookup, more⟩ := Hydra.EST.bind_ok.mp read
  rcases binding with _ | ⟨build', key', json⟩
  · cases more
  dsimp only at more
  split at more
  · cases more
  obtain ⟨offers, w, offered, more⟩ := Hydra.EST.bind_ok.mp more
  generalize decode : (DurableQueue.Capacity.Mode.named db.limits).decodePlacements json = answer at offered
  cases answer <;> cases offered
  generalize source : db.source.splitOn ":" = rows at more
  rcases rows with _ | ⟨evaluation, _ | ⟨realization, _ | ⟨suffix, _ | _⟩⟩⟩ <;> try cases more
  obtain ⟨result, _, pageRead, more⟩ := Hydra.EST.bind_ok.mp more
  rcases result with _ | ⟨⟨k, entry, _ | grant, reads⟩, _ | _⟩ <;> try cases more
  cases grant with
  | none => cases more
  | some grant =>
    dsimp only at more
    split at more
    · rename_i yes
      cases more
      obtain ⟨rfl, ⟨_, _, _, accepted⟩, aligned⟩ := singleton_page pageRead
      obtain ⟨assignment, _⟩ := winner_fields accepted
      have hit := matching_receipt yes
      obtain ⟨p, _, opSame, i, ip, ir⟩ := at_offer (offers := offers) aligned hit
      obtain ⟨bytes, stored⟩ := stored_lookup lookup
      exact ⟨bytes, entry, p, ⟨db, targets, mid, opened, json, lookup, stored⟩,
        ⟨db, targets, mid, json, offers, evaluation, realization, suffix, reads, i, opened,
          lookup, stored, decode, source, pageRead, ip, ir⟩, opSame, assignment, rfl⟩
    · obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp more
      cases thrown

end Hydra.Controller.BuildIngress.Session
