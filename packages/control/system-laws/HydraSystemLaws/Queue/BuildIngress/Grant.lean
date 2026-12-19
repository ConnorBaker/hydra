module

public import HydraSystemLaws.Queue.BuildIngress.Binding
import all HydraSystemLaws.Queue.BuildIngress.Binding
public import HydraCompletionApi.AuthorizedCompletion
public import HydraAdmission.LiveAdmission.Placement
import all HydraSystemLaws.Queue.BuildIngress.SQLite
import all HydraQueueSQLite.BuildIngress
import all HydraQueueSQLite.BuildIngress.Read
import all HydraCompletionSQLite.ResourceReserved
public import HydraAuthorityLaws.Execution.SuccessfulDispatch
import all HydraAuthorityLaws.Execution.SuccessfulDispatch
import all HydraWorkerLaws.WorkerDispatch.RecoveredReport
public import HydraWorker.ExecutionAuthority.CompletionHistory
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.Completion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import HydraFoundationProof.WP
import all HydraQueue.DurableQueue.Capacity.Placements
import all HydraCompletionSQLite.History
public import HydraAdmissionLaws.LiveAdmission

/-! Trace an observed grant to one frozen named offer. SQL read fidelity
remains a premise of any interpretation as a durable grant. -/

namespace Hydra.Controller.BuildIngress.Session
open Hydra.Completion
open Hydra.WP Std.WP
local notation "Input" => Unit × UInt64 × GrantRecovery.Request UInt64 String
local notation "Output" => Unit × UInt64 × Option GrantRecovery.Result
local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String
local notation "World" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : World}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : World}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {b : α} {s t : World}
    (h : IO.ofExcept x s = .ok b t) : x = .ok b ∧ s = t := by
  cases x with
  | error e =>
    exfalso
    apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen
    contradiction
  | ok a =>
    have ⟨h1, h2⟩ : a = b ∧ s = t := by
      apply Triple.of_ok h
      set_option experimental.vcgen true in vcgen
      · rename_i _ heq _ _; cases heq; assumption
      · assumption
    exact ⟨congrArg Except.ok h1, h2⟩

private theorem read_operations {f : Input → List String × Array Output → IO (ForInStep (List String × Array Output))}
    (step : ∀ req lines rows s t out, f req (lines, rows) s = .ok out t →
      ∃ tail result, out = .yield (tail, rows.push ((), req.2.1, result)))
    {xs : List Input} {lines rest : List String} {rows seen : Array Output} {s t : World}
    (loop : (forIn xs (lines, rows) f : IO _) s = .ok (rest, seen) t) :
    seen.toList.map (fun x => x.2.1) =
      rows.toList.map (fun x => x.2.1) ++ xs.map (fun x => x.2.1) := by
  induction xs generalizing lines rows s with
  | nil => rw [List.forIn_nil] at loop; obtain ⟨heq, _⟩ := eio_pure_ok loop; simp [(Prod.mk.inj heq).2]
  | cons x xs ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨out, _, one, more⟩ := eio_bind_ok loop
    obtain ⟨_, _, rfl⟩ := step _ _ _ _ _ _ one
    simpa using ih more

private theorem singleton_page {offers : Array Offer} {sqlite database : System.FilePath}
    {lineage : Hydra.Completion.LedgerLineage} {identity binding : String}
    {key k : Key} {requests : Array Input} {s t : World}
    {entry : Hydra.Completion.Authorized.Entry} {g : Option Grant} {reads : List Output}
    (ok : ResourceReservedSQLite.decisionPage sqlite database lineage identity binding
      #[(key, requests)] (some (SQLite.winner offers)) s = .ok [(k, entry, some g, reads)] t) :
    k = key ∧ (∃ row a b, SQLite.winner offers key entry row a = .ok g b) ∧
      reads.map (fun x => x.2.1) = requests.toList.map (fun x => x.2.1) := by
  unfold ResourceReservedSQLite.decisionPage at ok
  dsimp only at ok
  split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok; exact (eio_throw_ok bad).elim
  obtain ⟨_, _, _, ok⟩ := eio_bind_ok ok
  obtain ⟨reply, _, _, ok⟩ := eio_bind_ok ok
  generalize reply.splitOn "\n" = lines at ok
  cases lines
  · exact (eio_throw_ok ok).elim
  rename_i got lines
  dsimp only at ok
  split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok; exact (eio_throw_ok bad).elim
  obtain ⟨res, _, loop, done⟩ := eio_bind_ok ok
  rw [← Array.forIn_toList, List.forIn_cons] at loop
  obtain ⟨_, _, one, more⟩ := eio_bind_ok loop
  cases lines
  · obtain ⟨_, _, bad, _⟩ := eio_bind_ok one; exact (eio_throw_ok bad).elim
  rename_i line lines
  obtain ⟨e, _, _, read⟩ := eio_bind_ok one
  cases lines
  · obtain ⟨_, _, bad, _⟩ := eio_bind_ok read; exact (eio_throw_ok bad).elim
  rename_i row lines
  obtain ⟨decoded, _, win, read⟩ := eio_bind_ok read
  obtain ⟨⟨rest, seen⟩, _, readsLoop, final⟩ := eio_bind_ok read
  obtain ⟨heq, rfl⟩ := eio_pure_ok final
  cases heq
  dsimp only at more
  rw [List.forIn_nil] at more
  obtain ⟨heq, rfl⟩ := eio_pure_ok more
  cases heq
  dsimp only at done
  split at done
  case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok done; exact (eio_throw_ok bad).elim
  obtain ⟨heq, rfl⟩ := eio_pure_ok done
  cases heq
  refine ⟨rfl, ⟨row, _, _, win⟩, ?_⟩
  rw [← Array.forIn_toList] at readsLoop
  have h := read_operations (by
    rintro ⟨⟨⟩, op, req⟩ (_|⟨hd, tl⟩) rows s t out ok
    · obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok; exact (eio_throw_ok bad).elim
    · obtain ⟨result, _, _, final⟩ := eio_bind_ok ok
      obtain ⟨rfl, _⟩ := eio_pure_ok final
      exact ⟨tl, result, rfl⟩) readsLoop
  simpa using h

private theorem winner_fields {offers : Array Offer} {key : Key} {entry : Authorized.Entry} {g : Grant} {row : String} {s t : World}
    (ok : SQLite.winner offers key entry row s = .ok (some g) t) :
    entry.assignment = some g.assignment ∧
      ∃ op who, row.splitOn ":" = [op, who, toString g.assignment, if g.chargeHeld then "1" else "0"] ∧
        RegistrationSql.decodeUInt64 op s = .ok g.operation t ∧
        ∀ p ∈ offers, p.operation = g.operation → who = toString p.claimant := by
  unfold SQLite.winner at ok
  split at ok
  · cases (eio_pure_ok ok).1
  generalize eq : row.splitOn ":" = parts at ok
  rcases parts with _ | ⟨op, _ | ⟨who, _ | ⟨assigned, _ | ⟨held, _ | _⟩⟩⟩⟩ <;> try exact (eio_throw_ok ok).elim
  cases ha : entry.assignment with
  | none => rw [ha] at ok; exact (eio_throw_ok ok).elim
  | some a =>
    rw [ha] at ok
    dsimp only at ok
    split at ok
    case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok; exact (eio_throw_ok bad).elim
    rename_i valid
    obtain ⟨_, _, decoded, done⟩ := eio_bind_ok ok
    split at done
    case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok done; exact (eio_throw_ok bad).elim
    rename_i matched
    obtain ⟨heq, rfl⟩ := eio_pure_ok done
    cases heq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at valid
    obtain ⟨rfl, rfl | rfl⟩ := valid
    all_goals
      refine ⟨rfl, op, who, by simp, decoded, ?_⟩
      intro p mem eq
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
      simpa [eq] using Array.all_eq_true.mp matched i hi

private theorem matching_receipt {g : Grant} {reads : List Output}
    (found : reads.any (fun (_, op, r) =>
      op == g.operation && r == some (.recorded (.granted g.assignment)))) :
    ((), g.operation, some (.recorded (.granted g.assignment))) ∈ reads := by
  obtain ⟨⟨⟨⟩, op, r⟩, mem, h⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simpa [h.1, h.2] using mem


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

/-- The frozen placements and their complete decision page in one Observe call. -/
public def DecisionPage (config : Lean.Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray)
    (entry : Authorized.Entry) (g : Option Grant) (offers : Array Offer) (reads : List Output)
    (a b : World) : Prop :=
  ∃ db targets mid json evaluation realization suffix,
    Configured config scope service db targets ∧
    SQLite.lookup db id a = .ok (some (build, key, json)) mid ∧ Stored db build json bytes ∧
    (DurableQueue.Capacity.Mode.named db.limits).decodePlacements json = .ok offers ∧
    db.source.splitOn ":" = [evaluation, realization, suffix] ∧
    ResourceReservedSQLite.decisionPage db.sqlite db.queue.ledger
      (SQLiteHistory.atIdentity "hydra_resource_reserved" id.history db.sqlite db.queue.ledger)
      id.scope (evaluation ++ ":" ++ realization) #[(key, offers.map requestFor)]
      (some (SQLite.winner offers)) mid = .ok [(key, entry, some g, reads)] b

/-- The page including a winning grant. -/
public def GrantPage (config : Lean.Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray)
    (entry : Authorized.Entry) (g : Grant) (offers : Array Offer) (reads : List Output)
    (a b : World) : Prop :=
  DecisionPage config scope service id build key bytes entry (some g) offers reads a b

/-- The indexed placement and the corresponding receipt check in the same
invocation. This records the SQLite page result, without assuming that its
rows reflect one authorized history. -/
public def Compared (config : Lean.Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray)
    (entry : Authorized.Entry) (g : Grant) (p : Offer) (a b : World) : Prop :=
  ∃ offers reads, ∃ i : Nat,
    GrantPage config scope service id build key bytes entry g offers reads a b ∧
    offers[i]? = some p ∧
    reads[i]? = some ((), g.operation, some (GrantRecovery.Result.recorded (.granted g.assignment)))

/-- The checked row, including its claimant, assignment and charge. -/
public def WinnerRead (offers : Array Offer) (key : Key) (entry : Authorized.Entry)
    (g : Grant) (p : Offer) : Prop :=
  (∃ row s t, SQLite.winner offers key entry row s = .ok (some g) t) ∧
    ∀ row s t, SQLite.winner offers key entry row s = .ok (some g) t →
      ∃ op, row.splitOn ":" = [op, toString p.claimant, toString g.assignment,
        if g.chargeHeld then "1" else "0"] ∧
        RegistrationSql.decodeUInt64 op s = .ok g.operation t

/-- The winning row names the claimant of the very offer whose indexed
receipt matched, even when a different claimant holds another assignment. -/
public theorem Compared.claimant {config scope service id build key bytes entry g p a b}
    (comparison : Compared config scope service id build key bytes entry g p a b)
    (operation : p.operation = g.operation) :
    ∃ offers reads, GrantPage config scope service id build key bytes entry g offers reads a b ∧
      p ∈ offers ∧ WinnerRead offers key entry g p := by
  obtain ⟨offers, reads, i, page, indexed, _⟩ := comparison
  have mem := Array.mem_of_getElem? indexed
  refine ⟨offers, reads, page, mem, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ran⟩ := page
  refine ⟨(singleton_page ran).2.1, ?_⟩
  intro row s t checked
  obtain ⟨_, op, _, parts, decoded, matchesClaimant⟩ := winner_fields checked
  rw [matchesClaimant p mem operation] at parts
  exact ⟨op, parts, decoded⟩

/-- Every registered observation, including an unassigned one, reads the
decision and all indexed comparisons in one decisionPage transaction. -/
public theorem decision_read {config scope service id expected key build decision g} {u v a b : World}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.observe id expected
      (.registered key build decision g) a b) :
    ∃ bytes entry offers reads,
      DecisionPage config scope service id build key bytes entry g offers reads a b ∧
      entry.observe = decision ∧
      ∀ grant, g = some grant →
        ((), grant.operation, some (GrantRecovery.Result.recorded (.granted grant.assignment))) ∈ reads := by
  obtain ⟨db, targets, opened⟩ := selected configured
  have read := invoked.2
  rw [opened.2.1] at read
  change SQLite.observe db id expected a = _ at read
  unfold SQLite.observe at read
  obtain ⟨binding, mid, lookup, more⟩ := eio_bind_ok read
  rcases binding with _ | ⟨build', key', json⟩
  · cases (eio_pure_ok more).1
  dsimp only at more
  split at more
  · cases (eio_pure_ok more).1
  obtain ⟨offers, w, offered, more⟩ := eio_bind_ok more
  obtain ⟨hOffered, rfl⟩ := io_ofExcept_ok offered
  generalize decode : (DurableQueue.Capacity.Mode.named db.limits).decodePlacements json = answer at hOffered
  cases answer <;> cases hOffered
  generalize source : db.source.splitOn ":" = rows at more
  rcases rows with _ | ⟨evaluation, _ | ⟨realization, _ | ⟨suffix, _ | _⟩⟩⟩ <;> try exact (eio_throw_ok more).elim
  obtain ⟨result, _, pageRead, more⟩ := eio_bind_ok more
  rcases result with _ | ⟨⟨k, entry, _ | grant, reads⟩, _ | _⟩ <;> try exact (eio_throw_ok more).elim
  obtain ⟨rfl, _⟩ := singleton_page pageRead
  obtain ⟨bytes, stored⟩ := stored_lookup lookup
  cases grant with
  | none =>
    obtain ⟨heq, rfl⟩ := eio_pure_ok more
    cases heq
    exact ⟨bytes, entry, offers, reads, ⟨db, targets, mid, json, evaluation, realization, suffix,
      opened, lookup, stored, decode, source, pageRead⟩, rfl, by simp⟩
  | some grant =>
    dsimp only at more
    split at more
    · rename_i yes
      obtain ⟨heq, rfl⟩ := eio_pure_ok more
      cases heq
      refine ⟨bytes, entry, offers, reads, ⟨db, targets, mid, json, evaluation, realization, suffix,
        opened, lookup, stored, decode, source, pageRead⟩, rfl, ?_⟩
      intro _ eq
      cases eq
      exact matching_receipt yes
    · obtain ⟨_, _, thrown, _⟩ := eio_bind_ok more
      exact (eio_throw_ok thrown).elim

/-- A checked grant comes from the assignment of the returned entry. The
matching receipt is at the position of the named offer in the saved target. -/
public theorem grant_read {config scope service id expected key build decision g} {u v a b : World}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.observe id expected
      (.registered key build decision (some g)) a b) :
    ∃ bytes entry p, ObservedBy config scope service id build key bytes a ∧
      Compared config scope service id build key bytes entry g p a b ∧
      p.operation = g.operation ∧ entry.assignment = some g.assignment ∧ entry.observe = decision := by
  obtain ⟨bytes, entry, offers, reads, page, decisionEq, hit⟩ := decision_read configured invoked
  have ⟨db, targets, mid, json, _, _, _, opened, lookup, stored, _, _, ran⟩ := page
  obtain ⟨_, ⟨_, _, _, accepted⟩, aligned⟩ := singleton_page ran
  obtain ⟨assignment, _⟩ := winner_fields accepted
  obtain ⟨p, _, opSame, i, ip, ir⟩ := at_offer (offers := offers) aligned (hit g rfl)
  exact ⟨bytes, entry, p, ⟨db, targets, mid, opened, json, lookup, stored⟩,
    ⟨offers, reads, i, page, ip, ir⟩, opSame, assignment, decisionEq⟩

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String

/-- The authority and all indexed receipt reads reflect one cut of one ledger.
No assumption about its latest operation or about artifact availability. -/
@[expose] public def Reflects (config : Lean.Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray)
    (ledger : Ledger) (a b : World) : Prop :=
  ∀ entry g offers reads, GrantPage config scope service id build key bytes entry g offers reads a b →
    ledger.authority key = entry ∧
    reads = offers.toList.map fun p =>
      ((), p.operation, ledger.lookupGrantReceipt key p.operation ⟨p.claimant, none, p.descriptor⟩)

/-- One read transaction on a named grant authority. The held flag is
a separate observation and can change after a successful resolution. -/
public structure GrantCut where
  /-- The grant projection at the page read. -/
  ledger : Ledger
  /-- Current charge flag by key and operation. -/
  held : Key → UInt64 → Bool

/-- Project the worker history, including failed, repeated and replacement
grant requests, onto the authority queried by BuildIngress. -/
public theorem GrantCut.reachable {cut : GrantCut}
    {worker : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger}
    (history : Relation.ReflTransGen Hydra.Agent.ExecutionAuthority.CompletionHistory.Step .empty worker)
    (same : worker.authority = cut.ledger) :
    Relation.ReflTransGen GrantRecovery.State.Step .empty cut.ledger := by
  rw [← same]
  exact Hydra.Agent.ExecutionAuthority.CompletionHistory.grants history

/-- SQLite's comparison order. A different claimant takes precedence
over a different descriptor or a request for a replacement assignment. -/
private def comparison (record : GrantRecovery.Record UInt64 String) (p : Offer) :
    GrantRecovery.Result :=
  if record.request.claimant ≠ p.claimant then .claimantMismatch
  else if record.request.expected ≠ none ∨ record.request.descriptor ≠ p.descriptor then .conflict
  else .recorded record.receipt

private theorem compare_record (record : GrantRecovery.Record UInt64 String) (p : Offer) :
    comparison record p = record.classify ⟨p.claimant, none, p.descriptor⟩ := by
  obtain ⟨⟨who, expected, descriptor⟩, receipt⟩ := record
  simp only [comparison, GrantRecovery.Record.classify, GrantRecovery.Request.mk.injEq]
  split_ifs <;> grind

/-- Provider boundary for the SQL page. The winner's charge, request
entry and each scalar comparison read the same committed snapshot.
The provider need not establish row count or output operation order. -/
public def PageRows (config : Lean.Json) (scope : Scope) (service : Service)
    (id : Identity) (key : Key) (cut : GrantCut) (b : World) : Prop :=
  ∀ db targets mid evaluation realization suffix (offers : Array Offer)
      (entry : Authorized.Entry) (g : Option Grant) (reads : List Output),
    Configured config scope service db targets →
    db.source.splitOn ":" = [evaluation, realization, suffix] →
    ResourceReservedSQLite.decisionPage db.sqlite db.queue.ledger
      (SQLiteHistory.atIdentity "hydra_resource_reserved" id.history db.sqlite db.queue.ledger)
      id.scope (evaluation ++ ":" ++ realization) #[(key, offers.map requestFor)]
      (some (SQLite.winner offers)) mid = .ok [(key, entry, some g, reads)] b →
    cut.ledger.authority key = entry ∧
    (∀ grant, g = some grant → cut.held key grant.operation = grant.chargeHeld) ∧
    ∀ (i : Nat) p op result, offers[i]? = some p → reads[i]? = some ((), op, result) →
      result = (cut.ledger.records (key, op)).map (fun record => comparison record p)

/-- Reassemble every scalar read into the complete reference page, including
unrecorded operations and rejected requests. -/
public theorem DecisionPage.exact {config scope service id key build bytes entry g offers reads a b cut}
    (page : DecisionPage config scope service id build key bytes entry g offers reads a b)
    (rows : PageRows config scope service id key cut b) :
    cut.ledger.authority key = entry ∧
    (∀ grant, g = some grant → cut.held key grant.operation = grant.chargeHeld) ∧
    reads = offers.toList.map fun p =>
      ((), p.operation, cut.ledger.lookupGrantReceipt key p.operation ⟨p.claimant, none, p.descriptor⟩) := by
  obtain ⟨db, targets, _, _, _, _, _, opened, _, _, _, source, run⟩ := page
  obtain ⟨authority, charged, scalar⟩ := rows db targets _ _ _ _ _ _ _ _ opened source run
  obtain ⟨_, _, aligned⟩ := singleton_page run
  refine ⟨authority, charged, List.ext_getElem? fun i => ?_⟩
  have eq := congrArg (·[i]?) aligned
  simp only [List.getElem?_map, Array.getElem?_toList, Array.getElem?_map] at eq ⊢
  cases p : offers[i]? with
  | none =>
    rw [p] at eq
    cases r : reads[i]? <;> rw [r] at eq <;> first | rfl | contradiction
  | some offer =>
    rw [p] at eq
    cases r : reads[i]? with
    | none => rw [r] at eq; contradiction
    | some row =>
      obtain ⟨⟨⟩, op, result⟩ := row
      rw [r] at eq
      have same : op = offer.operation := Option.some.inj eq
      subst op
      rw [scalar i _ _ _ p r]
      simp only [GrantRecovery.State.lookupGrantReceipt, compare_record, Option.map_some]

public theorem PageRows.reflects {config scope service id key cut b}
    (rows : PageRows config scope service id key cut b) (build bytes a) :
    Reflects config scope service id build key bytes cut.ledger a b := by
  intro entry g offers reads page
  obtain ⟨authority, _, exactReads⟩ := DecisionPage.exact page rows
  exact ⟨authority, exactReads⟩

/-- The retained request, the issued dispatch and the selection for all later reads. -/
@[expose] public def SuccessfulOffer (ledger : Ledger) (key : Key) (g : Grant) (p : Offer) : Prop :=
  let req : GrantRecovery.Request UInt64 String := ⟨p.claimant, none, p.descriptor⟩
  let d : GrantRecovery.Dispatch UInt64 UInt64 String :=
    ⟨g.operation, p.claimant, g.assignment, p.descriptor⟩
  ledger.records (key, g.operation) = some ⟨req, .granted g.assignment⟩ ∧
    (∃ earlier, Relation.ReflTransGen GrantRecovery.State.Step .empty earlier ∧
      earlier.pendingDispatch key = some d ∧
      Relation.ReflTransGen GrantRecovery.State.Step earlier ledger) ∧
    ∀ later, Relation.ReflTransGen GrantRecovery.State.Step ledger later →
      later.successfulDispatch key = some d

open GrantRecovery.State

private theorem latest_pending {s : Ledger} {key : Key} {d : GrantRecovery.Dispatch UInt64 UInt64 String}
    (found : s.pendingDispatch key = some d) : s.latest key = some d.operation := by
  unfold pendingDispatch at found
  split at found <;> try contradiction
  rename_i n op record entry original
  split at found <;> try contradiction
  cases found
  unfold currentRecord at original
  split at original <;> try contradiction
  rename_i operation first
  simp at original
  obtain ⟨_, rfl⟩ := original
  exact first

/-- A replacement grant increases the assignment. Hence a retained receipt
matching the successful assignment still selects its original dispatch. -/
public theorem Compared.successful {config scope service id build key bytes entry g offer a b}
    {ledger : Ledger}
    (comparison : Compared config scope service id build key bytes entry g offer a b)
    (operation : offer.operation = g.operation)
    (assigned : entry.assignment = some g.assignment)
    (success : entry.observe = .terminal .succeeded)
    (faithful : Reflects config scope service id build key bytes ledger a b)
    (reachable : Relation.ReflTransGen GrantRecovery.State.Step .empty ledger) :
    SuccessfulOffer ledger key g offer := by
  unfold SuccessfulOffer
  intro req d
  obtain ⟨offers, reads, i, page, atOffer, atRead⟩ := comparison
  obtain ⟨state, rows⟩ := faithful _ _ _ _ page
  have hit : ledger.lookupGrantReceipt key g.operation req = some (.recorded (.granted g.assignment)) := by
    rw [rows, List.getElem?_map, Array.getElem?_toList, atOffer] at atRead
    simpa [operation, req] using atRead
  have record := record_of_lookup hit
  obtain ⟨earlier, prior, _, found, steps⟩ := issued_of_record reachable record
  refine ⟨record, ⟨earlier, prior, found, steps⟩, ?_⟩
  have won : ledger.authority key = .terminal g.assignment .succeeded := by
    rw [state]
    cases entry <;> cases success
    cases assigned
    rfl
  have current : (earlier.authority key).assignment = some g.assignment := by
    rw [earlier.pending_dispatch_authority key found]
    rfl
  obtain ⟨n, now, change⟩ := assignment_change steps current
  rw [won] at now
  have same : g.assignment = n := Option.some.inj now
  subst n
  have latest := (change.resolve_left (Nat.lt_irrefl _)).2.trans (latest_pending found)
  have chosen : ledger.successfulDispatch key = some d := by
    simp [successfulDispatch, won, currentRecord, latest, record, req, d]
  obtain ⟨_, _, _, fixed⟩ := successful_of_steps reachable won
  exact fun later path => (fixed later path).trans ((fixed ledger .refl).symm.trans chosen)

end Hydra.Controller.BuildIngress.Session
