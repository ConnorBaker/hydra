module

public import HydraAdmission.LiveAdmission.Placement
public import HydraAdmissionLaws.LiveAdmission
public import HydraAuthorityLaws.Execution.SuccessfulDispatch
public import HydraCompletionApi.AuthorizedCompletion
public import HydraFoundation.Hex
public import HydraFoundationProof.WP
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueueLaws.BuildIngress
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraQueueLaws.Registry.ReportMaterialization.Inventory
public import HydraQueueRpcLaws.BuildIngress
public import HydraQueueSQLite.BuildIngress
public import HydraRegistryLaws.Protocol.ReportMaterialization
public import HydraWorker.ExecutionAuthority.CompletionHistory
import all HydraAuthorityLaws.Execution.SuccessfulDispatch
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionSQLite.History
import all HydraCompletionSQLite.ResourceReserved
import all HydraQueue.BuildIngress
import all HydraQueue.DurableQueue.Capacity.Placements
import all HydraQueueLaws.Registry.ReportMaterialization.History
import all HydraQueueLaws.Registry.ReportMaterialization.Inventory
import all HydraQueueRpcLaws.BuildIngress
import all HydraQueueSQLite.BuildIngress
import all HydraQueueSQLite.BuildIngress.Read
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraRegistrySQLite.RealizationRegistration
import all HydraSqlApi.Batch
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorkerLaws.WorkerDispatch.RecoveredReport

/-! Scoped SQLite BuildIngress operations: Submit and Observe identify configured
lookups, registration calls, and observed grant pages. Matching observations to
one protected database history requires an independent deployment argument. -/

namespace Hydra.Controller.BuildIngress.Session

open Hydra.Completion
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Protocol.AuthorityCall
open Hydra.WP Std.WP
open Lean (Json)

local notation "Input" => Unit × UInt64 × GrantRecovery.Request UInt64 String
local notation "Output" => Unit × UInt64 × Option GrantRecovery.Result
local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String

variable {scope : Scope} {service : Service} {a b u v : World} {config : Json}
  {id : Identity} {build : Build} {key : Key} {db : SQLite.Backend}
  {targets : Array (Build × ByteArray)}

private def Configured (config : Json) (scope : Scope) (service : Service)
    (db : SQLite.Backend) (targets : Array (Build × ByteArray)) : Prop :=
  db.scope = scope ∧ service = ⟨SQLite.submit db targets, SQLite.observe db⟩ ∧
    (config.getObjValAs? (Array Json) "targets" >>= (·.mapM (SQLite.readTarget db.limits))) =
      .ok targets

private theorem selected (configured : SQLite.openService config u = .ok (scope, service) v) :
    ∃ db targets, Configured config scope service db targets := by
  unfold SQLite.openService at configured
  apply Triple.of_ok configured
  set_option experimental.vcgen true in vcgen
  rename_i hpair _
  rcases Prod.mk.inj hpair with ⟨hscope, rfl⟩
  exact ⟨_, _, hscope, rfl, by assumption⟩

/-- A local realization with a canonically represented SHA-256 manifest. -/
public def LocalBuild (build : Build) : Prop :=
  build.destination = none ∧ ∃ digest, Hex.decode build.inputManifestSha256 = some digest ∧
    digest.size = 32 ∧ Hex.encode digest = build.inputManifestSha256

private theorem local_target {target : SQLite.Target} {limits bytes}
    (checked : SQLite.evidence limits target = .ok bytes) : LocalBuild target.build := by
  unfold SQLite.evidence at checked
  dsimp only at checked
  cases parsed : Sql.decodeBlob target.build.inputManifestSha256 <;> rw [parsed] at checked
  · cases checked
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at checked
    split at checked <;> [rename_i h; cases checked]
    exact ⟨h.2, _, parsed, h.1.1.1.1, h.1.1.1.2⟩

private def Stored (db : SQLite.Backend) (build : Build) (json : Json)
    (bytes : ByteArray) : Prop :=
  ∃ target : SQLite.Target, target.build = build ∧
    json.getObjValAs? SQLite.Target "directBuild" = .ok target ∧
    SQLite.evidence db.limits target = .ok bytes ∧
    ∃ text, String.fromUTF8? bytes = some text ∧ Json.parse text = .ok json

private theorem stored_lookup {db : SQLite.Backend} {id : Identity} {build : Build} {key json}
    (read : SQLite.lookup db id a = .ok (some (build, key, json)) b) :
    ∃ bytes, Stored db build json bytes := by
  delta SQLite.lookup at read
  split at read; case isFalse => exact (EIO.throw_bind_ok_absurd read).elim
  obtain ⟨_, _, _, read⟩ := EIO.bind_ok read; dsimp only at read
  split at read; case isFalse => exact (EIO.throw_bind_ok_absurd read).elim
  obtain ⟨_, _, _, read⟩ := EIO.bind_ok read
  split at read; · cases (EIO.pure_ok read).1
  obtain ⟨⟨rows⟩, _, _, read⟩ := EIO.bind_ok read
  rcases rows with _ | ⟨⟨intent, key⟩, _ | _⟩ <;> try exact (EIO.throw_ok_absurd read).elim
  conv at read => lhs; fun; change (if intent.ordinal == 0 && key.request ≥ DurableQueue.firstRealization then _ else _)
  split at read; case isFalse => exact (EIO.throw_bind_ok_absurd read).elim
  generalize utf : String.fromUTF8? intent.evidence = text at read
  cases text; · exact (EIO.throw_ok_absurd read).elim
  obtain ⟨_, _, jsonRead, read⟩ := EIO.bind_ok read
  obtain ⟨target, _, parsed, read⟩ := EIO.bind_ok read
  obtain ⟨bytes, _, evidence, read⟩ := EIO.bind_ok read
  split at read; case isFalse => exact (EIO.throw_bind_ok_absurd read).elim
  cases (EIO.pure_ok read).1
  exact ⟨intent.evidence, target, rfl, (IO.ofExcept_ok parsed).1,
    eq_of_beq (by assumption : (bytes == intent.evidence) = true) ▸ (IO.ofExcept_ok evidence).1,
    _, utf, (IO.ofExcept_ok jsonRead).1⟩

private def requestFor (p : Offer) : Input := ((), p.operation, ⟨p.claimant, none, p.descriptor⟩)

private theorem read_operations {f : Input → List String × Array Output → IO (ForInStep (List String × Array Output))}
    (step : ∀ req lines rows s t out, f req (lines, rows) s = .ok out t →
      ∃ tail result, out = .yield (tail, rows.push ((), req.2.1, result)))
    {xs : List Input} {lines rest : List String} {rows seen : Array Output} {s t : World}
    (loop : (forIn xs (lines, rows) f : IO _) s = .ok (rest, seen) t) :
    seen.toList.map (fun x => x.2.1) =
      rows.toList.map (fun x => x.2.1) ++ xs.map (fun x => x.2.1) := by
  induction xs generalizing lines rows s with
  | nil => rw [List.forIn_nil] at loop; obtain ⟨heq, _⟩ := EIO.pure_ok loop; simp [(Prod.mk.inj heq).2]
  | cons x xs ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨out, _, one, more⟩ := EIO.bind_ok loop
    obtain ⟨_, _, rfl⟩ := step _ _ _ _ _ _ one
    simpa using ih more

private theorem singleton_page {offers : Array Offer} {sqlite database : System.FilePath}
    {lineage : LedgerLineage} {identity binding : String}
    {key k : Key} {requests : Array Input} {s t : World}
    {entry : Authorized.Entry} {g : Option Grant} {reads : List Output}
    (ok : ResourceReservedSQLite.decisionPage sqlite database lineage identity binding
      #[(key, requests)] (some (SQLite.winner offers)) s = .ok [(k, entry, some g, reads)] t) :
    k = key ∧ (∃ row a b, SQLite.winner offers key entry row a = .ok g b) ∧
      reads.map (fun x => x.2.1) = requests.toList.map (fun x => x.2.1) := by
  unfold ResourceReservedSQLite.decisionPage at ok; dsimp only at ok
  split at ok; case isFalse => exact (EIO.throw_bind_ok_absurd ok).elim
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨reply, _, _, ok⟩ := EIO.bind_ok ok
  generalize reply.splitOn "\n" = lines at ok
  rcases lines with _ | ⟨_, lines⟩; · exact (EIO.throw_ok_absurd ok).elim
  dsimp only at ok; split at ok; case isFalse => exact (EIO.throw_bind_ok_absurd ok).elim
  obtain ⟨res, _, loop, done⟩ := EIO.bind_ok ok
  rw [← Array.forIn_toList, List.forIn_cons] at loop
  obtain ⟨_, _, one, more⟩ := EIO.bind_ok loop
  rcases lines with _ | ⟨_, _ | ⟨row, lines⟩⟩
  · exact (EIO.throw_bind_ok_absurd one).elim
  · obtain ⟨e, _, _, read⟩ := EIO.bind_ok one; exact (EIO.throw_bind_ok_absurd read).elim
  obtain ⟨e, _, _, read⟩ := EIO.bind_ok one
  obtain ⟨decoded, _, win, read⟩ := EIO.bind_ok read
  obtain ⟨⟨rest, seen⟩, _, readsLoop, final⟩ := EIO.bind_ok read
  cases (EIO.pure_ok final).1; dsimp only at more; rw [List.forIn_nil] at more
  cases (EIO.pure_ok more).1; dsimp only at done
  split at done; case isFalse => exact (EIO.throw_bind_ok_absurd done).elim
  cases (EIO.pure_ok done).1
  refine ⟨rfl, ⟨row, _, _, win⟩, ?_⟩
  rw [← Array.forIn_toList] at readsLoop
  simpa using read_operations (by
    rintro ⟨⟨⟩, op, req⟩ (_ | ⟨hd, tl⟩) rows s t out ok
    · exact (EIO.throw_bind_ok_absurd ok).elim
    · apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen; subst_vars; exact ⟨tl, _, rfl⟩) readsLoop

private theorem matching_receipt {g : Grant} {reads : List Output}
    (found : reads.any (fun (_, op, r) =>
      op == g.operation && r == some (.recorded (.granted g.assignment)))) :
    ((), g.operation, some (.recorded (.granted g.assignment))) ∈ reads := by
  obtain ⟨⟨⟨⟩, op, r⟩, mem, h⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simpa [h.1, h.2] using mem

/-- Master inversion of `SQLite.observe`: handles expected-key checking,
lookup, placement decoding, and the `decisionPage` transaction once. -/
private theorem SQLite.observe_ok {q : Query} {result : Observation}
    (read : SQLite.observe db q.id q.expected a = .ok result b) :
    observed q (q, result) ∧
      ∀ key build decision g, result = .registered key build decision g →
        ∃ mid json offers evaluation realization suffix entry reads,
          SQLite.lookup db q.id a = .ok (some (build, key, json)) mid ∧
          (DurableQueue.Capacity.Mode.named db.limits).decodePlacements json = .ok offers ∧
          db.source.splitOn ":" = [evaluation, realization, suffix] ∧
          ResourceReservedSQLite.decisionPage db.sqlite db.queue.ledger
            (SQLiteHistory.atIdentity "hydra_resource_reserved" q.id.history db.sqlite db.queue.ledger)
            q.id.scope (evaluation ++ ":" ++ realization) #[(key, offers.map requestFor)]
            (some (SQLite.winner offers)) mid = .ok [(key, entry, some g, reads)] b ∧
          entry.observe = decision ∧
          ∀ grant, g = some grant →
            ((), grant.operation, some (GrantRecovery.Result.recorded (.granted grant.assignment))) ∈ reads := by
  unfold SQLite.observe at read
  apply Triple.of_ok read
  set_option experimental.vcgen true in vcgen <;> subst_vars <;>
    try (first | contradiction | exact ⟨rfl, by cases hq : q.expected <;> simp_all⟩)
  · cases ‹Observation.registered _ _ _ _ = Observation.registered _ _ _ _›
    rename_i hpage
    have ⟨rfl, _⟩ := singleton_page hpage
    exact ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
      rfl, fun _ eq => by cases eq; exact matching_receipt (by assumption)⟩
  · cases ‹Observation.registered _ _ _ _ = Observation.registered _ _ _ _›
    rename_i hpage
    have ⟨rfl, _⟩ := singleton_page hpage
    have : _ = none := Option.eq_none_iff_forall_ne_some.mpr (by assumption)
    subst this
    exact ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, rfl, by simp⟩

/-- The configured SQLite read supplies the expected-key check for the
projected response. This proves neither persistent history nor delivery. -/
public theorem observe_answered {q : Query} {result : Observation}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (called : Invoked scope service.observe q.id q.expected result a b) (old) :
    Answered (ObservedAt scope service a b) q old [(q, result)] (q, result) := by
  obtain ⟨db, _, _, rfl, _⟩ := selected configured
  exact answered_iff.mpr ⟨rfl, (SQLite.observe_ok called.2).1, called⟩

/-- Registration reads use the stored target after checking its evidence,
even when the current approval list has changed. -/
public theorem registered_local {id : Identity} {expected : Option Key}
    {key : Key} {build : Build} {decision grant}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (called : Invoked scope service.observe id expected
      (.registered key build decision grant) a b) : LocalBuild build := by
  obtain ⟨db, _, _, rfl, _⟩ := selected configured
  obtain ⟨_, _, _, _, _, _, _, _, lookup, _⟩ :=
    (SQLite.observe_ok (q := ⟨id, expected⟩) called.2).2 key build decision grant rfl
  obtain ⟨_, target, rfl, _, ok, _⟩ := stored_lookup lookup
  exact local_target ok

/-- The direct origin retains the full scoped token. The policy evidence is
the frozen target, including its selected placement offers. -/
@[expose] public def directIntent (id : Identity) (bytes : ByteArray) : SelectedIntent :=
  ⟨⟨⟨0, 0⟩, ["hydra.adhoc.v1", id.authority, id.history, id.scope, id.token], ""⟩, 0, bytes⟩

private def Ensured (db : SQLite.Backend) (id : Identity) (bytes : ByteArray)
    (result : Hydra.Realization.Registration.Result) (a b : World) : Prop :=
  SQLiteRealizationRegistration.ensure db.sqlite db.queue.registrations (SQLite.sourceGuard db)
    (directIntent id bytes) a = .ok result b

private def Indexed (db : SQLite.Backend) (id : Identity) (build : Build) (key : Key)
    (bytes : ByteArray) (a b : World) : Prop :=
  ∃ json, SQLite.lookup db id a = .ok (some (build, key, json)) b ∧ Stored db build json bytes

/-- The exact evidence behind a registered submission. An existing lookup
replays its own bytes. On a miss the configured approval must contain the
attempted build and evidence. A conflict needs a second lookup, whose
winning bytes may differ from the attempted placement evidence. -/
public def SubmittedBy (config : Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray) (a b : World) : Prop :=
  ∃ db targets, Configured config scope service db targets ∧
    (Indexed db id build key bytes a b ∨
    ∃ mid attempted, SQLite.lookup db id a = .ok none mid ∧
      targets.find? (·.1 == build) = some (build, attempted) ∧
      ((bytes = attempted ∧ Ensured db id attempted (.registered key) mid b) ∨
       ∃ cut, Ensured db id attempted .conflict mid cut ∧ Indexed db id build key bytes cut b))

private def Disagrees (db : SQLite.Backend) (id : Identity) (build : Build) (a b : World) : Prop :=
  ∃ saved key json, SQLite.lookup db id a = .ok (some (saved, key, json)) b ∧ saved ≠ build

/-- One exact SQLite refusal trace. A lookup takes precedence over the
current approval list. Only a miss can reach the allocator and an allocator
conflict requires a second, successful lookup before returning conflict. -/
public def RefusedBy (config : Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (result : Result) (a b : World) : Prop :=
  ∃ db targets, Configured config scope service db targets ∧
    ((result = .conflict ∧ Disagrees db id build a b) ∨
     ∃ mid, SQLite.lookup db id a = .ok none mid ∧
       ((result = .rejected ∧ targets.find? (·.1 == build) = none ∧ mid = b) ∨
        ∃ bytes, targets.find? (·.1 == build) = some (build, bytes) ∧
          ((result = .exhausted ∧ Ensured db id bytes .exhausted mid b) ∨
           (result = .conflict ∧ ∃ cut, Ensured db id bytes .conflict mid cut ∧
             Disagrees db id build cut b))))

private theorem replay_refused {result : Result} {saved : Build}
    (negative : ∀ k, result ≠ .registered k)
    (returned : replay saved build key = result) :
    result = .conflict ∧ saved ≠ build := by
  unfold replay at returned
  split at returned
  · exact (negative key returned.symm).elim
  · exact ⟨returned.symm, by assumption⟩

private theorem submit_ok {result : Result}
    (called : SQLite.submit db targets id build a = .ok result b) :
    (∃ saved k json, SQLite.lookup db id a = .ok (some (saved, k, json)) b ∧
      replay saved build k = result) ∨
    ∃ mid, SQLite.lookup db id a = .ok none mid ∧
      ((targets.find? (·.1 == build) = none ∧ result = .rejected ∧ mid = b) ∨
       ∃ bytes, targets.find? (·.1 == build) = some (build, bytes) ∧
         ((result = .exhausted ∧ Ensured db id bytes .exhausted mid b) ∨
          (∃ k, result = .registered k ∧ Ensured db id bytes (.registered k) mid b) ∨
          (∃ cut saved k json, Ensured db id bytes .conflict mid cut ∧
            SQLite.lookup db id cut = .ok (some (saved, k, json)) b ∧
            replay saved build k = result))) := by
  unfold SQLite.submit at called
  apply Triple.of_ok called
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · exact .inl ⟨_, _, _, by assumption, rfl⟩
  all_goals
    have hnone3 : ∀ {α β γ : Type} {o : Option (α × β × γ)}, (∀ a b c, o = some (a, b, c) → False) → o = none :=
      fun h => Option.eq_none_iff_forall_ne_some.mpr fun ⟨a, b, c⟩ => h a b c
  · rename_i hno _ _ hfind _ _ hlook hens
    rw [hnone3 hno] at hlook; have hbeq := Array.find?_some hfind; have := eq_of_beq hbeq; subst this
    exact .inr ⟨_, hlook, .inr ⟨_, hfind, .inr (.inl ⟨_, rfl, hens⟩)⟩⟩
  · rename_i hno _ _ hfind _ hlook hens
    rw [hnone3 hno] at hlook; have hbeq := Array.find?_some hfind; have := eq_of_beq hbeq; subst this
    exact .inr ⟨_, hlook, .inr ⟨_, hfind, .inl ⟨rfl, hens⟩⟩⟩
  · rename_i hno _ _ hfind _ _ _ _ _ hlook hens hlook2
    rw [hnone3 hno] at hlook; have hbeq := Array.find?_some hfind; have := eq_of_beq hbeq; subst this
    exact .inr ⟨_, hlook, .inr ⟨_, hfind, .inr (.inr ⟨_, _, _, _, hens, hlook2, rfl⟩)⟩⟩
  · rename_i hno hlook hnoFind
    rw [hnone3 hno] at hlook
    exact .inr ⟨_, hlook, .inl ⟨Option.eq_none_iff_forall_ne_some.mpr fun ⟨a, b⟩ => hnoFind a b, rfl, rfl⟩⟩

/-- The three non-registration answers characterize precisely these
stepwise reads and comparisons. No cross-call snapshot is assumed. -/
public theorem refusal_iff {result : Result}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (negative : ∀ k, result ≠ .registered k) :
    service.submit id build a = .ok result b ↔ RefusedBy config scope service id build result a b := by
  constructor
  · intro called
    obtain ⟨db, targets, opened⟩ := selected configured; rw [opened.2.1] at called
    refine ⟨db, targets, opened, ?_⟩
    rcases submit_ok called with ⟨saved, k, json, looked, returned⟩ |
      ⟨mid, looked, ⟨missing, rfl, rfl⟩ | ⟨bytes, picked, ⟨rfl, issued⟩ | ⟨k, rfl, _⟩ |
        ⟨cut, saved, k, json, issued, read, returned⟩⟩⟩
    · exact .inl ⟨(replay_refused negative returned).1, saved, k, json, looked, (replay_refused negative returned).2⟩
    · exact .inr ⟨mid, looked, .inl ⟨rfl, missing, rfl⟩⟩
    · exact .inr ⟨mid, looked, .inr ⟨bytes, picked, .inl ⟨rfl, issued⟩⟩⟩
    · exact (negative k rfl).elim
    · exact .inr ⟨mid, looked, .inr ⟨bytes, picked, .inr ⟨(replay_refused negative returned).1,
        cut, issued, saved, k, json, read, (replay_refused negative returned).2⟩⟩⟩
  · rintro ⟨db, targets, opened, trace⟩
    rw [opened.2.1]; change SQLite.submit db targets id build a = _; unfold SQLite.submit
    rcases trace with ⟨rfl, saved, k, json, read, different⟩ | ⟨mid, miss, choices⟩
    · rw [EIO.bind_of_ok _ read]; simp [replay, different, EIO.pure_eq]
    refine (EIO.bind_of_ok _ miss).trans ?_
    rcases choices with ⟨rfl, missing, rfl⟩ | ⟨bytes, picked, attempts⟩
    · rw [missing]; exact EIO.pure_eq _ mid
    rw [picked]; dsimp only
    rcases attempts with ⟨rfl, issued⟩ | ⟨rfl, cut, issued, saved, k, json, read, different⟩
    · exact (EIO.bind_of_ok _ issued).trans (EIO.pure_eq _ b)
    · exact (EIO.bind_of_ok _ issued).trans ((EIO.bind_of_ok _ read).trans (by simp [replay, different, EIO.pure_eq]))

/-- A registered Observe starts with the checked lookup of this build
and key. Its later decision and grant come from a separate read. -/
public def ObservedBy (config : Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray) (a : World) : Prop :=
  ∃ db targets mid, Configured config scope service db targets ∧ Indexed db id build key bytes a mid

private theorem Indexed.frozen {bytes : ByteArray}
    (hit : Indexed db id build key bytes a b) :
    SQLite.frozenBuild? bytes = some build := by
  obtain ⟨json, _, target, rfl, parsed, _, text, utf, read⟩ := hit
  simp [SQLite.frozenBuild?, utf, read, Except.toOption, parsed]

private theorem Configured.frozen {bytes : ByteArray}
    (opened : Configured config scope service db targets)
    (selected : targets.find? (·.1 == build) = some (build, bytes)) :
    SQLite.frozenBuild? bytes = some build := by
  have decoded := opened.2.2
  cases h : config.getObjValAs? (Array Json) "targets" with
  | error => rw [h] at decoded; cases decoded
  | ok items =>
    rw [h] at decoded; dsimp only [Bind.bind, Except.bind] at decoded; rw [Array.mapM_eq_mapM_toList] at decoded
    cases done : items.toList.mapM (SQLite.readTarget db.limits) with
    | error => rw [done] at decoded; cases decoded
    | ok xs =>
      rw [done] at decoded; cases decoded
      have mem : (build, bytes) ∈ xs := List.mem_toArray.mp (Array.mem_of_find?_eq_some selected)
      obtain ⟨item, accepted⟩ : ∃ item, SQLite.readTarget db.limits item = .ok (build, bytes) := by
        have pairs := List.mapM_eq_ok_iff_forall₂.mp done; clear opened done selected
        generalize items.toList = l at pairs
        induction pairs with
        | nil => cases mem
        | cons first _ ih => rcases List.mem_cons.mp mem with rfl | rest <;> [exact ⟨_, first⟩; exact ih rest]
      unfold SQLite.readTarget at accepted
      cases p : SQLite.prepareTarget db.limits item <;> rw [p] at accepted <;> dsimp only [Bind.bind, Except.bind] at accepted
      · cases accepted
      · split at accepted <;> [cases accepted; cases accepted]; assumption

/-- Shared evidence identifies the exact submitted build, even for an initial
miss, a replay or a second lookup after another writer won the race. -/
public theorem SubmittedBy.same_build {bytes : ByteArray} {next : Json}
    {scope' : Scope} {other : Service} {found : Build} {c : World}
    (submitted : SubmittedBy config scope service id build key bytes a b)
    (observed : ObservedBy next scope' other id found key bytes c) :
    found = build := by
  obtain ⟨_, _, _, _, read⟩ := observed
  apply Option.some.inj
  rw [← read.frozen]
  obtain ⟨_, _, opened, trace⟩ := submitted
  rcases trace with hit | ⟨_, _, _, selected, ⟨rfl, _⟩ | conflict⟩
  · exact hit.frozen
  · exact opened.frozen selected
  · exact conflict.choose_spec.2.frozen

/-- A registered Submit comes from precisely the requested build. A
successful ensure need not have allocated a fresh identifier. -/
public theorem submit_origin
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.submit id build (.registered key) a b) :
    ∃ bytes, SubmittedBy config scope service id build key bytes a b := by
  obtain ⟨db, targets, opened⟩ := selected configured
  have called := invoked.2
  rw [opened.2.1] at called
  rcases submit_ok called with ⟨saved, k, json, looked, returned⟩ |
    ⟨mid, looked, ⟨_, h, _⟩ | ⟨bytes, picked, ⟨h, _⟩ | ⟨k, h, issued⟩ |
      ⟨cut, saved, k, json, issued, read, returned⟩⟩⟩
  · obtain ⟨rfl, rfl⟩ := (replay_registered_iff ..).mp returned
    obtain ⟨bytes, stored⟩ := stored_lookup looked
    exact ⟨bytes, db, targets, opened, .inl ⟨json, looked, stored⟩⟩
  · cases h
  · cases h
  · cases h; exact ⟨bytes, db, targets, opened, .inr ⟨mid, bytes, looked, picked, .inl ⟨rfl, issued⟩⟩⟩
  · obtain ⟨rfl, rfl⟩ := (replay_registered_iff ..).mp returned
    obtain ⟨frozen, stored⟩ := stored_lookup read
    exact ⟨frozen, db, targets, opened, .inr ⟨mid, bytes, looked, picked, .inr ⟨cut, issued, json, read, stored⟩⟩⟩

/-- A registered read honors the expected key and returns the indexed
binding. The saved build need not still appear among the approved targets. -/
public theorem observe_origin {expected : Option Key} {decision grant}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.observe id expected
      (.registered key build decision grant) a b) :
    (∀ k, expected = some k → k = key) ∧
      ∃ bytes, ObservedBy config scope service id build key bytes a := by
  obtain ⟨db, targets, opened⟩ := selected configured
  have read := invoked.2
  rw [opened.2.1] at read
  have obs := SQLite.observe_ok (q := ⟨id, expected⟩) read
  obtain ⟨mid, _, _, _, _, _, _, _, lookup, _⟩ := obs.2 key build decision grant rfl
  obtain ⟨bytes, stored⟩ := stored_lookup lookup
  exact ⟨obs.1.2, bytes, db, targets, mid, opened, _, lookup, stored⟩

open RealizationInventory
open ReportMaterialization
open DurableQueue (firstRealization lastRealization)

/-- Equal origins retain all three scope fields and the caller token. -/
public theorem direct_origin {other : Identity} {bytes more : ByteArray}
    (same : (directIntent id bytes).origin = (directIntent other more).origin) : id = other := by
  rcases id with ⟨⟨_, _, _⟩, _⟩; rcases other with ⟨⟨_, _, _⟩, _⟩
  simp_all [directIntent]

/-- Within a single protected history, a second registered transition
for this identity cannot change either the winning placement bytes or the key. -/
public theorem same_binding {bytes more : ByteArray} {other : Key} {start calls}
    (first : Registered start calls (directIntent id bytes, key))
    (second : Registered start calls (directIntent id more, other)) : bytes = more ∧ key = other := by
  simpa [directIntent] using first.retained.symm.trans second.retained

/-- An independent inventory read may confirm this particular origin,
frozen evidence and key. The check requires the original ordered inventory
as a prefix. A positive result permits a final reference replay and rules
out a competing binding in the observed rows. It does not identify a writer. -/
@[expose] public def Confirmation (id : Identity) (bytes : ByteArray) (key : Key) : Prop :=
  ∀ (registry : RealizationHandoff.Registry Hydra.Evaluator.Journal.Attempt
        (List String) String ByteArray) (before after : Array Row) (s t : World),
    Inventory.confirm registry firstRealization lastRealization before
      (directIntent id bytes) key s = .ok (some after) t →
    registry.observe s = .ok after t ∧
    Inventory.continues firstRealization lastRealization before after = true ∧
    (directIntent id bytes, key) ∈ after ∧
    (∃ start calls, Inventory.check firstRealization lastRealization before = some start ∧
      Inventory.check firstRealization lastRealization after = some (Runtime.history start calls) ∧
      Registered start calls (directIntent id bytes, key)) ∧
    ∀ more other, (directIntent id more, other) ∈ after → bytes = more ∧ key = other

/-- The positive inventory check can be used for either acknowledged operation. -/
public theorem confirmation (id : Identity) (bytes : ByteArray) (key : Key) :
    Confirmation id bytes key := by
  intro registry before after s t ok
  obtain ⟨read, continued, present, start, next, prior, old, checked, replay⟩ := Inventory.confirm_result ok
  let last := lastRealization.toNat + 1
  refine ⟨read, continued, present, ⟨start, prior ++ [(last, directIntent id bytes)], old, ?_,
    prior, last, next, [], rfl, replay⟩, fun more other member => ?_⟩
  · unfold Runtime.history at replay ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [last]; rw [replay]; exact checked
  · have first := (Inventory.check_exact checked _ _).mpr present
    have second := (Inventory.check_exact checked _ _).mpr member
    unfold Hydra.Protocol.ReportMaterialization.recorded at first second
    simpa [directIntent] using first.symm.trans second

/-- One complete ordered image at a SQLite transaction boundary. The
inventory checker replays allocations in the configured unsigned range. -/
public structure Snapshot where
  /-- All registration rows in allocation order. -/
  rows : Array Row
  /-- Reference registry at this cut. -/
  model : Model
  /-- Replay the rows inside the named realization range. -/
  checked : Inventory.check firstRealization lastRealization rows = some model

/-- The original approval used at first allocation. The deployment supplies
the principal and policy applicable to this key and scoped token. An
unseen commit needs no successful application reply. -/
public def Approved (allows : Key → Identity → Json → Prop) (id : Identity)
    (bytes : ByteArray) (key : Key) : Prop :=
  ∃ config service db targets u v work,
    allows key id config ∧ SQLite.openService config u = .ok (id.toScope, service) v ∧
    Configured config id.toScope service db targets ∧
    targets.find? (·.1 == work) = some (work, bytes)

/-- Trust only an append-only inventory whose direct rows have an original
policy witness. A fresh policy on a replacement need not allow a replay. -/
@[expose] public def Protected (allows : Key → Identity → Json → Prop) (cut : Snapshot) : Prop :=
  ∀ id bytes key, (directIntent id bytes, key) ∈ cut.rows → Approved allows id bytes key

@[expose] public def Snapshot.Extends (earlier later : Snapshot) : Prop :=
  Inventory.continues firstRealization lastRealization earlier.rows later.rows = true

open Hydra.Protocol.ReportMaterialization (recorded)

public theorem Snapshot.Extends.trans {early mid late : Snapshot}
    (left : early.Extends mid) (right : mid.Extends late) : early.Extends late := by
  simp only [Snapshot.Extends, Inventory.continues, Bool.and_eq_true, decide_eq_true_eq] at left right ⊢
  exact ⟨⟨left.1.1, right.1.2⟩, left.2.trans right.2⟩

public theorem Snapshot.Extends.keeps {early late : Snapshot} (later : early.Extends late)
    {bytes : ByteArray} (seen : recorded early.model (directIntent id bytes) key) :
    recorded late.model (directIntent id bytes) key := by
  obtain ⟨_, _, _, left, right, _, suffix⟩ := Inventory.continues_history later
  cases Option.some.inj (early.checked.symm.trans left)
  cases Option.some.inj (late.checked.symm.trans right)
  rw [← suffix]
  exact Runtime.history_keeps _ _ _ _ seen

/-- Map the local transaction boundaries of this application call to
images on one protected history. The SQL contract concerns individual
indexed reads and writes. Each read sees a snapshot during the lookup.
Another writer can commit after an empty SELECT but before its result
reaches the listener. A hit persists through the remainder of the call. -/
public def Transactions (config : Json) (scope : Scope) (service : Service)
    (id : Identity) (cut : World → Snapshot) : Prop :=
  ∀ db targets, Configured config scope service db targets →
    (∀ a b, SQLite.lookup db id a = .ok none b →
      ∃ seen : Snapshot, (cut a).Extends seen ∧ seen.Extends (cut b) ∧
        seen.model.bindings (directIntent id ByteArray.empty).origin = none) ∧
    (∀ build key bytes a b, Indexed db id build key bytes a b →
      ∃ seen : Snapshot, (cut a).Extends seen ∧ seen.Extends (cut b) ∧
        (directIntent id bytes, key) ∈ seen.rows) ∧
    (∀ work bytes result a b, targets.find? (·.1 == work) = some (work, bytes) →
      Ensured db id bytes result a b →
      ∃ before after : Snapshot, (cut a).Extends before ∧
        before.model.ensure (lastRealization.toNat + 1) (directIntent id bytes) =
          (result, after.model) ∧ before.Extends after ∧ after.Extends (cut b))

/-- The first hit, the successful write and the second hit after a racing
conflict all establish the same binding at callback return. -/
public theorem SubmittedBy.retained {bytes : ByteArray} {cut : World → Snapshot}
    (submitted : SubmittedBy config scope service id build key bytes a b)
    (sql : Transactions config scope service id cut) :
    (cut a).Extends (cut b) ∧ recorded (cut b).model (directIntent id bytes) key := by
  obtain ⟨db, targets, configured, trace⟩ := submitted
  obtain ⟨miss, read, write⟩ := sql db targets configured
  rcases trace with hit | ⟨mid, attempted, absent, allowed, ⟨rfl, called⟩ | ⟨_, raced, hit⟩⟩
  · obtain ⟨seen, prior, later, present⟩ := read _ _ _ _ _ hit
    exact ⟨prior.trans later, later.keeps ((Inventory.check_exact seen.checked _ _).mpr present)⟩
  · obtain ⟨before, after, prior, committed, step, later⟩ := write _ _ _ _ _ allowed called
    have kept := (Runtime.hidden_receipt (initial := before.model) [] committed []).2
    obtain ⟨_, first, returned, _⟩ := miss _ _ absent
    exact ⟨(first.trans returned).trans (prior.trans (step.trans later)), later.keeps kept⟩
  · obtain ⟨_, _, prior, _, step, later⟩ := write _ _ _ _ _ allowed raced
    obtain ⟨_, first, returned, _⟩ := miss _ _ absent
    obtain ⟨seen, next, last, present⟩ := read _ _ _ _ _ hit
    exact ⟨((first.trans returned).trans (prior.trans step)).trans (later.trans (next.trans last)),
      last.keeps ((Inventory.check_exact seen.checked _ _).mpr present)⟩

/-- An indexed winner may have been admitted on a different listener.
A miss followed by a successful ensure uses exactly this listener's
approved build and placement bytes. The scope must be authorized at write
time. An ensure can itself replay a concurrently installed binding. -/
public def RegistrationSource (allows : Key → Identity → Json → Prop) (config : Json)
    (scope : Scope) (service : Service) (id : Identity) (build : Build) (key : Key)
    (bytes : ByteArray) (a b : World) : Prop :=
  ∃ db targets, Configured config scope service db targets ∧
    ((∃ s, Indexed db id build key bytes s b) ∨
      (allows key id config ∧ targets.find? (·.1 == build) = some (build, bytes) ∧
        ∃ mid, SQLite.lookup db id a = .ok none mid ∧
          Ensured db id bytes (.registered key) mid b))

/-- External permission for the actual allocator transaction. Reads and
conflicts need no new allocation authority. -/
public def MayRegister (allows : Key → Identity → Json → Prop) (config : Json)
    (scope : Scope) (service : Service) (id : Identity) (a b : World) : Prop :=
  ∀ db targets mid bytes key, Configured config scope service db targets →
    SQLite.lookup db id a = .ok none mid → Ensured db id bytes (.registered key) mid b →
    allows key id config

public theorem SubmittedBy.source {bytes : ByteArray} {allows : Key → Identity → Json → Prop}
    (submitted : SubmittedBy config scope service id build key bytes a b)
    (permit : MayRegister allows config scope service id a b) :
    RegistrationSource allows config scope service id build key bytes a b := by
  obtain ⟨db, targets, opened, trace⟩ := submitted
  refine ⟨db, targets, opened, ?_⟩
  rcases trace with hit | ⟨mid, attempted, absent, selected, ⟨rfl, called⟩ | ⟨_, _, read⟩⟩
  · exact .inl ⟨a, hit⟩
  · exact .inr ⟨permit _ _ _ _ _ opened absent called, selected, mid, absent, called⟩
  · exact .inl ⟨_, read⟩

/-- The successful read starts with its own indexed lookup. -/
public theorem ObservedBy.retained {bytes : ByteArray} {cut : World → Snapshot}
    (observed : ObservedBy config scope service id build key bytes a)
    (sql : Transactions config scope service id cut) :
    ∃ mid, (cut a).Extends (cut mid) ∧
      recorded (cut mid).model (directIntent id bytes) key := by
  obtain ⟨db, targets, mid, configured, hit⟩ := observed
  obtain ⟨seen, prior, later, found⟩ := (sql db targets configured).2.1 _ _ _ _ _ hit
  exact ⟨mid, prior.trans later, later.keeps ((Inventory.check_exact seen.checked _ _).mpr found)⟩

/-- After a hidden commit, replacements must continue the same checked
prefix. This gives both key uniqueness and replay independent of capacity. -/
public theorem Snapshot.confirmed {allows : Key → Identity → Json → Prop}
    {early late : Snapshot} {bytes : ByteArray}
    (protectedRows : Protected allows late)
    (earlier : recorded early.model (directIntent id bytes) key)
    (later : early.Extends late) :
    late.model.Valid ∧ Approved allows id bytes key ∧
      ∀ upper, late.model.ensure upper (directIntent id bytes) = (.registered key, late.model) := by
  have kept := later.keeps earlier
  exact ⟨(Inventory.check_valid late.checked).2.1,
    protectedRows _ _ _ ((Inventory.check_exact late.checked _ _).mp kept),
    fun upper => late.model.ensure_replay upper _ _ kept⟩

section Grant

private theorem winner_fields {offers : Array Offer} {key : Key} {entry : Authorized.Entry} {g : Grant} {row : String} {s t : World}
    (ok : SQLite.winner offers key entry row s = .ok (some g) t) :
    entry.assignment = some g.assignment ∧
      ∃ op who, row.splitOn ":" = [op, who, toString g.assignment, if g.chargeHeld then "1" else "0"] ∧
        RegistrationSql.decodeUInt64 op s = .ok g.operation t ∧
        ∀ p ∈ offers, p.operation = g.operation → who = toString p.claimant := by
  unfold SQLite.winner at ok
  apply Triple.of_ok ok
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · contradiction
  · contradiction
  · rename_i hpair; cases hpair; assumption
  · rename_i hsplit _ _ hvalid _ hdec hmatch hpair
    cases hpair
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hvalid
    obtain ⟨rfl, rfl | rfl⟩ := hvalid
    all_goals
      refine ⟨_, _, by simpa using hsplit, hdec, fun p mem eq => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
      simpa [eq] using Array.all_eq_true.mp hmatch i hi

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
    exact ⟨p, Array.mem_of_getElem? ho, by simpa [ho, requestFor] using eq,
      i, ho, (List.getElem?_eq_getElem hi).trans (congrArg some same)⟩

/-- The frozen placements and their complete decision page in one Observe call. -/
public def DecisionPage (config : Json) (scope : Scope) (service : Service)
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
public def GrantPage (config : Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray)
    (entry : Authorized.Entry) (g : Grant) (offers : Array Offer) (reads : List Output)
    (a b : World) : Prop :=
  DecisionPage config scope service id build key bytes entry (some g) offers reads a b

/-- The indexed placement and the corresponding receipt check in the same
invocation. This records the SQLite page result, without assuming that its
rows reflect one authorized history. -/
public def Compared (config : Json) (scope : Scope) (service : Service)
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
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, ran⟩ := page
  refine ⟨offers, reads, page, mem, (singleton_page ran).2.1, ?_⟩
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
  obtain ⟨mid, json, offers, evaluation, realization, suffix, entry, reads,
    hlook, hdec, hsrc, hpage, hobs, hgrant⟩ :=
    (SQLite.observe_ok (q := ⟨id, expected⟩) read).2 key build decision g rfl
  have ⟨bytes, stored⟩ := stored_lookup hlook
  exact ⟨bytes, entry, offers, reads, ⟨db, targets, mid, json, evaluation, realization, suffix,
    opened, hlook, stored, hdec, hsrc, hpage⟩, hobs, hgrant⟩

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

/-- The authority and all indexed receipt reads reflect one cut of one ledger.
No assumption about its latest operation or about artifact availability. -/
@[expose] public def Reflects (config : Json) (scope : Scope) (service : Service)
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

private def comparison (record : GrantRecovery.Record UInt64 String) (p : Offer) :
    GrantRecovery.Result :=
  if record.request.claimant ≠ p.claimant then .claimantMismatch
  else if record.request.expected ≠ none ∨ record.request.descriptor ≠ p.descriptor then .conflict
  else .recorded record.receipt

private theorem compare_record (record : GrantRecovery.Record UInt64 String) (p : Offer) :
    comparison record p = GrantRecovery.Record.classify record ⟨p.claimant, none, p.descriptor⟩ := by
  obtain ⟨⟨who, expected, descriptor⟩, receipt⟩ := record
  simp only [comparison, GrantRecovery.Record.classify, GrantRecovery.Request.mk.injEq]
  split_ifs <;> grind

/-- Provider boundary for the SQL page. The winner's charge, request
entry and each scalar comparison read the same committed snapshot.
The provider need not establish row count or output operation order. -/
public def PageRows (config : Json) (scope : Scope) (service : Service)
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
  | none => cases r : reads[i]? <;> simp only [p, r] at eq <;> first | rfl | contradiction
  | some offer =>
    cases r : reads[i]? with
    | none => simp only [p, r] at eq; contradiction
    | some row =>
      obtain ⟨⟨⟩, op, result⟩ := row
      simp only [p, r] at eq; cases Option.some.inj eq; rw [scalar i _ _ _ p r]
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

open GrantRecovery.State in
private theorem latest_pending {s : Ledger} {key : Key} {d : GrantRecovery.Dispatch UInt64 UInt64 String}
    (found : s.pendingDispatch key = some d) : s.latest key = some d.operation := by
  unfold pendingDispatch at found; split at found <;> try contradiction
  rename_i n op record entry original; split at found <;> try contradiction
  cases found; unfold currentRecord at original; split at original <;> try contradiction
  rename_i operation first; simp at original; exact original.2 ▸ first

open GrantRecovery.State in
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
  unfold SuccessfulOffer; intro req d
  obtain ⟨offers, reads, i, page, atOffer, atRead⟩ := comparison
  obtain ⟨state, rows⟩ := faithful _ _ _ _ page
  have hit : ledger.lookupGrantReceipt key g.operation req = some (.recorded (.granted g.assignment)) := by
    rw [rows, List.getElem?_map, Array.getElem?_toList, atOffer] at atRead; simpa [operation, req] using atRead
  have record := record_of_lookup hit
  obtain ⟨earlier, prior, _, found, steps⟩ := issued_of_record reachable record
  refine ⟨record, ⟨earlier, prior, found, steps⟩, ?_⟩
  have won : ledger.authority key = .terminal g.assignment .succeeded := by rw [state]; cases entry <;> cases success; cases assigned; rfl
  obtain ⟨n, now, change⟩ := assignment_change steps (by rw [earlier.pending_dispatch_authority key found]; rfl)
  rw [won] at now; cases Option.some.inj now
  have latest := (change.resolve_left (Nat.lt_irrefl _)).2.trans (latest_pending found)
  have chosen : ledger.successfulDispatch key = some d := by simp [successfulDispatch, won, currentRecord, latest, record, req, d]
  obtain ⟨_, _, _, fixed⟩ := successful_of_steps reachable won
  exact fun later path => (fixed later path).trans ((fixed ledger .refl).symm.trans chosen)

end Grant

end Hydra.Controller.BuildIngress.Session
