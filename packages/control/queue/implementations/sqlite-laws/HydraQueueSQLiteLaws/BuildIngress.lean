module

public import HydraAdmission.LiveAdmission.Placement
public import HydraCompletionApi.AuthorizedCompletion
public import HydraCompletionSQLite.ResourceReserved
public import HydraFoundation.Hex
public import HydraFoundationProof.WP
public import HydraQueue.BuildIngress
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueueLaws.BuildIngress
public import HydraQueueLaws.BuildIngress.Storage
public import HydraQueueSQLite.BuildIngress
public import HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionSQLite.ResourceReserved
import all HydraQueue.BuildIngress
import all HydraQueueSQLite.BuildIngress
import all HydraQueueSQLite.BuildIngress.Read
import all HydraSqlApi.Batch

/-!
# SQLite BuildIngress adapter correspondence laws

Concrete inversion lemmas for the SQLite `BuildIngress` adapter:
`SQLite.openService`, `SQLite.lookup`, `SQLite.submit`, `SQLite.observe`,
`SQLite.evidence`, `SQLite.winner`, `SQLite.readTarget`, `SQLite.frozenBuild?`,
and `ResourceReservedSQLite.decisionPage`.
-/

namespace Hydra.Controller.BuildIngress.SQLiteLaws

open Hydra.Completion Hydra.Controller.BuildIngress Hydra.Controller.BuildIngress.Session
open Hydra.WP Std.WP
open Lean (Json)

/-- A configured SQLite `BuildIngress` service binding. -/
private def Configured (config : Json) (scope : Scope) (service : Service)
    (db : SQLite.Backend) (targets : Array (Build × ByteArray)) : Prop :=
  db.scope = scope ∧ service = ⟨SQLite.submit db targets, SQLite.observe db⟩ ∧
    (config.getObjValAs? (Array Json) "targets" >>= (·.mapM (SQLite.readTarget db.limits))) =
      .ok targets

/-- Every successful `SQLite.openService` returns a `Configured` backend and targets. -/
private theorem selected {config : Json} {scope : Scope} {service : Service} {u v : World}
    (configured : SQLite.openService config u = .ok (scope, service) v) :
    ∃ db targets, Configured config scope service db targets := by
  unfold SQLite.openService at configured; apply Triple.of_ok configured
  set_option experimental.vcgen true in vcgen
  rename_i hpair _; rcases Prod.mk.inj hpair with ⟨hscope, rfl⟩
  exact ⟨_, _, hscope, rfl, by assumption⟩

/-- Evidence accepted by `SQLite.evidence` certifies a local build with canonical SHA-256 hex. -/
private theorem local_target {target : SQLite.Target} {limits : _} {bytes : ByteArray}
    (checked : SQLite.evidence limits target = .ok bytes) :
    target.build.destination = none ∧ ∃ digest,
      Hex.decode target.build.inputManifestSha256 = some digest ∧
      digest.size = 32 ∧ Hex.encode digest = target.build.inputManifestSha256 := by
  unfold SQLite.evidence at checked; dsimp only at checked
  cases parsed : Sql.decodeBlob target.build.inputManifestSha256 <;> rw [parsed] at checked
  · cases checked
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at checked
    split at checked <;> [rename_i h; cases checked]
    exact ⟨h.2, _, parsed, h.1.1.1.1, h.1.1.1.2⟩

/-- Stored target evidence witness in the SQLite `BuildIngress` backend. -/
private def Stored (db : SQLite.Backend) (build : Build) (json : Json)
    (bytes : ByteArray) : Prop :=
  ∃ target : SQLite.Target, target.build = build ∧
    json.getObjValAs? SQLite.Target "directBuild" = .ok target ∧
    SQLite.evidence db.limits target = .ok bytes ∧
    ∃ text, String.fromUTF8? bytes = some text ∧ Json.parse text = .ok json

/-- Every hit from `SQLite.lookup` carries a `Stored` evidence witness. -/
private theorem stored_lookup {db : SQLite.Backend} {id : Identity} {build : Build} {key : Key}
    {json : Json} {a b : World}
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
  obtain ⟨_, _, jsonRead, read⟩ := EIO.bind_ok read; obtain ⟨target, _, parsed, read⟩ := EIO.bind_ok read
  obtain ⟨bytes, _, evidence, read⟩ := EIO.bind_ok read
  split at read; case isFalse => exact (EIO.throw_bind_ok_absurd read).elim
  cases (EIO.pure_ok read).1
  exact ⟨intent.evidence, target, rfl, (IO.ofExcept_ok parsed).1,
    eq_of_beq (by assumption : (bytes == intent.evidence) = true) ▸ (IO.ofExcept_ok evidence).1, _, utf, (IO.ofExcept_ok jsonRead).1⟩

private theorem read_operations
    {f : Input → List String × Array Output → IO (ForInStep (List String × Array Output))}
    (step : ∀ req lines rows s t out, f req (lines, rows) s = .ok out t →
      ∃ tail result, out = .yield (tail, rows.push ((), req.2.1, result)))
    {xs : List Input} {lines rest : List String} {rows seen : Array Output} {s t : World}
    (loop : (forIn xs (lines, rows) f : IO _) s = .ok (rest, seen) t) :
    seen.toList.map (fun x => x.2.1) =
      rows.toList.map (fun x => x.2.1) ++ xs.map (fun x => x.2.1) := by
  induction xs generalizing lines rows s with
  | nil => rw [List.forIn_nil] at loop; exact by have h := (EIO.pure_ok loop).1; simp [(Prod.mk.inj h).2]
  | cons x xs ih =>
    rw [List.forIn_cons] at loop; obtain ⟨out, _, one, more⟩ := EIO.bind_ok loop
    obtain ⟨_, _, rfl⟩ := step _ _ _ _ _ _ one; simpa using ih more

/-- Singleton decision-page inversion for `ResourceReservedSQLite.decisionPage` with `SQLite.winner`. -/
private theorem singleton_page {offers : Array Offer} {sqlite database : System.FilePath}
    {lineage : LedgerLineage} {identity binding : String} {key k : Key}
    {requests : Array Input} {s t : World}
    {entry : Authorized.Entry} {g : Option Grant} {reads : List Output}
    (ok : ResourceReservedSQLite.decisionPage sqlite database lineage identity binding
      #[(key, requests)] (some (SQLite.winner offers)) s = .ok [(k, entry, some g, reads)] t) :
    k = key ∧ (∃ row a b, SQLite.winner offers key entry row a = .ok g b) ∧
      reads.map (fun x => x.2.1) = requests.toList.map (fun x => x.2.1) := by
  unfold ResourceReservedSQLite.decisionPage at ok; dsimp only at ok
  split at ok <;> try exact (EIO.throw_bind_ok_absurd ok).elim
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok; obtain ⟨reply, _, _, ok⟩ := EIO.bind_ok ok
  generalize reply.splitOn "\n" = lines at ok
  rcases lines with _ | ⟨_, lines⟩; · exact (EIO.throw_ok_absurd ok).elim
  dsimp only at ok; split at ok <;> try exact (EIO.throw_bind_ok_absurd ok).elim
  obtain ⟨res, _, loop, done⟩ := EIO.bind_ok ok
  rw [← Array.forIn_toList, List.forIn_cons] at loop; obtain ⟨_, _, one, more⟩ := EIO.bind_ok loop
  rcases lines with _ | ⟨_, _ | ⟨row, lines⟩⟩
  · exact (EIO.throw_bind_ok_absurd one).elim
  · obtain ⟨e, _, _, read⟩ := EIO.bind_ok one; exact (EIO.throw_bind_ok_absurd read).elim
  obtain ⟨e, _, _, read⟩ := EIO.bind_ok one; obtain ⟨decoded, _, win, read⟩ := EIO.bind_ok read
  obtain ⟨⟨rest, seen⟩, _, readsLoop, final⟩ := EIO.bind_ok read
  cases (EIO.pure_ok final).1; dsimp only at more; rw [List.forIn_nil] at more; cases (EIO.pure_ok more).1
  dsimp only at done; split at done <;> try exact (EIO.throw_bind_ok_absurd done).elim
  cases (EIO.pure_ok done).1; rw [← Array.forIn_toList] at readsLoop
  refine ⟨rfl, ⟨row, _, _, win⟩, by simpa using read_operations (fun ⟨⟨⟩, _, _⟩ lines rows s t out ok => by
    rcases lines with _ | ⟨hd, tl⟩ <;> [exact (EIO.throw_bind_ok_absurd ok).elim;
      (apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen; subst_vars; exact ⟨tl, _, rfl⟩)]) readsLoop⟩

private theorem matching_receipt {g : Grant} {reads : List Output}
    (found : reads.any (fun (_, op, r) => op == g.operation && r == some (.recorded (.granted g.assignment)))) :
    ((), g.operation, some (.recorded (.granted g.assignment))) ∈ reads := by
  obtain ⟨⟨⟨⟩, op, r⟩, mem, h⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true, beq_iff_eq] at h; simpa [h.1, h.2] using mem

/-- Master inversion of `SQLite.observe`. -/
private theorem observe_ok {db : SQLite.Backend} {id : Identity} {expected : Option Key}
    {result : Observation} {a b : World}
    (read : SQLite.observe db id expected a = .ok result b) :
    (match result with
      | .absent => True
      | .keyMismatch => expected ≠ none
      | .registered key _ _ _ => ∀ e, expected = some e → e = key) ∧
      ∀ key build decision g, result = .registered key build decision g →
        ∃ mid json offers evaluation realization suffix entry reads,
          SQLite.lookup db id a = .ok (some (build, key, json)) mid ∧
          (DurableQueue.Capacity.Mode.named db.limits).decodePlacements json = .ok offers ∧
          db.source.splitOn ":" = [evaluation, realization, suffix] ∧
          ResourceReservedSQLite.decisionPage db.sqlite db.queue.ledger
            (SQLiteHistory.atIdentity "hydra_resource_reserved" id.history db.sqlite db.queue.ledger)
            id.scope (evaluation ++ ":" ++ realization) #[(key, offers.map requestFor)]
            (some (SQLite.winner offers)) mid = .ok [(key, entry, some g, reads)] b ∧
          entry.observe = decision ∧
          ∀ grant, g = some grant →
            ((), grant.operation, some (GrantRecovery.Result.recorded (.granted grant.assignment))) ∈ reads := by
  refine ⟨?_, ?_⟩
  · unfold SQLite.observe at read; apply Triple.of_ok read
    set_option experimental.vcgen true in vcgen <;> subst_vars <;>
      first | trivial | (cases expected <;> simp_all)
  · intro key build decision g hres; subst hres
    unfold SQLite.observe at read; apply Triple.of_ok read
    set_option experimental.vcgen true in vcgen <;> subst_vars <;> try contradiction
    all_goals
      cases ‹Observation.registered _ _ _ _ = Observation.registered _ _ _ _›
      first
      | (have hpage := ‹ResourceReservedSQLite.decisionPage db.sqlite db.queue.ledger _ id.scope _ _ _ _ = _›
         have ⟨rfl, _⟩ := singleton_page hpage
         exact ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, hpage, rfl, fun _ eq => by cases eq; exact matching_receipt (by assumption)⟩)
      | (have hpage := ‹ResourceReservedSQLite.decisionPage db.sqlite db.queue.ledger _ id.scope _ _ _ _ = _›
         have ⟨rfl, _⟩ := singleton_page hpage
         have : _ = none := Option.eq_none_iff_forall_ne_some.mpr (by assumption); subst this
         exact ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, hpage, rfl, by simp⟩)

/-- Stored target bytes decode to the indexed build. -/
private theorem stored_frozen {db : SQLite.Backend} {build : Build} {json : Json} {bytes : ByteArray}
    (hit : Stored db build json bytes) : SQLite.frozenBuild? bytes = some build := by
  obtain ⟨target, rfl, parsed, _, text, utf, read⟩ := hit
  simp [SQLite.frozenBuild?, utf, read, Except.toOption, parsed]

/-- Approved target entries decode to their configured build. -/
private theorem configured_frozen {config : Json} {scope : Scope} {service : Service}
    {db : SQLite.Backend} {targets : Array (Build × ByteArray)} {build : Build} {bytes : ByteArray}
    (opened : Configured config scope service db targets)
    (selected : targets.find? (·.1 == build) = some (build, bytes)) :
    SQLite.frozenBuild? bytes = some build := by
  have decoded := opened.2.2
  cases h : config.getObjValAs? (Array Json) "targets" <;> simp only [h, Bind.bind, Except.bind] at decoded
  · cases decoded
  rename_i items; rw [Array.mapM_eq_mapM_toList] at decoded
  cases done : items.toList.mapM (SQLite.readTarget db.limits) <;> simp only [done] at decoded; · cases decoded
  cases decoded; have mem : (build, bytes) ∈ _ := List.mem_toArray.mp (Array.mem_of_find?_eq_some selected)
  obtain ⟨item, accepted⟩ : ∃ item, SQLite.readTarget db.limits item = .ok (build, bytes) := by
    have pairs := List.mapM_eq_ok_iff_forall₂.mp done; clear opened done selected; generalize items.toList = l at pairs
    induction pairs with | nil => cases mem | cons first _ ih => rcases List.mem_cons.mp mem with rfl | rest <;> [exact ⟨_, first⟩; exact ih rest]
  unfold SQLite.readTarget at accepted; cases p : SQLite.prepareTarget db.limits item <;> simp only [p, Bind.bind, Except.bind] at accepted; · cases accepted
  split at accepted <;> [cases accepted; cases accepted]; assumption

/-- Inversion of `SQLite.winner` on a winning grant row. -/
private theorem winner_fields {offers : Array Offer} {key : Key} {entry : Authorized.Entry}
    {g : Grant} {row : String} {s t : World}
    (ok : SQLite.winner offers key entry row s = .ok (some g) t) :
    entry.assignment = some g.assignment ∧
      ∃ op who, row.splitOn ":" = [op, who, toString g.assignment, if g.chargeHeld then "1" else "0"] ∧
        RegistrationSql.decodeUInt64 op s = .ok g.operation t ∧
        ∀ p ∈ offers, p.operation = g.operation → who = toString p.claimant := by
  unfold SQLite.winner at ok; apply Triple.of_ok ok
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> try contradiction
  · rename_i hpair; cases hpair; assumption
  · rename_i hsplit _ _ hvalid _ hdec hmatch hpair; cases hpair
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hvalid
    obtain ⟨rfl, rfl | rfl⟩ := hvalid
    all_goals refine ⟨_, _, by simpa using hsplit, hdec, fun p mem eq => ?_⟩; obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem; simpa [eq] using Array.all_eq_true.mp hmatch i hi

/-- Direct SQLite realization registration call for `directIntent`. -/
private def Ensured (db : SQLite.Backend) (id : Identity) (bytes : ByteArray)
    (result : Hydra.Realization.Registration.Result) (a b : World) : Prop :=
  SQLiteRealizationRegistration.ensure db.sqlite db.queue.registrations (SQLite.sourceGuard db)
    ⟨⟨⟨0, 0⟩, ["hydra.adhoc.v1", id.authority, id.history, id.scope, id.token], ""⟩, 0, bytes⟩ a =
      .ok result b

/-- Master inversion of `SQLite.submit`. -/
private theorem submit_ok {db : SQLite.Backend} {targets : Array (Build × ByteArray)}
    {id : Identity} {build : Build} {result : Result} {a b : World}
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
  unfold SQLite.submit at called; apply Triple.of_ok called; set_option experimental.vcgen true in vcgen <;> subst_vars
  · exact .inl ⟨_, _, _, by assumption, rfl⟩
  all_goals have h3 : ∀ {o : Option (Build × Key × Json)}, (∀ a b c, o = some (a, b, c) → False) → o = none :=
    fun h => Option.eq_none_iff_forall_ne_some.mpr fun ⟨a, b, c⟩ => h a b c
  · rename_i hno _ _ hf _ _ hl he; rw [h3 hno] at hl; have hb := Array.find?_some hf; cases eq_of_beq hb; exact .inr ⟨_, hl, .inr ⟨_, hf, .inr (.inl ⟨_, rfl, he⟩)⟩⟩
  · rename_i hno _ _ hf _ hl he; rw [h3 hno] at hl; have hb := Array.find?_some hf; cases eq_of_beq hb; exact .inr ⟨_, hl, .inr ⟨_, hf, .inl ⟨rfl, he⟩⟩⟩
  · rename_i hno _ _ hf _ _ _ _ _ hl he hl2; rw [h3 hno] at hl; have hb := Array.find?_some hf; cases eq_of_beq hb
    exact .inr ⟨_, hl, .inr ⟨_, hf, .inr (.inr ⟨_, _, _, _, he, hl2, rfl⟩)⟩⟩
  · rename_i hno hl hnf; rw [h3 hno] at hl; exact .inr ⟨_, hl, .inl ⟨Option.eq_none_iff_forall_ne_some.mpr fun ⟨a, b⟩ => hnf a b, rfl, rfl⟩⟩

/-- Concrete SQLite conformance instance for the backend-neutral
`BuildIngress.Session.Storage` port, mechanically verifying the real
`SQLite.openService`, `SQLite.lookup`, `SQLite.submit`, `SQLite.observe`,
`SQLite.evidence`, `SQLite.winner`, `SQLite.frozenBuild?`, and
`ResourceReservedSQLite.decisionPage` adapter functions. -/
public def sqliteStorage : Hydra.Controller.BuildIngress.Session.Storage where
  Config := Json
  Backend := SQLite.Backend
  openService := SQLite.openService
  Configured := Configured
  selected := selected
  lookup := SQLite.lookup
  ensured := Ensured
  Stored := Stored
  stored_lookup := stored_lookup
  local_stored := fun ⟨_, hbuild, _, hev, _⟩ => hbuild ▸ local_target hev
  frozenBuild? := SQLite.frozenBuild?
  stored_frozen := stored_frozen
  configured_frozen := configured_frozen
  submit_ok := fun ⟨_, hsvc, _⟩ h => by
    subst hsvc
    exact submit_ok h
  DecodedPlacements := fun db json offers =>
    (DurableQueue.Capacity.Mode.named db.limits).decodePlacements json = .ok offers
  RunDecisionPage := fun db id key offers entry g reads a b =>
    ∃ evaluation realization suffix,
      db.source.splitOn ":" = [evaluation, realization, suffix] ∧
      ResourceReservedSQLite.decisionPage db.sqlite db.queue.ledger
        (SQLiteHistory.atIdentity "hydra_resource_reserved" id.history db.sqlite db.queue.ledger)
        id.scope (evaluation ++ ":" ++ realization) #[(key, offers.map requestFor)]
        (some (SQLite.winner offers)) a = .ok [(key, entry, some g, reads)] b
  WinnerRow := fun _ _ entry g p =>
    entry.assignment = some g.assignment ∧
      ∃ (op who row : String) (s t : World),
        row.splitOn ":" = [op, who, toString g.assignment, if g.chargeHeld then "1" else "0"] ∧
        RegistrationSql.decodeUInt64 op s = .ok g.operation t ∧
        who = toString p.claimant
  singleton_page_some := fun ⟨_, _, _, _, hpage⟩ => by
    obtain ⟨_, ⟨row, a, b, hwin⟩, hops⟩ := singleton_page hpage
    obtain ⟨hassign, op, who, hsplit, hdec, hmatch⟩ := winner_fields hwin
    exact ⟨hassign, hops, fun p hp hop => ⟨hassign, op, who, row, a, b, hsplit, hdec, hmatch p hp hop⟩⟩
  singleton_page_ops := fun ⟨_, _, _, _, hpage⟩ =>
    (singleton_page hpage).2.2
  observe_ok := fun {_ _ _ _ _ _ expected result _ _} ⟨_, hsvc, _⟩ h => by
    subst hsvc
    obtain ⟨hobs, hreg⟩ := observe_ok h
    refine ⟨?_, fun key build decision g hres => ?_⟩
    · cases result with
      | absent => trivial
      | keyMismatch => exact hobs
      | registered k _ _ _ =>
        intro exp hexp
        exact hobs exp hexp
    · obtain ⟨mid, json, offers, evaluation, realization, suffix, entry, reads,
        hlook, hdec, hsrc, hpage, hobs', hgrant⟩ := hreg key build decision g hres
      exact ⟨mid, json, offers, entry, reads, hlook, hdec,
        ⟨evaluation, realization, suffix, hsrc, hpage⟩, hobs', hgrant⟩

end Hydra.Controller.BuildIngress.SQLiteLaws
