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
  peel_eio at read
  obtain ⟨_, jsonRead, target, parsed, bytes, evidence, read⟩ := read
  split at read; case isFalse => exact (EIO.throw_bind_ok_absurd read).elim
  cases (EIO.pure_ok read).1
  exact ⟨intent.evidence, target, rfl, parsed,
    eq_of_beq (by assumption : (bytes == intent.evidence) = true) ▸ evidence, _, utf, jsonRead⟩

open ResourceReservedSQLite

-- A vector of the right size could repeat one index. Track the actual traversal.
private theorem at_each_row {α : Type} {n : Nat} (f : Fin n → StateT (List String) IO α)
    (P : Fin n → α → Prop)
    (step : ∀ i lines rest x s t, (f i).run lines s = .ok (x, rest) t → P i x)
    {lines rest : List String} {s t : World} {rows : Vector α n}
    (ok : (Vector.ofFnM f).run lines s = .ok (rows, rest) t) :
    ∀ i : Fin n, P i rows[i] := by
  induction n generalizing lines rest s t with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [Vector.ofFnM_succ, StateT.run_bind] at ok
    obtain ⟨⟨xs, more⟩, u, prior, ok⟩ := EIO.bind_ok ok
    obtain ⟨⟨x, _⟩, _, read, last⟩ := EIO.bind_ok ok
    cases (EIO.pure_ok last).1
    intro i
    rw [Fin.getElem_fin, Vector.getElem_push]
    split
    · rename_i h
      exact ih _ (fun j => P j.castSucc) (fun j => step j.castSucc) prior ⟨i.val, h⟩
    · have eq : i = Fin.last n := by ext; simp; omega
      rw [eq]
      exact step _ _ _ _ _ _ read

/-- Even when keys or operations repeat, a successful page returns every source
at its original position. A supplied winner reader observed that very key and
entry; the database still owes the truth of its replies. -/
public theorem decisionPage_sources {α β : Type} {requests : Array (Key × Array β)}
    {sqlite database : System.FilePath} {lineage : LedgerLineage} {identity binding : String}
    {request : β → UInt64 × GrantRecovery.Request UInt64 String}
    {observe : Option (Key → Authorized.Entry → String → IO α)}
    {page : Vector (Decision requests α) requests.size} {s t : World}
    (ok : decisionPage sqlite database lineage identity binding requests request observe s = .ok page t) :
    ∀ i : Fin requests.size, page[i].index = i ∧ (page[i].key, page[i].offers) = requests[i] ∧
      ∀ parse, observe = some parse → ∃ line a b x,
        parse page[i].key page[i].entry line a = .ok x b ∧ page[i].winner = some x := by
  unfold decisionPage at ok; dsimp only at ok
  split at ok <;> try exact (EIO.throw_bind_ok_absurd ok).elim
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨reply, _, _, ok⟩ := EIO.bind_ok ok
  generalize reply.splitOn "\n" = lines at ok
  rcases lines with _ | ⟨_, _⟩; · exact (EIO.throw_ok_absurd ok).elim
  dsimp only at ok; split at ok <;> try exact (EIO.throw_bind_ok_absurd ok).elim
  unfold decisionPage.decode at ok
  obtain ⟨⟨_, _⟩, _, all, rest⟩ := EIO.bind_ok ok
  dsimp only at rest
  split at rest <;> try exact (EIO.throw_bind_ok_absurd rest).elim
  cases (EIO.pure_ok rest).1
  refine at_each_row _ (fun i (row : Decision requests α) =>
    row.index = i ∧ (row.key, row.offers) = requests[i] ∧
    ∀ parse, observe = some parse → ∃ line a b x,
      parse row.key row.entry line a = .ok x b ∧ row.winner = some x) ?_ all
  intro i lines rest x s t step
  simp only [StateT.run_bind, StateT.run_pure] at step
  obtain ⟨⟨entry, lines⟩, _, _, step⟩ := EIO.bind_ok step
  obtain ⟨⟨_, _⟩, _, seen, step⟩ := EIO.bind_ok step
  obtain ⟨_, _, _, step⟩ := EIO.bind_ok step
  cases (EIO.pure_ok step).1
  refine ⟨rfl, rfl, ?_⟩
  rintro parse rfl
  cases lines with
  | nil => exact (EIO.throw_bind_ok_absurd seen).elim
  | cons line more =>
    simp only [Option.mapM_some, StateT.run, ← bind_pure_comp] at seen
    obtain ⟨⟨x, _⟩, _, read, last⟩ := EIO.bind_ok seen
    cases (EIO.pure_ok last).1
    rw [readRow] at read
    obtain ⟨value, _, called, last⟩ := EIO.bind_ok read
    cases (EIO.pure_ok last).1
    exact ⟨line, _, _, _, called, rfl⟩

/-- The exact singleton request and answer that `observe` uses. -/
private def RunDecisionPage (db : SQLite.Backend) (id : Identity) (key : Key)
    (offers : Array Offer) (entry : Authorized.Entry) (g : Option Grant) (reads : Receipts offers)
    (a b : World) : Prop :=
  ∃ evaluation realization suffix page,
    db.source.splitOn ":" = [evaluation, realization, suffix] ∧
    ResourceReservedSQLite.decisionPage db.sqlite db.queue.ledger
      (SQLiteHistory.atIdentity "hydra_resource_reserved" id.history db.sqlite db.queue.ledger)
      id.scope (evaluation ++ ":" ++ realization) #[(key, offers)]
      (fun p => (p.operation, ⟨p.claimant, none, p.descriptor⟩)) (some (SQLite.winner offers)) a =
        .ok page b ∧ page[0] = ⟨0, entry, some g, reads, key, offers, rfl⟩

/-- The recorded winner came from the callback on the original key and entry. -/
private theorem singleton_page {db : SQLite.Backend} {id : Identity} {key : Key}
    {offers : Array Offer} {entry : Authorized.Entry} {g : Option Grant} {reads : Receipts offers}
    {s t : World} (ran : RunDecisionPage db id key offers entry g reads s t) :
    ∃ row a b, SQLite.winner offers key entry row a = .ok g b := by
  obtain ⟨_, _, _, page, _, ok, one⟩ := ran
  have seen := (decisionPage_sources ok 0).2.2 _ rfl
  simp only [Fin.getElem_fin, Fin.val_zero, one] at seen
  obtain ⟨line, a, b, _, observed, eq⟩ := seen
  cases Option.some.inj eq
  exact ⟨line, a, b, observed⟩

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
  RunDecisionPage := RunDecisionPage
  WinnerRow := fun _ _ entry g p =>
    entry.assignment = some g.assignment ∧
      ∃ (op who row : String) (s t : World),
        row.splitOn ":" = [op, who, toString g.assignment, if g.chargeHeld then "1" else "0"] ∧
        RegistrationSql.decodeUInt64 op s = .ok g.operation t ∧
        who = toString p.claimant
  singleton_page_some := fun ran => by
    obtain ⟨row, a, b, hwin⟩ := singleton_page ran
    obtain ⟨hassign, op, who, hsplit, hdec, hmatch⟩ := winner_fields hwin
    exact ⟨hassign, fun p hp hop => ⟨hassign, op, who, row, a, b, hsplit, hdec, hmatch p hp hop⟩⟩
  observe_ok := fun {_ _ _ _ _ _ expected _ _ _} ⟨_, hsvc, _⟩ h => by
    subst hsvc
    change SQLite.observe _ _ _ _ = _ at h
    unfold SQLite.observe at h
    apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen <;> subst_vars <;> try contradiction
    · intro missing; subst expected; contradiction
    · have aligned := ‹¬expected.any _ = true›
      intro k expectedKey; subst expected
      simpa only [Option.any_some, bne_iff_ne, not_not] using aligned
    · cases ‹Observation.registered _ _ _ _ = Observation.registered _ _ _ _›
      rename_i pageOK idx entry grant replies _ _ source point good _ _
      dsimp only [lineage] at pageOK
      dsimp only [reads] at good
      cases Fin.eq_zero idx
      change (_, _) = (_, offers) at source
      cases source
      refine ⟨_, _, offers, entry, replies, by assumption, by assumption, ?_, rfl, ?_⟩
      · exact ⟨_, _, _, _, by assumption, pageOK, point⟩
      · simpa only [Option.all_eq_true, Nat.anyLTTR_eq_true, Bool.and_eq_true, beq_iff_eq,
          Fin.exists_iff, Fin.getElem_fin, Vector.getElem_cast] using good
    · trivial

end Hydra.Controller.BuildIngress.SQLiteLaws
