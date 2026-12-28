module

public import HydraQueuePostgres.Issuer
public import HydraQueuePostgres.Setup
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraWorkerServerLaws.Grpc
import all HydraQueuePostgres.Issuer
import all HydraQueuePostgres.Setup
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import all Lean.Data.Json.Basic

/-! What does a successful `--inspect-fleet` let its caller conclude? Ordered
local reads and routing checks, not a simultaneous snapshot. Installation
identity, retained progress and settlement require independent comparisons. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation

open Lean (Json toJson)
open Hydra.WP Hydra.Sql.Postgres

/-- The fixed service handles, in observation order. -/
public def services : List String :=
  ["source_a", "ledger_a", "journal_a", "source_b", "ledger_b", "journal_b", "managed"]

/-- One local response. The name, cluster and OID come from the actual parsed
installation, not the supplied service file. Distinctness uses the last two. -/
public def Snapshot (psql file : System.FilePath) (name : String) (s : World)
    (row : (String × Nat) × String × Json) (t : World) : Prop :=
  let svc : Service := ⟨psql, file, name⟩
  ∃ raw pins db, svc.observation.query "SELECT evidence FROM hydra_fleet_observer.snapshot" s = .ok raw t ∧
    Json.parse raw = .ok row.2.2 ∧ row.2.1 = name ∧
    row.2.2.getObjVal? "installation" = .ok pins ∧ pins.getObjValAs? String "db" = .ok db ∧
    pins.getObjValAs? String "sysId" = .ok row.1.1 ∧ pins.getObjValAs? Nat "oid" = .ok row.1.2 ∧
    pins.getObjValAs? String "kind" = .ok (name.takeWhile (· != '_')).toString

/-- Exact installation field lookup used by inspection. -/
public def pin (report : Json) (service field : String) : Except String String := do
  let installation ← (← report.getObjVal? service).getObjVal? "installation"
  installation.getObjValAs? String field

/-- Local agreement does not exclude swapping two entire lanes. -/
public def Aligned (report : Json) : Prop :=
  ∃ a b ja jb, pin report "source_a" "ledgerHistory" = .ok a ∧ pin report "ledger_a" "lineage" = .ok a ∧
    pin report "source_b" "ledgerHistory" = .ok b ∧ pin report "ledger_b" "lineage" = .ok b ∧
    pin report "journal_a" "authority" = .ok ja ∧ pin report "journal_b" "authority" = .ok jb ∧ ja ≠ jb

private theorem decoded (pins : Json) (x : DbOidRow) :
    Lean.fromJson? pins = .ok x ↔ pins.getObjValAs? String "db" = .ok x.db ∧
    pins.getObjValAs? String "sysId" = .ok x.sysId ∧ pins.getObjValAs? Nat "oid" = .ok x.oid := by
  rcases x with ⟨⟨db, sys⟩, oid⟩
  change instFromJsonDbOidRow.fromJson pins = _ ↔ _
  unfold instFromJsonDbOidRow.fromJson
  cases pins.getObjValAs? String "db" <;> cases pins.getObjValAs? String "sysId" <;>
    cases pins.getObjValAs? Nat "oid" <;> simp [bind, Except.bind, Except.mapError, pure, Except.pure, and_assoc]

private theorem checked {α β : Type} (x : Except String α) (f : α → IO β) (b : β) (s t : World) :
    (IO.ofExcept x >>= f) s = .ok b t ↔ ∃ a, x = .ok a ∧ f a s = .ok b t := by
  simp [EIO.bind_ok_iff, IO.ofExcept_ok_iff]

private theorem guard_ok {α : Type} (p : Prop) [Decidable p] (e : IO.Error)
    (yes : IO α) (k : Unit → IO α) (a : α) (s t : World) :
    (if p then yes else throw e >>= k) s = .ok a t ↔ p ∧ yes s = .ok a t := by
  split <;> simp_all [EIO.bind_throw_eq]

private theorem reject_ok {α : Type} (p : Prop) [Decidable p] (e : IO.Error)
    (yes : IO α) (k : Unit → IO α) (a : α) (s t : World) :
    (if p then throw e >>= k else yes) s = .ok a t ↔ ¬p ∧ yes s = .ok a t := by
  split <;> simp_all [EIO.bind_throw_eq]

private theorem ite_bind {α β : Type} (p : Prop) [Decidable p] (a b : IO α) (f : α → IO β) :
    ((if p then a else b) >>= f) = if p then a >>= f else b >>= f := by split <;> rfl

variable {ε Issue Term : Type} [Lean.FromJson Issue] (hooks : SetupHooks ε Issue Term)
  {psql file : System.FilePath} {s t : World}

/-- Successful inspection is exactly seven ordered, checked responses, a
non-aliased, paired report and successful output of that report. -/
public theorem inspected :
    executeCommand hooks (.inspectFleet psql file) s = .ok () t ↔
    ∃ rows u, Traversal (Snapshot psql file) services s rows u ∧ (rows.map Prod.fst).Nodup ∧
      Aligned (Json.mkObj (rows.map Prod.snd)) ∧ IO.println (Json.mkObj (rows.map Prod.snd)).compress u = .ok () t := by
  rw [executeCommand, inspectFleet]
  rw [EIO.bind_ok_iff]
  refine exists_congr fun rows => exists_congr fun w => and_congr ?_ ?_
  · apply List.mapM_ok_iff
    intro name u row v
    rw [EIO.bind_ok_iff]
    simp only [checked, decoded, beq_iff_eq, guard_ok, EIO.pure_ok_iff]
    constructor
    · rintro ⟨raw, _, q, _, parsed, pins, get, id, ⟨db, sys, oid⟩, _, kind, rfl, rfl, rfl⟩
      exact ⟨raw, pins, _, q, parsed, rfl, get, db, sys, oid, kind⟩
    · rcases row with ⟨⟨i, n⟩, k, j⟩
      rintro ⟨raw, pins, db, q, parsed, h, get, d, sys, oid, kind⟩
      change k = name at h; subst k
      exact ⟨raw, v, q, j, parsed, pins, get, ⟨⟨db, i⟩, n⟩, ⟨d, sys, oid⟩, _, kind, rfl, rfl, rfl⟩
  · simp only [List.allDistinct_eq_true_iff_nodup, guard_ok, List.forIn_cons, List.forIn_nil,
      bind_assoc, checked, beq_iff_eq, reject_ok, pure_bind, ite_bind]
    apply and_congr_right; intro _
    constructor
    · rintro ⟨_, ha, _, la, rfl, _, hb, _, lb, rfl, _, j, _, k, ne, out⟩
      exact ⟨⟨_, _, _, _, ha, la, hb, lb, j, k, ne⟩, out⟩
    · rintro ⟨⟨a, b, x, y, ha, la, hb, lb, j, k, ne⟩, out⟩
      exact ⟨a, ha, a, la, rfl, b, hb, b, lb, rfl, x, j, y, k, ne, out⟩

open Std.WP

private theorem preserve_decode (P : World → Prop) {α : Type} (x : Except String α) :
    Triple (IO.ofExcept x) P (fun _ => P) (fun _ => P) := by
  exact Triple.intro fun u h => (Spec.ofExcept_IO x (fun _ => P) (fun _ => P)).le_wp u
    ⟨fun _ _ => h, fun _ _ => h⟩

private theorem abort {α β : Type} (P : World → Prop) (e : IO.Error) (f : α → IO β) :
    Triple ((throw e : IO α) >>= f) P (fun _ => P) (fun _ => P) := by
  apply Triple.intro; intro u h; rw [EIO.wp_apply_eq, EIO.bind_throw_eq]; exact h

/-- Preserve *any* database invariant preserved by each observer query and
stdout, also on errors. In particular no setup/writer capability is needed,
not even as a fallback on loss of a connection or failed validation. -/
public theorem read_only (P : World → Prop)
    (reader : ∀ name ∈ services, Triple
      ((Service.mk psql file name).observation.query "SELECT evidence FROM hydra_fleet_observer.snapshot")
      P (fun _ => P) (fun _ => P))
    (stdout : ∀ text : String, Triple (IO.println text) P (fun _ => P) (fun _ => P)) :
    Triple (executeCommand hooks (.inspectFleet psql file)) P (fun _ => P) (fun _ => P) := by
  rw [executeCommand, inspectFleet]
  refine Triple.bind _ _ (fun _ => P) (Spec.list_mapM (fun _ _ _ => P) ?_) ?_
  intro pref name suff h _
  have mem : name ∈ services := by unfold services; rw [h]; simp
  refine Triple.bind _ _ (fun _ => P) (reader name mem) ?_
  intro raw
  rotate_left
  intro rows
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, ite_bind, pure_bind]
  all_goals
    repeat' first
      | exact stdout _
      | exact Triple.pure _ (fun _ h => h)
      | exact abort P _ _
      | (refine Triple.bind _ _ (fun _ => P) (preserve_decode P _) ?_; intro)
      | split

/-- Reconstructing the traversal for the very same execution cannot choose
different rows. No determinism across separate invocations is assumed. -/
public theorem same_rows {names rows more u v}
    (one : Traversal (Snapshot psql file) names s rows u)
    (two : Traversal (Snapshot psql file) names s more v) : rows = more := by
  induction one generalizing more v with
  | nil => cases two; rfl
  | cons first _ ih =>
    cases two with
    | cons other tail =>
      rcases first with ⟨_, _, _, q, r, h, p, _, i, o, _⟩
      rcases other with ⟨_, _, _, q', r', h', p', _, i', o', _⟩
      cases q.symm.trans q'; have j := Except.ok.inj (r.symm.trans r')
      rw [j] at p; cases p.symm.trans p'
      rw [ih tail]
      exact congrArg (· :: _) (Prod.ext (Prod.ext (Except.ok.inj (i.symm.trans i'))
        (Except.ok.inj (o.symm.trans o'))) (Prod.ext (h.trans h'.symm) j))

/-- No successful fallback on a missing read, wrong kind, database alias,
crossed lineage, malformed pin or repeated authority in this run. -/
public theorem refused
    (bad : ∀ rows u, Traversal (Snapshot psql file) services s rows u →
      ¬(rows.map Prod.fst).Nodup ∨ ¬Aligned (Json.mkObj (rows.map Prod.snd))) :
    ∃ e t, executeCommand hooks (.inspectFleet psql file) s = .error e t := by
  cases run : executeCommand hooks (.inspectFleet psql file) s with
  | error => exact ⟨_, _, rfl⟩
  | ok =>
    obtain ⟨rows, u, reads, unique, aligned, _⟩ := (inspected hooks).mp run
    exact (bad _ _ reads).elim (fun h => (h unique).elim) (fun h => (h aligned).elim)

/-- A specific observed alias, crossed lane or repeated authority suffices. -/
public theorem rejected_report {rows}
    (reads : Traversal (Snapshot psql file) services s rows t)
    (bad : ¬(rows.map Prod.fst).Nodup ∨ ¬Aligned (Json.mkObj (rows.map Prod.snd))) :
    ∃ e u, executeCommand hooks (.inspectFleet psql file) s = .error e u := by
  apply refused hooks
  intro more _ other; rw [← same_rows reads other]; exact bad

private theorem keys {names rows} (tr : Traversal (Snapshot psql file) names s rows t) :
    (rows.map Prod.snd).map Prod.fst = names := by
  induction tr with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨_, _, _, _, _, name, _⟩ := h
    simp only [List.map_cons, name, ih]

/-- Each handle in the printed object names its own response; construction
of the JSON object has not overwritten an earlier observation. -/
public theorem local_read {rows name} (tr : Traversal (Snapshot psql file) services s rows t)
    (mem : name ∈ services) :
    ∃ id row u v, Snapshot psql file name u (id, name, row) v ∧
      (Json.mkObj (rows.map Prod.snd)).getObjVal? name = .ok row := by
  have uniq : ((rows.map Prod.snd).map Prod.fst).Nodup := by rw [keys tr]; unfold services; decide
  rw [← keys tr] at mem
  obtain ⟨_, pair, rfl⟩ := List.mem_map.mp mem
  obtain ⟨x, xmem, rfl⟩ := List.mem_map.mp pair
  obtain ⟨i, hi⟩ := List.getElem?_of_mem xmem
  obtain ⟨_, u, v, _, snap⟩ := tr.getElem? hi
  rcases snap with ⟨raw, pins, db, q, r, h, rest⟩
  refine ⟨x.1, x.2.2, u, v, ⟨raw, pins, db, h ▸ q, r, rfl, h ▸ rest⟩, ?_⟩
  simp only [Json.mkObj, Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?]
  rw [Std.TreeMap.Raw.getElem?_ofList_of_mem (Std.compare_eq_iff_eq.mpr rfl) _
    (List.mem_map_of_mem (f := Prod.snd) xmem)]
  · rfl
  · simpa only [List.Nodup, List.pairwise_map, Std.compare_eq_iff_eq] using uniq

/-- OPEN PostgreSQL/transport correspondence. For a provisioned service the
owner supplies the four independent projections at *its statement*, or none
on invalid/missing pins. A failed query may leave no observation. The
primary, principal and read-only predicates concern the actual connection. -/
public def SnapshotCorrespondence (psql file : System.FilePath)
    (primary reader readOnly : String → World → World → Prop)
    (views : String → World → World → Option (Json × Json × Json × Json)) : Prop :=
  ∀ name ∈ services, ∀ s t raw row,
    (Service.mk psql file name).observation.query "SELECT evidence FROM hydra_fleet_observer.snapshot" s =
      .ok raw t → Json.parse raw = .ok row →
    primary name s t ∧ reader name s t ∧ readOnly name s t ∧
    ∃ i p b d, views name s t = some (i, p, b, d) ∧ row.getObjVal? "installation" = .ok i ∧
      row.getObjVal? "progress" = .ok p ∧ row.getObjVal? "balances" = .ok b ∧ row.getObjVal? "delivery" = .ok d

/-- The conditional local guarantee. No single world is required to be
shared by all seven snapshots. Even two equal replies cannot exclude changes in between. -/
public theorem primary_reads {primary reader readOnly views}
    (adapter : SnapshotCorrespondence psql file primary reader readOnly views)
    (ok : executeCommand hooks (.inspectFleet psql file) s = .ok () t) :
    ∃ report w, IO.println report.compress w = .ok () t ∧ Aligned report ∧
      ∀ name ∈ services, ∃ u v row i p b d, report.getObjVal? name = .ok row ∧
        primary name u v ∧ reader name u v ∧ readOnly name u v ∧ views name u v = some (i, p, b, d) ∧
        row.getObjVal? "installation" = .ok i ∧ row.getObjVal? "progress" = .ok p ∧
        row.getObjVal? "balances" = .ok b ∧ row.getObjVal? "delivery" = .ok d := by
  obtain ⟨rows, w, trace, _, aligned, printed⟩ := (inspected hooks).mp ok
  refine ⟨_, w, printed, aligned, fun name mem => ?_⟩
  obtain ⟨_, row, u, v, ⟨_, _, _, q, parse, _⟩, atName⟩ := local_read trace mem
  obtain ⟨a, b, c, i, p, bal, d, h⟩ := adapter name mem u v _ _ q parse
  exact ⟨u, v, row, i, p, bal, d, atName, a, b, c, h⟩

/-- Revision strings are unbounded. Equal revisions cannot silently change a
route, even on withdrawal. Digests here and below are opaque commitments. -/
public def RouteAdvances (before after : Json) : Prop :=
  ∃ n m : Nat, ∃ x y : String, before = .arr #[toJson (toString n), .str x] ∧
    after = .arr #[toJson (toString m), .str y] ∧ (n < m ∨ (n = m ∧ x = y))

/-- Saved facts are a set, not a count. Every prior directory key must still
be present. A missing view is not an empty floor. -/
public def Retained (before after : Json) : Prop :=
  ∃ facts facts' old new, before.getObjValAs? (List String) "facts" = .ok facts ∧
    after.getObjValAs? (List String) "facts" = .ok facts' ∧ facts ⊆ facts' ∧
    before.getObjVal? "directory" = .ok old ∧ after.getObjVal? "directory" = .ok new ∧
    old.getObj?.isOk ∧ new.getObj?.isOk ∧
    ∀ key entry, old.getObjVal? key = .ok entry → ∃ next, new.getObjVal? key = .ok next ∧ RouteAdvances entry next

/-- Compare against *independently saved* installation objects, including
both journal targets, not merely against the other services in this read. -/
public def MatchesFloor (pins floor : String → Json) (report : Json) : Prop :=
  ∀ name ∈ services, ∃ row i p, report.getObjVal? name = .ok row ∧
    row.getObjVal? "installation" = .ok i ∧ i.compress = (pins name).compress ∧
    row.getObjVal? "progress" = .ok p ∧ Retained (floor name) p

public theorem RouteAdvances.trans {a b c} (h : RouteAdvances a b) (k : RouteAdvances b c) :
    RouteAdvances a c := by
  obtain ⟨n, m, x, y, rfl, rfl, first⟩ := h
  obtain ⟨m', o, z, w, eq, rfl, second⟩ := k
  simp [toJson, Lean.ToJson.toJson] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨n, o, x, w, rfl, rfl, by grind⟩

public theorem Retained.trans {a b c} (h : Retained a b) (k : Retained b c) : Retained a c := by
  obtain ⟨_, _, _, _, fa, fb, ab, da, db, ok, _, step⟩ := h
  obtain ⟨_, _, _, _, fb', fc, bc, db', dc, _, ok', step'⟩ := k
  cases fb.symm.trans fb'; cases db.symm.trans db'
  refine ⟨_, _, _, _, fa, fc, ab.trans bc, da, dc, ok, ok', fun key old prior => ?_⟩
  obtain ⟨mid, hit, first⟩ := step key old prior
  obtain ⟨_, found, later⟩ := step' key mid hit
  exact ⟨_, found, first.trans later⟩

/-- Replacing one fact by another preserves counts. Changing a route at the
old revision is not an advance, regardless of the size of that revision. -/
public theorem stale_controls {x y : String} (different : x ≠ y) (n : Nat) :
    [x].length = [y].length ∧ ¬[x] ⊆ [y] ∧
    ¬RouteAdvances (.arr #[toJson (toString n), .str x]) (.arr #[toJson (toString n), .str y]) := by
  simp [RouteAdvances, different, toJson, Lean.ToJson.toJson]

open Hydra.Agent Hydra.Completion Hydra.Store
open Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
open Hydra.Controller.RealizationHandoff (SelectedIntent)

/-- Successful named placement recovery, including a replan, fixes the
registered alternative and the actual winning receipt. No earlier assignment
can replay those same bytes as its own successful result. -/
public theorem recovered_winner {read c history scope r item key fleet o result}
    (ok : readPlacementResult (fun h b => NativeResult.read h b .named)
      read c history scope r item key fleet s = .ok ⟨o, some result⟩ t) :
    let g := result.grant.row
    let h := g.call.handle g.assignment
    g.call.key = key ∧ (o.inputs result.index).intent = item ∧
    (∀ j, (o.inputs j).call.operation = g.call.operation ↔ j = result.index) ∧
    ∃ u, observe read c history scope r item key fleet s = .ok o u ∧
      Hydra.Completion.Postgres.Evidence.read ResourceReservedPostgres.table
        (DurableQueue.PostgresAdmission.Identity.scopedLedger (resultReader read c).source
          (resultReader read c).ledger c .managedWarm) key u =
        .ok (.terminal (.succeeded result.evidence.encode)) t ∧
      NativeResult.read h result.evidence.encode .named = some result.evidence ∧
      ∀ other, ∀ receipt : NativeResult.Receipt other .named,
        NativeResult.read other result.evidence.encode .named = some receipt → other = h := by
  obtain ⟨_, same, enrolled, _, _, _, unique⟩ := o.unique result.chosen
  refine ⟨same, enrolled, unique, ?_⟩
  set_option experimental.vcgen true in
    apply Triple.of_ok ok; unfold readPlacementResult; vcgen
    all_goals subst_vars
    all_goals first | (rename_i eq; cases eq) | (rename_i eq _; cases eq)
    have checked := ‹NativeResult.read _ _ .named = some _›
    dsimp only
    rw [Grpc.Completion.read_encode checked]
    exact ⟨_, ‹_›, ‹receipt _ _ _ = _›, checked, fun _ _ other => (Grpc.Completion.read_unique other checked).1⟩

local notation "Expected" => Scheduled.Trigger × SelectedIntent × Successor.Observation.Producer ×
  Control.DispatchHandle × ByteArray × Option (Successor.Receipt × Successor.Settlement.PredecessorEvidence)

/-- Exact `predecessor_retirements` fact in both progress and format 7, not
just the name of a digest found somewhere in the lane. -/
public def retirementFact (key : Key) (pred next : UInt64) (mode : String) (evidence : ByteArray) : Json :=
  .arr #["retirement", toJson key.request.toNat, toJson key.generation.toNat, toJson pred.toNat,
    toJson next.toNat, .str mode, .str (Sql.encodeBlob evidence)]

/-- The subset of actual retirement encodings admitted by format 7.
The journal branch is the two-report completed seal; a transfer of the
one retained page is not evidence of this seal. -/
public def retirementRecord : Successor.Settlement.PredecessorEvidence → String × ByteArray
  | .journalQuiescent => ("journal-quiescent",
      (toJson ((2 : Nat), Sql.encodeBlob (Evaluator.IetsJournal.encodeTerminal .completed))).compress.toUTF8)
  | .termination term => ("external-termination", term.render.toUTF8)

/-- Independent predecessor journal requirements for the one-page transfer
shape. Physical attestation and SQL fidelity remain OPEN. -/
public def Retirement (old : Checkpoint.Grant) (ev : Successor.Settlement.PredecessorEvidence)
    (sealed : Bool) (count : Nat) (prior kept : String) : Prop :=
  (count = 1 → prior = kept) ∧
  match ev with
  | .journalQuiescent => sealed = true ∧ count = 2
  | .termination term => term.render.startsWith "host-terminated:" ∧
      term.boundActor.text = s!"eval-{((old.authority.drop 17).take 32).toString}" ∧
      ((sealed = false ∧ count = 1) ∨ (sealed = true ∧ 0 < count))

/-- No singleton may change its whole-page commitment on receiving a late seal. -/
public theorem sealed_singleton {old ev prior kept} (changed : prior ≠ kept) :
    ¬Retirement old ev true 1 prior kept := fun h => changed (h.1 rfl)

/-- Compare the ticket's cited predecessor and replacement with the retained
transfer, then reconstruct both page commitments using the actual authorities,
source bytes and ordered report bytes. `raw` is the external byte commitment. -/
public def TransferMatches (digest : Json → String) (raw : ByteArray → String)
    (tr : Scheduled.Trigger) (item : SelectedIntent) (producer : Successor.Observation.Producer)
    (transfer : Successor.Receipt) (kept pages first : String) : Prop :=
  let old := transfer.original
  let next := transfer.successor
  let k : Key := ⟨tr.run.attempt.invocation, tr.run.attempt.number⟩
  let commit := fun (hashes : List String) (authority : String) (source : ByteArray) =>
    digest (.arr #[toJson hashes, .str authority, .str (Sql.encodeBlob source)])
  old.call.key = k ∧ next.key = k ∧ old.call.operation ≠ next.operation ∧ next.request.expected = some 0 ∧
  producer.operation = next.operation ∧ producer.assignment = 1 ∧ producer.attempt = ⟨k.request, 1⟩ ∧
  old.authority ≠ producer.authority ∧ transfer.retained.attempt = tr.run.attempt ∧
  ∃ work replacement row text citation suffix,
    RemoteEvaluationWork.NamedCapacity.interpret next.request.descriptor = .ok replacement ∧
    replacement.attempt = producer.attempt ∧ replacement.source = producer.source ∧
    replacement.authority = producer.authority ∧ transfer.retained.start = 0 ∧ transfer.retained.terminal = none ∧
    old.work = .ok work ∧ work.attempt = tr.run.attempt ∧ transfer.retained.source = work.source ∧
    transfer.retained.reports = #[row] ∧ row.ordinal = 0 ∧
    String.fromUTF8? item.evidence = some text ∧ Json.parse text = .ok citation ∧
    citation.getObjVal? "predecessorEvaluation" = .ok (toJson (old.call.operation,
      old.call.request.claimant, old.call.request.descriptor)) ∧
    citation.getObjVal? "firstEvaluation" = .ok (toJson (next.request.claimant, next.request.descriptor, (suffix : String))) ∧
    let head := raw row.report.2.toUTF8
    kept = commit [head] old.authority work.source ∧ first = commit [head] producer.authority producer.source ∧
    pages = commit [head, raw suffix.toUTF8] producer.authority producer.source

/-- The expected records are retained externally, not inferred from the
observed cardinalities. Each includes the actual child selection, dispatch
and terminal bytes. The three opaque commitments use PostgreSQL's JSONB
rendering, original report bytes and decimal invocation text respectively. -/
public def RunMatches (digest : Json → String) (raw : ByteArray → String) (invocation : UInt64 → String)
    (report : Json) (lane : String)
    (expected : Expected)
    (tokens : Json × Json × Json × List (String × Json)) : Prop :=
  let (tr, item, producer, winner, bytes, retirement) := expected
  let (source, ledger, managed, journal) := tokens
  let id := tr.run.attempt.invocation
  let i := Json.str (invocation id)
  let enrollment := Json.str (digest (toJson #[toString id, Sql.encodeBlob tr.scope.toUTF8,
    Sql.encodeBlob tr.run.request, Sql.encodeBlob tr.run.binding]))
  let trigger := Json.str (digest (toJson (tr.scope, Sql.encodeBlob tr.token,
    Sql.encodeBlob tr.run.request, Sql.encodeBlob tr.run.binding)))
  let fact := fun x => Json.str (digest x)
  let retained := fun name witness => ∃ row p facts, report.getObjVal? name = .ok row ∧
    row.getObjVal? "progress" = .ok p ∧ p.getObjValAs? (List String) "facts" = .ok facts ∧ witness ∈ facts
  let page := fun pages attempt complete count first => Json.arr #[i, .null, .null, .str pages,
    .arr #[toJson (attempt : Nat), .bool complete, toJson (count : Nat), .str first]]
  tr.run.attempt.number = 0 ∧ item.origin.attempt = tr.run.attempt ∧ winner.key.generation = 0 ∧
  (∃ receipt, NativeResult.read winner bytes .named = some receipt ∧
    receipt.result.outputName = item.origin.selection ∧ receipt.result.targetStore = "local" ∧
    receipt.result.storeDir = "/nix/store") ∧
  retained "managed" (digest (.arr #[.str "child", toJson winner.key.request.toNat, toJson id.toNat, 0,
    .str (toString item.ordinal), .str (Sql.encodeBlob (toJson item.origin.name).compress.toUTF8),
    .str (Sql.encodeBlob item.origin.selection.toUTF8), .str (Sql.encodeBlob item.evidence)])) ∧
  retained "managed" (digest (.arr #[.str "result", toJson winner.key.request.toNat, 0,
    toJson winner.dispatch.operation.toNat, .str "succeeded", .str (Sql.encodeBlob bytes)])) ∧
  source = .arr #[i, enrollment, .null, .null, trigger] ∧
  ∃ selection pages extra, ledger = .arr #[i, enrollment, selection, .str pages, extra] ∧
    managed = .arr #[i, .null, selection, .null, .null] ∧
    ((extra = .null ∧
      retirement = none ∧ producer.assignment = 0 ∧ producer.attempt = tr.run.attempt ∧
      ∃ text citation head policy claimant descriptor reportText first,
        String.fromUTF8? item.evidence = some text ∧ Json.parse text = .ok citation ∧
        citation.getObjVal? "headlessReport" = .ok head ∧
        citation.getObjValAs? (String × String × String) "firstEvaluation" = .ok (claimant, descriptor, reportText) ∧
        citation.getObjValAs? (String × String × String) "managedEvaluation" = .ok (policy, toString id, "0") ∧
        head.getObjValAs? String "operation" = .ok (toString producer.operation) ∧
        head.getObjValAs? String "authority" = .ok producer.authority ∧
        head.getObjValAs? String "binding" = .ok (Sql.encodeBlob producer.source) ∧
        selection = fact (.arr #[.str (toString id), "0", .str (toString producer.operation), "0",
          .str claimant, .str descriptor,
          .str policy, .str (toString item.ordinal), toJson item.origin.name, .str reportText,
          .str producer.authority, .str (Sql.encodeBlob producer.source)]) ∧
        journal = [(producer.authority, page pages 0 true (item.ordinal + 1) first)]) ∨
     (item.ordinal = 1 ∧ selection = fact (.arr #[.str (toString winner.key.request), .str (Sql.encodeBlob item.evidence)]) ∧
      ∃ transfer ev kept prior sealed count first,
        retirement = some (transfer, ev) ∧
        TransferMatches digest raw tr item producer transfer kept pages first ∧
        Retirement transfer.original ev sealed count prior kept ∧
        let (mode, evidence) := retirementRecord ev
        let witness := digest (retirementFact ⟨id, tr.run.attempt.number⟩ transfer.original.call.operation
          transfer.successor.operation mode evidence)
        extra = .arr #[trigger, .str mode, .str kept, .str witness] ∧ retained ("ledger_" ++ lane) witness ∧
        journal = [(transfer.original.authority, page prior 0 sealed count kept),
          (producer.authority, page pages 1 true 2 first)]))

/-- A transferred token must cite *this* independently expected retirement,
even if an unrelated one was also present in the lane's retained facts. -/
public theorem RunMatches.retirement {digest raw invocation report lane tr item producer winner bytes transfer ev
    source ledger managed journal}
    (checked : RunMatches digest raw invocation report lane (tr, item, producer, winner, bytes, some (transfer, ev))
      (source, ledger, managed, journal)) :
    let evidence := retirementRecord ev
    let key : Key := ⟨tr.run.attempt.invocation, tr.run.attempt.number⟩
    let witness := digest (retirementFact key transfer.original.call.operation transfer.successor.operation
      evidence.1 evidence.2)
    ∃ extra, ledger.getArrVal? 4 = .ok extra ∧ extra.getArrVal? 1 = .ok (.str evidence.1) ∧
      extra.getArrVal? 3 = .ok (.str witness) ∧
      ∃ row p facts, report.getObjVal? ("ledger_" ++ lane) = .ok row ∧ row.getObjVal? "progress" = .ok p ∧
        p.getObjValAs? (List String) "facts" = .ok facts ∧ witness ∈ facts := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _, direct | transferred⟩ := checked
  · cases direct.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, same, _, _, rfl, retained, _⟩ := transferred
  cases same
  exact ⟨_, rfl, rfl, rfl, retained⟩

/-- Crossed-retirement control. Different archived commitments cannot be
interchanged in an otherwise matching transfer token. No assumption of
injectivity of the external commitment function. -/
public theorem crossed_retirement {digest raw invocation report lane tr item producer winner bytes transfer ev
    source ledger managed journal extra other}
    (checked : RunMatches digest raw invocation report lane (tr, item, producer, winner, bytes, some (transfer, ev))
      (source, ledger, managed, journal))
    (atExtra : ledger.getArrVal? 4 = .ok extra)
    (different : other ≠ digest (retirementFact ⟨tr.run.attempt.invocation, tr.run.attempt.number⟩
      transfer.original.call.operation transfer.successor.operation (retirementRecord ev).1 (retirementRecord ev).2)) :
    extra.getArrVal? 3 ≠ .ok (.str other) := by
  obtain ⟨_, read, _, witness, _⟩ := checked.retirement
  cases atExtra.symm.trans read
  exact fun crossed => different (Json.str.inj (Except.ok.inj (crossed.symm.trans witness)))

/-- Format 7 comparison is a bag equality. Rows with equal invocations must
not be collapsed, and an invalid row is not a successful delivery. -/
public def Tokens (report : Json) (service : String) (expected : List Json) : Prop :=
  ∃ row delivery actual, report.getObjVal? service = .ok row ∧ row.getObjVal? "delivery" = .ok delivery ∧
    delivery.getObjValAs? Nat "format" = .ok 7 ∧ delivery.getObjValAs? Nat "invalid" = .ok 0 ∧
    delivery.getObjValAs? (List Json) "tokens" = .ok actual ∧ actual.Perm expected

/-- Pool the journals: both lanes can use one primary. A transfer contributes
*two* records for the same invocation, not two logical realizations. -/
public def Delivered (digest : Json → String) (raw : ByteArray → String) (invocation : UInt64 → String) (report : Json)
    (a b : List Expected) : Prop :=
  a ++ b ≠ [] ∧ ∃ x y ja jb,
    List.Forall₂ (RunMatches digest raw invocation report "a") a x ∧
    List.Forall₂ (RunMatches digest raw invocation report "b") b y ∧
    Tokens report "source_a" (x.map Prod.fst) ∧ Tokens report "ledger_a" (x.map (·.2.1)) ∧
    Tokens report "source_b" (y.map Prod.fst) ∧ Tokens report "ledger_b" (y.map (·.2.1)) ∧
    Tokens report "managed" ((x ++ y).map (·.2.2.1)) ∧
    Tokens report "journal_a" ja ∧ Tokens report "journal_b" jb ∧
    ∃ authA authB, pin report "journal_a" "authority" = .ok authA ∧
      pin report "journal_b" "authority" = .ok authB ∧
      (ja.map (authA, ·) ++ jb.map (authB, ·)).Perm ((x ++ y).flatMap (·.2.2.2))

/-- All three counters on each reservation authority. A terminal failure
may clear all three; none of them establishes successful delivery. -/
public def Balanced (report : Json) : Prop :=
  ∀ service ∈ ["ledger_a", "ledger_b", "managed"], ∃ row b,
    report.getObjVal? service = .ok row ∧ row.getObjVal? "balances" = .ok b ∧
    ∀ field ∈ ["unfinished", "held", "unpaired"], b.getObjValAs? Nat field = .ok 0

/-- The first two actions of the successful issuer inspection are precisely
those of `groupTrigger`. This is not a second lookup at a later cut. -/
public theorem inspected_trigger {link render scope token placement authority mkRender found}
    (ok : Successor.Observation.inspectAnyGroup link render scope token placement authority mkRender s =
      .ok (some found) t) :
    ∃ tr u, Reconcile.groupTrigger link scope token placement s = .ok tr u := by
  unfold Successor.Observation.inspectAnyGroup at ok
  obtain ⟨l, v, verified, rest⟩ := OptionT.bind_some ok
  obtain ⟨tr, u, lookup, _⟩ := OptionT.bind_some rest
  exact ⟨tr, u, EIO.bind_ok_iff.mpr ⟨l, v, OptionT.lift_some verified, OptionT.lift_some lookup⟩⟩

/-- Checking an independent trigger against the inspection's initial read
also fixes the original evaluator proposal and the exact comparison result
before either the direct or successor child lookup. -/
public theorem checked_trigger {link render placement authority mkRender found w} {tr : Scheduled.Trigger}
    (ok : Successor.Observation.inspectAnyGroup link render tr.scope tr.token placement authority mkRender s =
      .ok (some found) t)
    (expected : Reconcile.groupTrigger link tr.scope tr.token placement s = .ok tr w) :
    ∃ l v registration call original u view z,
      verifiedGroup link s = .ok l v ∧
      Scheduled.lookupPlacement l.evaluator tr.scope tr.token placement v = .ok (tr.run, registration) w ∧
      Scheduled.proposalAt l tr authority placement.claimant w = .ok (call, original) u ∧
      ResourceReservedPostgres.Decision.read l.evaluator.readTx l.evaluator.config.pin
        l.evaluator.config.pool l.evaluator.config.limits call .ordinary u = .ok view z := by
  unfold Successor.Observation.inspectAnyGroup at ok
  obtain ⟨l, v, verified, rest⟩ := OptionT.bind_some ok
  obtain ⟨seen, stop, trigger, rest⟩ := OptionT.bind_some rest
  have read := OptionT.lift_some trigger
  have lookup := OptionT.lift_some verified
  unfold Reconcile.groupTrigger at expected
  rw [EIO.bind_of_ok _ lookup] at expected
  cases read.symm.trans expected
  obtain ⟨⟨call, orig⟩, u, proposal, rest⟩ := OptionT.bind_some rest
  obtain ⟨view, z, decision, _⟩ := OptionT.bind_some rest
  have matchesRun : ∃ registration, Scheduled.lookupPlacement l.evaluator tr.scope tr.token placement v =
      .ok (tr.run, registration) w := by
    set_option experimental.vcgen true in
      apply Triple.of_ok expected; unfold Reconcile.triggerAt; vcgen; subst_vars
      have runEq := congrArg Scheduled.Trigger.run ‹Scheduled.Trigger.mk _ _ _ = tr›
      rw [← runEq]; exact ⟨_, ‹_›⟩
  obtain ⟨registration, equal⟩ := matchesRun
  exact ⟨l, v, registration, call, orig, u, view, z, lookup, equal, OptionT.lift_some proposal,
    OptionT.lift_some decision⟩

/-- Authority evidence compared with the original run, producer and child.
The open and inspection start at the very same states as on the successful
issuer path. SQL fidelity of the protected histories remains OPEN. -/
public def Recorded (render : Array ResourceReservation.Limit → Render) (psql : System.FilePath)
    (p : Issuer.PublishedRecovery) (config : Json) (tr : Scheduled.Trigger) (item : SelectedIntent)
    (producer : Successor.Observation.Producer) (winner : Control.DispatchHandle) (bytes : ByteArray)
    (s t : World) : Prop :=
  let env : Issuer.HistoryEnv := ⟨psql, p.managedWarmQueue, p.project, p.jobset⟩
  ∃ token receipt, token.toUTF8 = tr.token ∧ tr.scope = (toJson (p.project, p.jobset)).compress ∧
    Issuer.recoverPublishedSchema.decode config (s!"unsupported grouped issuer field: {·}") = .ok (true, p) ∧
    Issuer.validPublicationPolicy token p.project p.jobset p.receiver p.directory env.queue ∧
    NativeResult.read winner bytes .named = some receipt ∧
    Issuer.readPublishedFor render (fun h b => NativeResult.read h b .named) true env env.queue config tr.scope token s =
      .ok (winner.key.request, winner.key.generation, winner.dispatch.assignment, ⟨winner, receipt⟩) t ∧
    ∃ authority e d link u v w,
      (Issuer.openReadOnlyGroupLinkM render "write during grouped publication observation").run env s =
        .ok (authority, e, d, link) u ∧
      Reconcile.groupTrigger link tr.scope tr.token env.queue.evaluationPlacement u = .ok tr v ∧
      Successor.Observation.inspectAnyGroup link (render d.config.limits) tr.scope tr.token
        env.queue.evaluationPlacement authority (some render) u = .ok (some (producer, some (item, winner.key))) w

/-- A retry identity does not let an independent expectation replace the run
or its selected intent, even when both recoveries cite the same winner. -/
public theorem Recorded.unique {render p config tr item producer winner bytes tr' item' producer' winner' bytes' t'}
    (one : Recorded render psql p config tr item producer winner bytes s t)
    (two : Recorded render psql p config tr' item' producer' winner' bytes' s t')
    (same : tr.token = tr'.token) :
    tr.run = tr'.run ∧ item = item' ∧ producer = producer' ∧ winner.key = winner'.key := by
  obtain ⟨_, _, _, scope, _, _, _, _, _, _, _, _, _, _, _, opened, trigger, child⟩ := one
  obtain ⟨_, _, _, scope', _, _, _, _, _, _, _, _, _, _, _, opened', trigger', child'⟩ := two
  cases opened.symm.trans opened'
  rw [scope.trans scope'.symm, same] at trigger child
  cases trigger.symm.trans trigger'
  have pairs := (EST.Out.ok.inj (child.symm.trans child')).1
  simp only [Option.some.injEq, Prod.mk.injEq] at pairs
  exact ⟨rfl, pairs.2.1, pairs.1, pairs.2.2⟩

/-- Recover the exact joined observation in the issuer, including migration
resolution between the expected child read and the named placement read. -/
public theorem Recorded.placement {render p config tr item producer winner bytes}
    (ok : Recorded render psql p config tr item producer winner bytes s t) :
    let c := p.managedWarmQueue
    ∃ authority e d link v z w r limits policy u o result,
      (Issuer.openReadOnlyGroupLinkM render "write during grouped publication observation").run
        ⟨psql, c, p.project, p.jobset⟩ s = .ok (authority, e, d, link) v ∧
      Reconcile.groupTrigger link tr.scope tr.token c.evaluationPlacement v = .ok tr z ∧
      Successor.Observation.inspectAnyGroup link (render d.config.limits) tr.scope tr.token
        c.evaluationPlacement authority (some render) v = .ok (some (producer, some (item, winner.key))) w ∧
      GroupExpansion.resolveRuleForItem e.ledger d.ledger (Sql.encodeBlob (ScheduledObservation.groupPolicyBytes link))
        c.rule d.config.limits item w = .ok (r, limits, policy) u ∧
      readPlacementResult (fun h b => NativeResult.read h b .named)
        (fun sql => readOnlyTx "write during grouped publication observation" d.ledger sql true)
        d.config c.wireHistory c.scope r item winner.key (some (c.rule.placements.map (·.claimant))) u =
        .ok ⟨o, some result⟩ t ∧ winner = result.grant.row.call.handle result.grant.row.assignment ∧
      result.evidence.encode = bytes := by
  obtain ⟨token, _, same, _, _, _, checked, issued, _, _, _, _, _, _, _, opened, trigger, child⟩ := ok
  have canonical := Grpc.Completion.read_encode checked
  set_option experimental.vcgen true in
    apply Triple.of_ok issued; unfold Issuer.readPublishedFor; vcgen; subst_vars
    rename_i opened' _ _ _ _ _ _ _ resolved _ _ _ eq fetched read
    rw [same] at fetched
    cases opened.symm.trans opened'
    cases child.symm.trans fetched
    have pair := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj eq).2).2).2
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, opened, trigger, child, resolved, read, ?_, ?_⟩
    · exact (congrArg Sigma.fst pair).symm
    · exact congrArg (fun x => x.2.encode) pair

/-- The exact receiving name derived by `recoverPublished`, not a caller-
selected scope or a path reused by another installation or assignment. -/
public def receivingScope (p : Issuer.PublishedRecovery) (h : Control.DispatchHandle) : PublicationEvidence.Scope :=
  ⟨p.receiver, s!"published-{p.managedWarmQueue.wireHistory}-{h.key.request}-{h.key.generation}-{h.dispatch.assignment}",
    "/nix/store"⟩


/-- OPEN service/Nix boundary: an independent record of a signed cold copy
for the given profile and trigger after this authority read, indexed by
occurrence in the recovery window. `copied` relates both event indices,
the authority return and capture interval to status, remote table and the
actual returned receipt. Nix commands alone cannot identify its scope. -/
public def SignedRecovery (nix nixStore : System.FilePath)
    (copied : Nat → Nat → Json → Scheduled.Trigger → World → World → World → String →
      PublicationEvidence.Table → PublicationEvidence.Receipt → Prop)
    (lo hi : Nat) (p : Issuer.PublishedRecovery) (config : Json) (tr : Scheduled.Trigger)
    (winner : Control.DispatchHandle) (bytes : ByteArray) (afterRead : World) : Prop :=
  let scope := receivingScope p winner
  let options := #["--option", "require-sigs", "true"] ++ match p.trustedPublicKey with
    | none => #[]
    | some pub => #["--option", "trusted-public-keys", pub, "--option", "extra-trusted-public-keys", ""]
  ∃ atCopy u v remote receipt received, lo < atCopy ∧ atCopy ≤ hi ∧
    copied lo atCopy config tr afterRead u v "confirmed" remote received ∧
    NativeResult.read winner bytes .named = some receipt ∧
    PublicationEvidence.closureSha256 remote = receipt.closureSha256 ∧
    PublicationEvidence.captureWithVerifyOptions nix ⟨nixStore, "local"⟩ received.scope #[receipt.result.artifact]
      (some remote) options u = .ok received v ∧
    received.scope = scope ∧ received.selector = "local" ∧ received.roots = #[receipt.result.artifact] ∧
    PublicationEvidence.closureSha256 received.table = receipt.closureSha256

/-- Replaying the capture with different scope labels cannot repair a
mismatch on the receipts actually recorded for this recovery. -/
public theorem wrong_receiver {nix nixStore lo hi p config tr winner bytes afterRead}
    {copied : Nat → Nat → Json → Scheduled.Trigger → World → World → World → String →
      PublicationEvidence.Table → PublicationEvidence.Receipt → Prop}
    (wrong : ∀ i u v remote received, lo < i → i ≤ hi →
      copied lo i config tr afterRead u v "confirmed" remote received →
      received.scope ≠ receivingScope p winner) :
    ¬SignedRecovery nix nixStore copied lo hi p config tr winner bytes afterRead := by
  rintro ⟨_, _, _, _, _, _, left, right, copy, _, _, _, same, _⟩
  exact wrong _ _ _ _ _ left right copy same

/-- Even a historical authority answer and a prior cold copy (or a current
`skipped` result) cannot establish recovery without a fresh confirmation. -/
public theorem authority_without_recovery {render p config tr item producer winner bytes nix nixStore lo hi copied}
    (recorded : Recorded render psql p config tr item producer winner bytes s t)
    (stale : ∀ n u v remote received, copied lo n config tr t u v "confirmed" remote received →
      n ≤ lo ∨ hi < n) :
    (∃ r, NativeResult.read winner bytes .named = some r ∧ r.encode = bytes) ∧
      ¬SignedRecovery nix nixStore copied lo hi p config tr winner bytes t := by
  obtain ⟨_, r, _, _, _, _, checked, _⟩ := recorded
  refine ⟨⟨r, checked, Grpc.Completion.read_encode checked⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, h, k, fresh, _⟩
  have := stale _ _ _ _ _ fresh
  omega

/-- One successful bag comparison fixes all multiplicities. In particular,
adding a duplicate cannot be masked by a successful set comparison. -/
public theorem Tokens.exact {report service xs ys} (h : Tokens report service xs) (k : Tokens report service ys) :
    xs.Perm ys := by
  obtain ⟨_, _, _, row, del, _, _, get, perm⟩ := h
  obtain ⟨_, _, _, row', del', _, _, get', perm'⟩ := k
  cases row.symm.trans row'; cases del.symm.trans del'; cases get.symm.trans get'
  exact perm.symm.trans perm'

public theorem Tokens.no_duplicate {report service xs} (h : Tokens report service xs) (row : Json) :
    ¬Tokens report service (row :: xs) := by
  intro k; have := (h.exact k).length_eq; simp at this

/-- In particular, even with zero balances, valid format and no invalid
rows, an empty managed result can never witness expected settlement. -/
public theorem Delivered.not_empty {digest raw invocation report a b}
    (delivery : Delivered digest raw invocation report a b) : ¬Tokens report "managed" [] := by
  obtain ⟨nonempty, x, y, _, _, left, right, _, _, _, _, managed, _⟩ := delivery
  intro empty
  have sizes := (managed.exact empty).length_eq
  rw [List.length_map, List.length_append, ← left.length_eq, ← right.length_eq, ← List.length_append] at sizes
  exact nonempty (List.length_eq_zero_iff.mp sizes)

/-- At separately valid local cuts both ledgers can report zero while
there is never a cut with both empty. Exchange a hold after the first read. -/
public theorem local_not_global :
    ∃ heldA heldB : Nat → Nat, heldA 0 = 0 ∧ heldB 2 = 0 ∧
      ∀ n, 0 < heldA n + heldB n := by
  exact ⟨fun n => if n = 0 then 0 else 1, fun n => if n < 2 then 1 else 0,
    rfl, rfl, fun n => by dsimp only; split <;> split <;> omega⟩

/-- Same counts, same individual commitments, different pairings. -/
public theorem crossed_enrollment {i j a b : String} (different : i ≠ j) (changed : a ≠ b) :
    let original := [(i, a), (j, b)]
    let crossed := [(i, b), (j, a)]
    (original.map Prod.fst).Perm (crossed.map Prod.fst) ∧
      (original.map Prod.snd).Perm (crossed.map Prod.snd) ∧ ¬original.Perm crossed := by
  refine ⟨.refl _, .swap _ _ _, fun perm => ?_⟩
  have bad := perm.mem_iff.mp (show (i, a) ∈ [(i, a), (j, b)] by simp)
  simp [different, changed] at bad

/-- The grouped recovery profile must refer back to both histories in
this report, including the deployment used to name the receiving scope. -/
public def Installed (report : Json) (lane : String) (c : ScheduledConfig.Config) : Prop :=
  let origins := fun name (h : ScheduledConfig.History) =>
    pin report name "evaluationOrigin" = .ok h.evaluationOrigin ∧
    pin report name "realizationOrigin" = .ok h.realizationOrigin ∧
    pin report name "ledgerHistory" = .ok h.ledgerHistory
  origins ("source_" ++ lane) c.evaluator ∧ origins "managed" c.destination ∧
    pin report ("ledger_" ++ lane) "lineage" = .ok c.evaluator.ledgerHistory ∧
    pin report "managed" "wireHistory" = .ok c.wireHistory ∧ pin report "managed" "scope" = .ok c.scope

/-- OPEN for a concrete stable window `(lo, hi]` of the operator's event
log. `ended` indexes the actual inspection and grouped reads; `copied`
records the actual receipt of a fresh signed copy linked to that authority return.
The independent expectation fixes the transfer receipt and retirement evidence
(if applicable), producer, registered child, dispatch and terminal bytes. -/
public def SettlementEvidence (hooks : SetupHooks ε Issue Term) (psql file nix nixStore : System.FilePath)
    (pins floor : String → Json) (digest : Json → String) (raw : ByteArray → String) (invocation : UInt64 → String)
    (render : Array ResourceReservation.Limit → Render) (profile : String → Issuer.PublishedRecovery)
    (config : String → Json) (ended : Nat → World → World → Prop)
    (copied : Nat → Nat → Json → Scheduled.Trigger → World → World → World → String →
      PublicationEvidence.Table → PublicationEvidence.Receipt → Prop)
    (lo hi : Nat) (a b : List Expected) (s t : World) : Prop :=
  executeCommand hooks (.inspectFleet psql file) s = .ok () t ∧
  (∃ i, lo < i ∧ i ≤ hi ∧ ended i s t) ∧
  ∃ rows u, Traversal (Snapshot psql file) services s rows u ∧
    let report := Json.mkObj (rows.map Prod.snd)
    MatchesFloor pins floor report ∧ Balanced report ∧ Delivered digest raw invocation report a b ∧
    ∀ laneRuns ∈ [("a", a), ("b", b)], ∀ run ∈ laneRuns.2,
      let (tr, item, producer, winner, bytes, _) := run
      let p := profile laneRuns.1
      let json := config laneRuns.1
      Installed report laneRuns.1 p.managedWarmQueue ∧
      ∃ i v w, lo < i ∧ i ≤ hi ∧ ended i v w ∧
        Recorded render psql p json tr item producer winner bytes v w ∧
        SignedRecovery nix nixStore copied i hi p json tr winner bytes w

/-- OPEN refinement of the full join in `balances`. The schema owner
supplies independently observed unique grant and slot keys, including
unassigned proposals, and the count of nonterminal requests at that cut. -/
public def BalanceCorrespondence (balances : Json) (unfinished : Nat)
    (grants : List (Key × UInt64)) (slots : List ((Key × UInt64) × Bool)) : Prop :=
  let keys := slots.map Prod.fst
  balances.getObjValAs? Nat "unfinished" = .ok unfinished ∧
  balances.getObjValAs? Nat "held" = .ok (slots.filter Prod.snd).length ∧
  balances.getObjValAs? Nat "unpaired" =
    .ok ((grants.filter (· ∉ keys)).length + (keys.filter (· ∉ grants)).length)

/-- Under the join correspondence, zero unpaired means agreement in both
key directions, even if the counts before joining were already equal. -/
public theorem BalanceCorrespondence.paired {b n grants slots}
    (exactRead : BalanceCorrespondence b n grants slots)
    (zero : b.getObjValAs? Nat "unpaired" = .ok 0) :
    ∀ key, key ∈ grants ↔ key ∈ slots.map Prod.fst := by
  have noGaps := Except.ok.inj (exactRead.2.2.symm.trans zero)
  simp only [Nat.add_eq_zero_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_not] at noGaps
  exact fun k => ⟨noGaps.1 k, noGaps.2 k⟩

/-- A wrong generation can preserve both counts while breaking the join. -/
public theorem wrong_generation {b n} (request op : UInt64)
    (exactRead : BalanceCorrespondence b n [(⟨request, 0⟩, op)] [((⟨request, 1⟩, op), false)]) :
    b.getObjValAs? Nat "unpaired" = .ok 2 := by
  simpa [Key.mk.injEq] using exactRead.2.2

/-- A predecessor observation is never a substitute for the winner's
journal entry. A non-null ledger extra forces two observations even though
the child and its managed delivery occur just once. -/
public theorem RunMatches.journals {digest raw invocation report lane expected source ledger managed journal}
    (checked : RunMatches digest raw invocation report lane expected (source, ledger, managed, journal)) :
    (journal.length = 1 ∧ ledger.getArrVal? 4 = .ok .null) ∨
      (journal.length = 2 ∧ ledger.getArrVal? 4 ≠ .ok .null) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _, direct | transfer⟩ := checked
  · obtain ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := direct
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _, rfl⟩ := transfer
    exact .inr ⟨rfl, by simp [Json.getArrVal?, pure, Except.pure]⟩

/-- A comparison against a reconstructed traversal applies to the very
report passed to stdout, including the independently required balances. -/
public theorem SettlementEvidence.printed {nix nixStore pins floor digest raw invocation render profile config
    ended copied lo hi a b} (ok : SettlementEvidence hooks psql file nix nixStore pins floor digest raw invocation
      render profile config ended copied lo hi a b s t) :
    ∃ report u, IO.println report.compress u = .ok () t ∧ Aligned report ∧ MatchesFloor pins floor report ∧
      Balanced report ∧ Delivered digest raw invocation report a b ∧ ¬Tokens report "managed" [] := by
  obtain ⟨run, _, rows, _, trace, saved, balanced, delivered, _⟩ := ok
  obtain ⟨_, u, reads, _, aligned, printed⟩ := (inspected hooks).mp run
  cases same_rows trace reads
  exact ⟨_, u, printed, aligned, saved, balanced, delivered, delivered.not_empty⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup.FleetObservation
