module

public import HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraCompletionPostgres.ResourceReserved
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraSqlApi.Batch
import all HydraCompletionPostgres.ResourceReserved

/-! Group expansion must preserve existing obligations across the cut, not merely
make a larger roster readable. The grant guard and activation rows have distinct roles. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion

/-- Reindexing always produces a vector aligned with `newNames`. -/
public theorem reindexChargeVector_size (oldNames newNames : Array String)
    (charges : Array (Option Nat)) :
    (reindexChargeVector oldNames newNames charges).size = newNames.size := by
  simp [reindexChargeVector]

private theorem lookupOldCharge_not_mem : ∀ (entries : List (String × Option Nat)) (name : String),
    (∀ p ∈ entries, p.1 ≠ name) → lookupOldCharge entries name = none
  | [], _, _ => rfl
  | (k, v) :: rest, name, h => by
    have hk : k ≠ name := h (k, v) (by simp)
    have hne : (k == name) = false := beq_false_of_ne hk
    simp only [lookupOldCharge, hne, Bool.false_eq_true, ↓reduceIte]
    exact lookupOldCharge_not_mem rest name fun p hp => h p (by simp [hp])

private theorem lookupOldCharge_mem_nodup : ∀ (entries : List (String × Option Nat))
    (name : String) (v : Option Nat),
    (entries.map Prod.fst).Nodup → (name, v) ∈ entries → lookupOldCharge entries name = v
  | [], _, _, _, hmem => by cases hmem
  | (k, w) :: rest, name, v, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      simp [lookupOldCharge]
    · have hk : k ≠ name := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(name, v), htail, rfl⟩)
      have hne : (k == name) = false := beq_false_of_ne hk
      simp only [lookupOldCharge, hne, Bool.false_eq_true, ↓reduceIte]
      exact lookupOldCharge_mem_nodup rest name v hnd.2 htail

/-- Every newly added resource dimension receives `none` (`NULL::bigint`). -/
public theorem reindexChargeVector_new_is_none {oldNames newNames : Array String}
    {charges : Array (Option Nat)} {j : Nat} (hj : j < newNames.size)
    (hnew : newNames[j] ∉ oldNames) :
    (reindexChargeVector oldNames newNames charges)[j]'(by simpa [reindexChargeVector] using hj) = none := by
  simp only [reindexChargeVector, Array.getElem_map]
  apply lookupOldCharge_not_mem
  intro p hp heq
  apply hnew
  have hmem : p.1 ∈ oldNames.toList := (List.of_mem_zip hp).1
  rw [heq] at hmem
  simpa using hmem

/-- Every existing resource dimension preserves its exact charge value when
`oldNames` has distinct entries and `charges.size = oldNames.size`. -/
public theorem reindexChargeVector_preserves_old {oldNames newNames : Array String}
    {charges : Array (Option Nat)} {i j : Nat}
    (hi : i < oldNames.size) (hj : j < newNames.size)
    (hsize : charges.size = oldNames.size)
    (hnodup : oldNames.toList.Nodup)
    (hsame : newNames[j] = oldNames[i]) :
    (reindexChargeVector oldNames newNames charges)[j]'(by simpa [reindexChargeVector] using hj) =
      charges[i]'(hsize.symm ▸ hi) := by
  simp only [reindexChargeVector, Array.getElem_map, hsame]
  have hlen : oldNames.toList.length = charges.toList.length := by
    simp [hsize]
  have hfst : (oldNames.toList.zip charges.toList).map Prod.fst = oldNames.toList :=
    List.map_fst_zip (Nat.le_of_eq hlen)
  have hmem : (oldNames[i], charges[i]'(hsize.symm ▸ hi)) ∈ oldNames.toList.zip charges.toList := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hsize, hi], by simp⟩
  exact lookupOldCharge_mem_nodup (oldNames.toList.zip charges.toList)
    oldNames[i] (charges[i]'(hsize.symm ▸ hi)) (by rw [hfst]; exact hnodup) hmem

open Hydra.Completion ResourceReservedPostgres Hydra.WP Std.WP
open Hydra.Controller.DurableQueue ResourceReservation
open Lean (Json toJson)

/-- This is the index selection used to generate the SQL array. PostgreSQL addresses
existing elements at `i + 1`; the adapter emits a zero sentinel for the `none` case. -/
public theorem reindexChargeVector_sqlIndex {old new : Array Limit} {charges : Array (Option Nat)}
    (width : charges.size = old.size) (unique : (old.map (·.name)).toList.Nodup) :
    reindexChargeVector (old.map (·.name)) (new.map (·.name)) charges =
      new.map (fun n => (old.findIdx? (·.name == n.name)).bind fun i => charges[i]?.join) := by
  apply Array.ext
  · simp [reindexChargeVector]
  intro j h k
  have hj : j < new.size := by simpa using k
  rw [Array.getElem_map]
  cases found : old.findIdx? (·.name == new[j].name) with
  | none =>
    apply reindexChargeVector_new_is_none (by simpa using hj)
    rw [Array.getElem_map]
    simp [Array.mem_map]
    simpa using Array.findIdx?_eq_none_iff.mp found
  | some i =>
    obtain ⟨hi, eq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have hit := reindexChargeVector_preserves_old (oldNames := old.map (·.name))
      (charges := charges) (newNames := new.map (·.name))
      (i := i) (j := j) (by simpa using hi) (by simpa using hj) (by simpa using width) unique
      (by rw [Array.getElem_map, Array.getElem_map]; exact (beq_iff_eq.mp eq).symm)
    rw [hit]; simp [show i < charges.size by omega]

private theorem vector_spec {limits : Array Limit} {descriptor : String} {out : Array (Option Nat)}
    (ok : chargeVector limits descriptor = .ok out) :
    ∃ b amounts, Binding.indexed descriptor = .ok (b, amounts) ∧
      out.toList = limits.toList.map (fun l => (amounts.entries.toList.find? (·.name == l.name)).map (·.units)) ∧
      ∀ c ∈ amounts.entries.toList, ∃ l ∈ limits.toList, l.name = c.name := by
  unfold chargeVector at ok
  cases h : Binding.indexed descriptor with
  | error => simp [h, bind, Except.bind] at ok
  | ok pair =>
    rcases pair with ⟨b, amounts⟩
    simp only [h, bind, Except.bind] at ok
    cases aligned : amounts.alignTo limits "PostgreSQL resource demand requires configured names and signed 64-bit quantities" with
    | error => simp [aligned] at ok
    | ok a =>
      simp only [aligned] at ok
      split at ok <;> [cases ok; contradiction]
      exact ⟨_, _, rfl, Canonical.alignTo_spec _ _ _ aligned⟩

/-- Recomputing the grant from the unchanged descriptor gives the very same vector,
not just the same sum. Zero is not absence. Both writer validations must succeed. -/
public theorem reindexChargeVector_descriptor {old new : Array Limit} {a b : Array (Option Nat)}
    {d : String} (before : chargeVector old d = .ok a) (after : chargeVector new d = .ok b) :
    reindexChargeVector (old.map (·.name)) (new.map (·.name)) a = b := by
  obtain ⟨x, amounts, dx, va, covers⟩ := vector_spec before
  obtain ⟨y, amounts', dy, vb, _⟩ := vector_spec after
  rw [dx] at dy; cases dy
  let demand := fun k => (amounts.entries.toList.find? (·.name == k)).map (·.units)
  have byName (ls : List Limit) (k : String) :
      lookupOldCharge ((ls.map (·.name)).zip (ls.map fun l => demand l.name)) k =
        if ∃ l ∈ ls, l.name = k then demand k else none := by
    induction ls with
    | nil => simp [lookupOldCharge]
    | cons l ls ih => by_cases e : l.name = k <;> simp [lookupOldCharge, e, ih]
  apply Array.toList_inj.mp
  rw [vb, reindexChargeVector, Array.toList_map, Array.toList_map, Array.toList_map, va, List.map_map]
  apply List.map_congr_left
  intro l _
  change lookupOldCharge _ l.name = demand l.name
  rw [byName]; split
  · rfl
  · rename_i missing
    have absent : amounts.entries.toList.find? (·.name == l.name) = none := by
      rw [List.find?_eq_none]; intro c hc eq
      obtain ⟨m, hm, same⟩ := covers c hc
      exact missing ⟨m, hm, same.trans (beq_iff_eq.mp eq)⟩
    simp only [demand, absent, Option.map_none]

/-- An older schema may lack the insert seeder. Only new claimants are explicitly
seeded: an existing claimant missing a row is not repaired by this selection. -/
public theorem activationSeed_exact (old new : Array UInt64) (who : UInt64) :
    who ∈ new.filter (!old.contains ·) ↔ who ∈ new ∧ who ∉ old := by simp

/-- The read-only barrier probe accepts exactly two statuses; a disabled/missing
guard, missing table with surviving trigger, malformed reply or read error is not off. -/
public theorem barrier_checked {tx : Hydra.Sql.ReadOnlyTx} {s t : World} {flag : Bool}
    (ok : readActivationBarrierRo tx s = .ok flag t) :
    ∃ sql, tx.query sql s = .ok (if flag then "complete" else "absent") t := by
  apply Triple.of_ok ok; unfold readActivationBarrierRo
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars; exact ⟨_, by assumption⟩

/-- Reject an unavailable or incomplete schema before entering the managed migration. -/
public def GuardBeforeMigration (psql : System.FilePath) (cfg : Config)
    (validate : Array Limit → Rule → Except String Unit) : Prop :=
  ∀ dest wire scope old new limits expanded lanes s t e,
    prepareLanes cfg validate = .ok (dest, wire, scope, old, new, limits, expanded, lanes) →
    readActivationBarrierRo (dest.ledger.connection psql).readTx s = .error e t →
      expandGroup psql cfg validate s = .error e t

public theorem guardBeforeMigration (psql : System.FilePath) (cfg : Config)
    (validate : Array Limit → Rule → Except String Unit) : GuardBeforeMigration psql cfg validate := by
  intro dest wire scope old new limits expanded lanes s t e ok fail
  unfold expandGroup
  erw [EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨ok, rfl⟩)]
  apply EIO.bind_of_error
  exact EIO.map_error_iff.mpr fail

/-- Even across migration the selected item must agree, including the original parent
request, generation, ordinal, exact citation, operation and assignment. Resolution of
the historical policy by the two readers is a separate obligation. -/
public theorem classification {er dr current rule limits mk g page item msg actual s t}
    (accepted : verifyItemClassification er dr current rule limits mk g page item msg s = .ok actual t) :
    ∃ charges hex, resolveRuleForItem er dr (Sql.encodeBlob current) rule limits item s =
      .ok (actual, charges, hex) t ∧ ∀ l : ManagedWarm.GroupLink, l.rule = actual →
        Sql.encodeBlob l.policyBytes = hex → ManagedWarm.classify l (mk charges) g page = .ok item := by
  apply Triple.of_ok accepted; unfold verifyItemClassification
  set_option experimental.vcgen true in vcgen
  rename_i resolved classified raw read parse checked eq done
  cases eq; cases done
  refine ⟨_, _, resolved, ?_⟩
  intro l same bytes
  unfold ManagedWarm.Transfer.policyBytes at bytes
  simp only [ManagedWarm.classify, same, classified, bind, Except.bind, read, parse, bytes]
  exact congrArg Except.ok (of_decide_eq_true checked)

/-- A missing activation table *and* missing guard looks like a plain installation.
Conversely the accepted positive reply carries no inventory or insert-trigger check. -/
public theorem barrier_observation (w : World) :
    readActivationBarrierRo (.ofReader fun _ => pure "absent") w = .ok false w ∧
    readActivationBarrierRo (.ofReader fun _ => pure "complete") w = .ok true w ∧
    (∀ flag v, readActivationBarrierRo (.ofReader fun _ => pure "disabled_trigger") w ≠ .ok flag v) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [readActivationBarrierRo, Sql.ReadOnlyTx.ofReader, Sql.Tx.query, EIO.pure_eq]
  · simp [readActivationBarrierRo, Sql.ReadOnlyTx.ofReader, Sql.Tx.query, EIO.pure_eq]
  · intro flag v ok
    obtain ⟨_, h⟩ := barrier_checked ok
    cases flag <;> simp [Sql.ReadOnlyTx.ofReader, Sql.Tx.query, EIO.pure_eq] at h

/-- Without a prior width check an omitted charge looks just like a new dimension. -/
public theorem truncated_vector :
    reindexChargeVector #["cpu"] #["cpu"] #[] = reindexChargeVector #[] #["cpu"] #[] ∧
    reindexChargeVector #["cpu"] #["cpu"] #[some 0] ≠ reindexChargeVector #["cpu"] #["cpu"] #[] := by
  simp [reindexChargeVector, lookupOldCharge]

open PostgresRegistration.Cursor

/-- A retried scope change can reuse a new marker; otherwise the original complete
registration position is re-enveloped, not replaced by a fresh scan. -/
public def RegistrationCut (old new : PostgresRegistration.Cursor.Scope) (text result : String) : Prop :=
  rewrapRegMarker old new text = .ok result ↔
    (∃ position, unpack old text = .ok position ∧ result = envelope new position) ∨
    ((unpack old text).toOption = none ∧ (unpack new text).toOption.isSome ∧ result = text)

public theorem registrationCut (old new : PostgresRegistration.Cursor.Scope) (text result : String) :
    RegistrationCut old new text result := by
  unfold RegistrationCut rewrapRegMarker
  cases unpack old text <;> cases unpack new text <;> simp [pure, Except.pure, eq_comm, Except.toOption]

/-- Changing the input roster changes the delta. This is NOT same-config retry. -/
public theorem activationSeed_gap :
    (#[19,20].filter (! (#[19] : Array UInt64).contains ·)) = #[20] ∧
    (#[19,20].filter (! (#[19,20] : Array UInt64).contains ·)) = #[] := by
  simp

/-- Same-config control for `migrateManaged`'s local `needPoolUpdate` expression.
The delta still names 20; a matching target binding and roster suppress the entire
insert branch, even at an unchanged binding. This does not establish SQL effects. -/
public theorem sameConfigRetry (oldBinding targetBinding observed : String) (oldRoster newRoster : Bool)
    (binding : observed = targetBinding) :
    let alreadyExpanded := observed == targetBinding && newRoster
    let needPoolUpdate := !alreadyExpanded && observed == oldBinding && (oldRoster || newRoster)
    (#[19,20].filter (! (#[19] : Array UInt64).contains ·)) = #[20] ∧
    (alreadyExpanded = true ↔ newRoster = true) ∧
    (needPoolUpdate = true ↔ newRoster = false ∧ targetBinding = oldBinding ∧ oldRoster = true) := by
  cases newRoster <;> simp [binding]

/-- Actual success uses `prepareLanes`'s single returned destination in every receipt,
not the destination stored in each input lane. -/
public def ReturnedTargets (psql : System.FilePath) (cfg : Config) (validate : Array Limit → Rule → Except String Unit) : Prop :=
  ∀ s t receipt, expandGroup psql cfg validate s = .ok receipt t →
    ∃ dest wire scope old new limits expanded lanes,
      prepareLanes cfg validate = .ok (dest, wire, scope, old, new, limits, expanded, lanes) ∧
      let first := (toJson dest).setObjVal! "resourceLimits" (toJson expanded)
      receipt = Json.mkObj [("lanes", toJson (lanes.map fun lane =>
        let q := ((toJson lane.queue).setObjVal! "destination" first).setObjVal! "rule" (toJson lane.newRule)
        lane.receipt.setObjVal! "managedWarmQueue" q))]

public theorem returnedTargets (psql : System.FilePath) (cfg : Config) (validate : Array Limit → Rule → Except String Unit) :
    ReturnedTargets psql cfg validate := by
  intro s t r done
  unfold expandGroup at done
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, prepped, body⟩ := EIO.bind_ok done
  obtain ⟨prepared, rfl⟩ := IO.ofExcept_ok_iff.mp prepped
  refine ⟨_, _, _, _, _, _, _, _, prepared, ?_⟩
  obtain ⟨_, _, _, body⟩ := EIO.bind_ok body
  obtain ⟨_, _, _, body⟩ := EIO.bind_ok body
  obtain ⟨_, _, _, body⟩ := EIO.bind_ok body
  obtain ⟨_, _, _, body⟩ := EIO.bind_ok body
  exact (EIO.pure_ok body).1.symm

/-- Different aliases for one history need not be interchangeable credentials. If
the first lane's target is substituted, the second lane's registry or ledger changes. -/
public theorem aliasSubstitution (first other : ScheduledConfig.History) (expanded : Array Limit)
    (different : first.registry ≠ other.registry ∨ first.ledger ≠ other.ledger) :
    ({ first with resourceLimits := expanded } : ScheduledConfig.History) ≠
      { other with resourceLimits := expanded } := by
  intro same
  have h₁ := congrArg ScheduledConfig.History.registry same
  have h₂ := congrArg ScheduledConfig.History.ledger same
  exact different.elim (· h₁) (· h₂)

/-! ## Open migration obligations

Independent observations cover all databases of the group. `audit` counts attempted
writes and records the dumps; `schema` reports table presence, optional grant guard
(enabled or disabled), and presence of an insertion trigger. `activation` returns
opening, token, activated, instance, generation, revision, host and port in that
order as nullable PostgreSQL cells. `worker` observes the worker instance column
(outer `none` means missing). The scheduler adapter is not a queue-law dependency. -/

variable (psql : System.FilePath) (cfg : Config) (validate : Array Limit → Rule → Except String Unit)
  (audit : World → Nat × ByteArray) (schema : World → Bool × Option Bool × Bool)
  (activation : World → UInt64 → Option (Array (Option String)))
  (worker : World → UInt64 → Option (Option ByteArray))

/-- Open from the first managed commit, before any lane reply. An enabled grant
guard and a complete roster are both required; the insert trigger is independent. -/
public def ActivationCut (expected : Bool) (old new : Array UInt64) (s t : World) : Prop :=
  schema t = schema s ∧ (schema t).1 = expected ∧
  (∀ who, (worker s who).isSome ↔ who ∈ old) ∧
  (∀ who, (activation s who).isSome ↔ expected ∧ who ∈ old) ∧
  (schema t).2.1 = (if expected then some true else none) ∧
  (∀ who, (worker t who).isSome ↔ who ∈ new) ∧
  (∀ who, (activation t who).isSome ↔ expected ∧ who ∈ new) ∧
  (∀ who ∈ old, worker t who = worker s who ∧ activation t who = activation s who) ∧
  (∀ who ∈ new, who ∉ old → worker t who = some none ∧
    activation t who = if expected then some #[some "0", none, some "f", none, none, none, none, none] else none)

/-- Open: require safe expansion or refusal before writes, not merely rollback. Quarantine
an incomplete old roster rather than silently adding rows to admitted workers. The
schema may lack the insert trigger; it must NOT lack an enabled grant guard when on.
`expected` comes from the original installation, not a probe against the new target. -/
public def ActivationUpgrade (expected : Bool) (s : World) : Prop :=
  ∃ dest wire scope old new limits expanded lanes,
    prepareLanes cfg validate = .ok (dest, wire, scope, old, new, limits, expanded, lanes) ∧
    let (tablePresent, guard, seed) := schema s
    let refuse := ∃ e t, expandGroup psql cfg validate s = .error e t ∧ audit t = audit s
    let ready := if expected then tablePresent = true ∧ guard = some true ∧
        (∀ who ∈ old, (activation s who).isSome) else tablePresent = false ∧ guard = none
    let safe := ∃ receipt t u, expandGroup psql cfg validate s = .ok receipt t ∧
      expandGroup psql cfg validate t = .ok receipt u ∧
      ActivationCut schema activation worker expected old new s t ∧
      ActivationCut schema activation worker expected old new s u
    (¬ready → refuse) ∧ (ready → (safe ∨ (expected ∧ ¬seed ∧ refuse)))

local notation "Calls" => World → String → GrantProposalJournal.Model UInt64 UInt64 String

/-- Open at each durable *managed* commit, before any lane is required to switch.
Read all successful comparisons in key/operation order, including retired ones. Index
enrollment by the exact *stored* call, not just request number. No release, changed
operation, new winner or re-enrollment follows from a larger roster or higher limits. -/
public def MigratedInventory (grants : World → List Decision.Grant)
    (authority : World → GrantRecovery.State UInt64 UInt64 String) (calls : Calls)
    (enrollment : World → PostgresRegistration.Cursor.Scope → Decision.Call → Option String)
    (old new : PostgresRegistration.Cursor.Scope) (s t : World) : Prop :=
  let reindex := reindexChargeVector (old.limits.map (·.name)) (new.limits.map (·.name))
  let caller := PostgresAdmission.journalName old
  calls t caller = calls s caller ∧ calls t (PostgresAdmission.journalName new) = calls s caller ∧
  authority t = authority s ∧
  grants t = (grants s).map (fun g => { g with row := { g.row with charges := reindex g.row.charges } }) ∧
  (∀ g ∈ grants t, chargeVector new.limits g.row.call.request.descriptor = .ok g.row.charges) ∧
  enrollment t old = enrollment s old ∧
  (∀ call, (enrollment t new call).isSome = (enrollment s old call).isSome ∧
    ∀ bytes ∈ enrollment s old call, ∃ moved item,
      PostgresAdmission.Enrollment.reencodeScope old new bytes = .ok moved ∧ enrollment t new call = some moved ∧
      PostgresAdmission.Enrollment.decode old call bytes = .ok item ∧
      PostgresAdmission.Enrollment.decode new call moved = .ok item)

/-- Loss of even one unresolved call or a changed receipt is distinguishable
regardless of the agreement of reservations or enrollment. -/
public theorem callerReplay {grants authority calls enrollment old new s t}
    (cut : MigratedInventory grants authority calls enrollment old new s t) (call : Decision.Call) :
    let src := calls s (PostgresAdmission.journalName old)
    let dst := calls t (PostgresAdmission.journalName new)
    dst (call.key, call.operation) = src (call.key, call.operation) ∧
    GrantProposalJournal.Model.prepare dst call = GrantProposalJournal.Model.prepare src call := by
  dsimp only; rw [cut.2.1]; exact ⟨rfl, rfl⟩

/-- Open for a valid fenced expansion with the full list of lanes. An independent
read supplies pool history, binding, roster, epoch and migration completion. The lane
read gives the live policy and retained rule and limits indexed by predecessor bytes.
Observe a cut after the managed transaction, including a late commit with no reply;
replay from each partial cut must reach *the same* final observation and output.
Supply `some` for an initial success, `none` for an interrupted cut. Require the
original destination targets per lane, even for different aliases to one history.
This is stronger than substituting the first lane's destination. -/
public def MigrationCut (expected : Bool) (calls : Calls) (fleet : World → String × ByteArray × Array UInt64 × Nat × Bool)
    (grants : World → List Decision.Grant) (authority : World → GrantRecovery.State UInt64 UInt64 String)
    (enrollment : World → PostgresRegistration.Cursor.Scope → Decision.Call → Option String)
    (policy : World → String → String → ByteArray × (ByteArray → Option (Rule × Array Limit)))
    (s cut : World) (initialReply : Option Json) : Prop :=
  ∃ dest wire scope old new limits expanded lanes,
    prepareLanes cfg validate = .ok (dest, wire, scope, old, new, limits, expanded, lanes) ∧
    let pin : LedgerLineage := ⟨table, dest.ledgerHistory, pure ()⟩
    let binding ls := (HeldPage.window pin dest.pool ls 0 0 .managedWarm).binding
    let epoch := (fleet s).2.2.2.1
    let reg ls := makeScope pin dest.pool ls none dest.evaluationOrigin dest.realizationOrigin
    let preserved := fun w => MigratedInventory grants authority calls enrollment (reg limits) (reg expanded) s w ∧
      ActivationCut schema activation worker expected old new s w
    let switched := fun w (l : ParsedLane) =>
      let (active, previous) := policy w l.project l.jobset
      active = l.newPolicyBytes ∧ previous l.oldPolicyBytes = some (l.oldRule, limits) ∧
      (∀ key, key ≠ l.oldPolicyBytes → previous key = (policy s l.project l.jobset).2 key)
    let updated := fun l : ParsedLane =>
      let dst := { l.queue.destination with resourceLimits := expanded }
      l.receipt.setObjVal! "managedWarmQueue" (toJson { l.queue with destination := dst, rule := l.newRule })
    (fleet s).1 = dest.ledgerHistory ∧ (fleet s).2.1 = binding limits ∧ (fleet s).2.2.1 = old.qsort (· < ·) ∧
    (∀ l ∈ lanes, (policy s l.project l.jobset).1 = l.oldPolicyBytes ∧
      (∀ p ∈ l.oldRule.placements, p ∈ l.newRule.placements)) ∧
    (∀ prior ∈ limits, ∃ after ∈ expanded, after.name = prior.name ∧ prior.maximum ≤ after.maximum) ∧
    (¬cfg.allowNewResourceNames → limits.map (·.name) = expanded.map (·.name)) ∧
    preserved cut ∧
    (∀ r ∈ initialReply, expandGroup psql cfg validate s = .ok r cut ∧ (fleet cut).2.2.2.2 = true) ∧
    (∃ completed, fleet cut = (dest.ledgerHistory, binding expanded, new.qsort (· < ·), epoch + 1, completed) ∧
      ∃ done remaining, lanes.toList = done ++ remaining ∧
      (∀ l ∈ done, switched cut l) ∧ (∀ l ∈ remaining, policy cut l.project l.jobset = policy s l.project l.jobset) ∧
      (completed → remaining = [])) ∧
    ∃ receipt t u, expandGroup psql cfg validate cut = .ok receipt t ∧
      receipt.compress = (Json.mkObj [("lanes", toJson (lanes.map updated))]).compress ∧
      (∀ r ∈ initialReply, r.compress = receipt.compress) ∧
      fleet t = (dest.ledgerHistory, binding expanded, new.qsort (· < ·), epoch + 1, true) ∧
      (∀ l ∈ lanes, switched t l) ∧
      expandGroup psql cfg validate t = .ok receipt u ∧ fleet u = fleet t ∧ policy u = policy t ∧
      preserved t ∧ preserved u

/-- Open after cutover: an already registered child remains at its original key;
a saved ticket can finish at that same key with the original classification. Require
both policy stores, the exact old renderer and a supported predecessor depth (≤64).
The old link may not authorize a new submission. -/
public def HistoricalChild (old new : ManagedWarm.GroupLink) (mk : Array Limit → Render)
    (scope : String) (token : ByteArray) (placement : EvaluationEnrollment.Placement)
    (id : Hydra.Evaluator.JournalAuthority.Id) (g : Checkpoint.Grant) (item : RealizationHandoff.SelectedIntent)
    (key : Key) (s : World) : Prop :=
  (∃ e t, ScheduledObservation.verifyGroup old s = .error e t) ∧
  ∃ r t u, resolveRuleForItem (new.evaluator.readTx · true) (new.destination.writer · true)
        (Sql.encodeBlob new.policyBytes) new.rule new.destination.config.limits item s =
      .ok (old.rule, old.destination.config.limits, Sql.encodeBlob old.policyBytes) r ∧
    let recover := Reconcile.recoverGroupWith new (mk new.destination.config.limits) scope token placement id (some mk)
    let inspect := ScheduledObservation.inspectGroup new (mk new.destination.config.limits) scope token placement id (some mk)
    recover r = .ok () t ∧ inspect t = .ok (some (g, some (item, key))) u ∧
    ∃ v w, recover u = .ok () v ∧ inspect v = .ok (some (g, some (item, key))) w

/-- Open negative control: an unsupported predecessor or changed report may not be
substituted by the current policy after a read failure or an incomplete migration.
Test with an independently retained, noncurrent policy and no path to `current`. -/
public def RejectHistorical (er dr : String → IO String) (current : ManagedWarm.GroupLink)
    (mk : Array Limit → Render) (g : Checkpoint.Grant) (page : Checkpoint.Page)
    (item : RealizationHandoff.SelectedIntent) (s : World) : Prop :=
  ∃ e t, verifyItemClassification er dr current.policyBytes current.rule current.destination.config.limits
    mk g page item "changed grouped report" s = .error e t

/-- Open per installed held, registration or trigger cursor, including the empty
position at revision zero. Read both raw rows under a writer fence. The old scope
is replaced without consuming a position, changing the cut or resetting revision.
For a racing advance use the revision actually locked, not a preview sample. -/
public def CursorMigration (old new : PostgresCursor.Scope) (before after : String)
    (position : String → String → Prop) : Prop :=
  ∃ revision a b, PostgresCursor.snapshot old before = .ok (revision, a) ∧
    PostgresCursor.snapshot new after = .ok (revision, b) ∧ Option.Rel position a b

/-- Open at managed migration: exact registration position, including cuts for
sources not selected on this turn. -/
public def RegistrationCursorCut (old new : PostgresRegistration.Cursor.Scope) (before after : String) : Prop :=
  CursorMigration old.cursor new.cursor before after fun a b =>
    ∃ p, unpack old a = .ok p ∧ unpack new b = .ok p

/-- Open at managed migration: same key/generation, operation and inclusive upper
bound, on the newly bound window. -/
public def HeldCut (old new : HeldRound.Postgres.Cursor.Scope) (before after : String) : Prop :=
  CursorMigration old.cursor new.cursor before after fun a b =>
    ∃ x y, HeldRound.Postgres.Cursor.decode old a = .ok x ∧ HeldRound.Postgres.Cursor.decode new b = .ok y ∧
      x.position = y.position ∧ x.window.maximum = y.window.maximum ∧ x.window.minimum = y.window.minimum

/-- Open at lane migration: change the trigger policy scope, not the attempted
invocation or retained bound. `old` and `new` are the installed traversal scopes. -/
public def TriggerCut (old new : PostgresCursor.Scope) (before after : String) : Prop :=
  old.stream = .trigger ∧ new.stream = .trigger ∧
  CursorMigration old new before after fun a b =>
    ∃ previous current : String, ∃ p : UInt64 × UInt64, old.key = previous.toUTF8 ∧ new.key = current.toUTF8 ∧
      a = (toJson (previous, p)).compress ∧ b = (toJson (current, p)).compress

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.GroupExpansion
