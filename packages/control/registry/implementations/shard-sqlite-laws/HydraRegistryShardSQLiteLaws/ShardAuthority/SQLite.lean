module

public import HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
public import HydraRegistryShardSQLite.Delegation
public import HydraRegistryShards.ShardAuthority.Materialize
public import HydraFoundationProof.WP
import all HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
import all HydraEvaluationLaws.Execution.ShardReportIdentity
import all HydraRegistryShardSQLite.Registry
import all HydraRegistryShardSQLite.Delegation
import all HydraEvaluationShards.ShardAuthority.Registry
import all HydraRegistryShards.ShardAuthority.Materialize
import Std.Data.HashSet.Lemmas
import Batteries.Lean.LawfulMonad

/-! Relate the installed dynamic SQLite root and a successful joint
checkpoint read to the typed interpretation, and recover the realization
attempt for a protected first citation. -/

namespace Hydra.Controller.ShardAuthority.SQLite

open Delegation.Joint Hydra.WP
open scoped Hydra.WP
set_option experimental.vcgen true

variable {exe db : System.FilePath} {pin : Ledger.Roster} {s t u v : World}

private theorem distinct_before {seen : Std.HashSet ReceiptKey} {before after : List Ledger.Committed}
    {row : Ledger.Committed} (valid : distinctKeys seen (before ++ row :: after) = true) :
    receiptKey row ∉ seen ∧ ∀ prior ∈ before, receiptKey row ≠ receiptKey prior := by
  induction before generalizing seen with
  | nil => simp only [List.nil_append, distinctKeys] at valid; split at valid <;> simp_all
  | cons prior rest ih =>
    simp only [List.cons_append, distinctKeys] at valid; split at valid; · contradiction
    obtain ⟨absent, earlier⟩ := ih valid; simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at absent
    exact ⟨absent.2, fun x mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ Ne.symm absent.1) (earlier x)⟩

private theorem fenced_before {live : Assignments} {before after : List Ledger.Committed}
    {r first : Ledger.Report} (valid : fenced live (before ++ .report r first :: after) = true) :
    (before.foldl updateAssignment live)[r.shard]? = some r.assignment := by
  induction before generalizing live with
  | nil => simp [fenced] at valid; exact valid.1
  | cons prior rest ih => simp only [List.cons_append, fenced] at valid; split at valid <;> simp_all

private theorem address_ne_of_receiptKey {r other : Ledger.Report} {a₁ a₂ : Ledger.Report}
    (h : receiptKey (.report r a₁) ≠ receiptKey (.report other a₂)) :
    (ReportRefinement.cite r).address ≠ (ReportRefinement.cite other).address := fun eq => h (by
  simpa [receiptKey, ReportRefinement.cite, Hydra.Evaluation.ShardReportIdentity.Report.address, and_assoc] using eq)

/-- Ordered reads on a fixed partition preserve the original peers and
check the submitting assignment at each position. A replacement may
return the first producer's citation. Order completeness, command policy
and the authenticity of the worker identities remain provider obligations. -/
private theorem static_history {parent : Parent} {scopes : Array Obligation} {view : Checkpoint}
    (heard : readStaticCheckpoint exe db parent scopes s = .ok view t) :
    view.frontier.parent = parent ∧ view.frontier.peers.toList.Perm scopes.toList ∧
    (∀ before op cmd reply after,
      view.history.toList = before ++ .command op cmd reply :: after →
      ∀ prior answer, Ledger.Committed.command op prior answer ∉ before) ∧
    ∀ before submitted first after,
      view.history.toList = before ++ .report submitted first :: after →
      submitted.parent = parent ∧ first.parent = parent ∧
      assignedAt before submitted.shard = some submitted.assignment ∧
      ∀ other answer, Ledger.Committed.report other answer ∈ before →
        (ReportRefinement.cite submitted).address ≠ (ReportRefinement.cite other).address := by
  cases normalized : initialPartition scopes with
  | none => apply False.elim <| Triple.of_ok heard ?_; unfold readStaticCheckpoint; simp [normalized]; vcgen
  | some canonical =>
    have accepted : view.frontier.matchesInitial parent canonical ∧ distinctKeys {} view.history.toList = true ∧
        fenced {} view.history.toList = true ∧ view.canonical.all (fun r => decide (r.parent = parent)) = true ∧
        view.history.all (fun | .command .. => true | .report submitted first => decide (submitted.parent = parent ∧ first.parent = parent)) = true := by
      apply Triple.of_ok heard; unfold readStaticCheckpoint; simp only [normalized]; vcgen; all_goals grind
    obtain ⟨binding, keys, guard, _, rows⟩ := accepted; obtain ⟨same, peers⟩ := (Ledger.Snapshot.matchesInitial_iff normalized).mp binding
    refine ⟨same, peers, fun before op cmd reply after order _ _ mem => by rw [order] at keys; exact (distinct_before keys).2 _ mem rfl, fun before r first after order => ?_⟩
    rw [order] at keys guard
    have parents := (Array.all_eq_true_iff_forall_mem.mp rows) _ (Array.mem_toList_iff.mp (order ▸ List.mem_append_right _ List.mem_cons_self))
    simp only [decide_eq_true_eq] at parents
    exact ⟨parents.1, parents.2, fenced_before guard, fun _ _ mem => address_ne_of_receiptKey ((distinct_before keys).2 _ mem)⟩

/-- The retained initial peers and the request present the same starting
frontier even if the caller enumerated the peers in a different order. -/
private theorem static_frontier {view : Checkpoint} {parent : Parent} {scopes : Array Obligation}
    (heard : readStaticCheckpoint exe db parent scopes s = .ok view t) :
    (scopes.toList.map Ledger.Obligation.id).Nodup ∧ peerFrontier view.frontier.peers = peerFrontier scopes := by
  cases normalized : initialPartition scopes with
  | none => apply False.elim <| Triple.of_ok heard ?_; unfold readStaticCheckpoint; simp [normalized]; vcgen
  | some canonical =>
    obtain ⟨perm, unique, _⟩ := initialPartition_exact normalized; have d := (perm.map _).nodup_iff.mp unique
    exact ⟨d, peer_permutation d (static_history heard).2.1⟩

/-- Connect two actual reads across a protected handoff. The caller can
reorder the static peers. The served order must extend the protected prefix,
and the same interpretation must justify its checked effects. -/
public theorem static_recovery {earlier later : Checkpoint} {c : Delegation.Config} {before after : Array Obligation}
    {initial final : Hydra.AuthorityPromotion.State Ledger.Committed} {epoch : Nat} {otherExe otherDb : System.FilePath}
    (original : readStaticCheckpoint exe db c.parent before s = .ok earlier t) (covered : earlier.history.toList <+: initial.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step initial final)
    (returned : readStaticCheckpoint otherExe otherDb c.parent after u = .ok later v) (same : before.toList.Perm after.toList)
    (served : final.CanServe epoch later.history.toList) (checked : CheckedFrom c (peerFrontier after) later.history.toList) :
    earlier.history.toList <+: later.history.toList ∧
    Delegation.Progress c (restoreFrom c (peerFrontier earlier.frontier.peers) earlier.history.toList)
      (restoreFrom c (peerFrontier later.frontier.peers) later.history.toList) ∧
    (restoreFrom c (peerFrontier after) later.history.toList).1.accounted c.policy.denote = (children after).names c.policy.denote ∧
    (restoreFrom c (peerFrontier after) later.history.toList).2.Valid := by
  obtain ⟨distinct, peers⟩ := static_frontier returned
  rw [(static_frontier original).2, peers, peer_permutation distinct same]
  have kept := covered.trans (Hydra.AuthorityPromotion.State.served_prefix_of_steps steps served)
  obtain ⟨progress, accounted, valid⟩ := checked.recovery kept
  exact ⟨kept, progress, accounted.trans (peer_accounted _ _), valid⟩

end Hydra.Controller.ShardAuthority.SQLite

namespace Hydra.Controller.ShardAuthority.Materialize

open Hydra.Evaluator Delegation Delegation.Joint Hydra.WP Std.WP
set_option experimental.vcgen true

local notation "Row" => Ledger.Committed

private theorem visited {α β : Type} {f : α → IO β} {xs : Array α} {ys : Array β}
    {x : α} {s t : World} (mem : x ∈ xs) (done : xs.mapM f s = .ok ys t) :
    ∃ y ∈ ys, ∃ u v, f x u = .ok y v := by
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp (Array.mem_toList_iff.mpr mem)
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp, split, List.mapM_append, List.mapM_cons] at done
  generalize before.mapM f = goBefore at done; generalize after.mapM f = goAfter at done
  apply Triple.of_ok done; vcgen; grind

variable {attempt : Journal.Attempt} {canonical : Ledger.Report}
    {job : Iets.Job} {select : Select} {selection : String} {registry : RegistrationRegistry}

/-- The binding passed to the realization registry, including the first
producer, its epoch and ordinal inside the encoded report. -/
@[expose] public def citation (attempt : Journal.Attempt) (canonical : Ledger.Report)
    (selection : String) : SelectedIntent :=
  ⟨⟨attempt, canonical.name, selection⟩, canonical.ordinal, (Lean.toJson canonical).compress.toUTF8⟩

private theorem selected {s t : World} {item : Materialized}
    (parent : canonical.parent.id = parentId attempt) (decoded : Report.job canonical = .ok job)
    (required : selection ∈ select canonical.name job) (done : register registry attempt select canonical s = .ok item t) :
    item.canonical = canonical ∧ ∃ registrations reply u v, item.registrations = .ok registrations ∧
      (citation attempt canonical selection, reply) ∈ registrations ∧
      ((∃ (results : Array Realization.Registration.Result), ∃ r,
          reply = .ok r ∧
          (registry.ensureBatch ((select canonical.name job).map (citation attempt canonical))).toBaseIO u =
            ⟨.ok results, v⟩ ∧
          results.size = ((select canonical.name job).map (citation attempt canonical)).size ∧
          registrations = ((select canonical.name job).map (citation attempt canonical)).zip (results.map .ok)) ∨
        (registry.ensure (citation attempt canonical selection)).toBaseIO u = ⟨reply, v⟩) := by
  have make : intentFor attempt canonical = fun value => (pure (citation attempt canonical value) : Except String SelectedIntent) := by funext value; simp [intentFor, parent, citation]
  unfold register at done; simp only [decoded, make, Array.mapM_pure] at done
  rw [show (do let job ← Except.ok job; pure ((select canonical.name job).map (citation attempt canonical)) : Except String _) = .ok _ from rfl] at done; dsimp only at done
  set intents := (select canonical.name job).map (citation attempt canonical) with hintents
  have hmem : citation attempt canonical selection ∈ intents :=
    Array.mem_map.mpr ⟨selection, required, rfl⟩
  have hne : intents.isEmpty = false :=
    Bool.eq_false_iff.mpr fun hemp => by rw [Array.isEmpty_iff] at hemp; simp [hemp] at hmem
  rw [hne] at done
  simp only [Bool.false_eq_true, ↓reduceIte] at done
  obtain ⟨batchRes, w, hbatch, hrest⟩ := EIO.bind_ok done
  cases batchRes with
  | error _ =>
    generalize hm : (Array.mapM (fun intent => do return (intent, ← (registry.ensure intent).toBaseIO)) intents : IO _) = act at hrest
    have hmap : ∃ xs, act w = .ok xs t ∧ item = ⟨canonical, .ok xs⟩ := by
      apply Triple.of_ok hrest; vcgen; subst_vars; exact ⟨_, ‹_›, rfl⟩
    obtain ⟨xs, mapped, rfl⟩ := hmap; rw [← hm] at mapped
    obtain ⟨⟨_, reply⟩, found, u, v, called⟩ := visited hmem mapped
    apply Triple.of_ok called; vcgen <;> cases ‹(_, _) = (_, reply)› <;>
      exact ⟨_, _, u, _, rfl, found, Or.inr (by first | exact EIO.toBaseIO_eq_ok.mpr ‹_› | exact EIO.toBaseIO_eq_error.mpr ‹_›)⟩
  | ok results =>
    by_cases hsz : results.size = intents.size
    · have hbeq : (results.size == intents.size) = true := beq_iff_eq.mpr hsz
      simp only [hbeq, ↓reduceIte] at hrest
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok hrest
      have hidx : ∃ i, ∃ (hi : i < intents.size), intents[i] = citation attempt canonical selection := by
        obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp hmem
        exact ⟨i, hi, heq⟩
      obtain ⟨i, hi, hget⟩ := hidx
      have hr : i < results.size := hsz ▸ hi
      refine ⟨rfl, intents.zip (results.map (Except.ok (ε := IO.Error))), .ok results[i], s, w, rfl, ?_,
        Or.inl ⟨results, results[i], rfl, EIO.lift_BaseIO_ok hbatch, hsz, rfl⟩⟩
      rw [Array.mem_iff_getElem]
      have hzipSz : (intents.zip (results.map (Except.ok (ε := IO.Error)))).size = intents.size := by
        simp [Array.size_zip, hsz]
      refine ⟨i, hzipSz.symm ▸ hi, ?_⟩
      simp [Array.getElem_zip, hget]
    · have hbeq : (results.size == intents.size) = false := beq_false_of_ne hsz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hrest
      generalize hm : (Array.mapM (fun intent => do return (intent, ← (registry.ensure intent).toBaseIO)) intents : IO _) = act at hrest
      have hmap : ∃ xs, act w = .ok xs t ∧ item = ⟨canonical, .ok xs⟩ := by
        apply Triple.of_ok hrest; vcgen; subst_vars; exact ⟨_, ‹_›, rfl⟩
      obtain ⟨xs, mapped, rfl⟩ := hmap; rw [← hm] at mapped
      obtain ⟨⟨_, reply⟩, found, u, v, called⟩ := visited hmem mapped
      apply Triple.of_ok called; vcgen <;> cases ‹(_, _) = (_, reply)› <;>
        exact ⟨_, _, u, _, rfl, found, Or.inr (by first | exact EIO.toBaseIO_eq_ok.mpr ‹_› | exact EIO.toBaseIO_eq_error.mpr ‹_›)⟩

/-- Reconciliation includes the result of the actual registration call
(either via `ensureBatch` or fallback `ensure`) for this report and selection.
Even a successful outer IO action can return an uncertain or conflicting
individual registration. -/
@[expose] public def Attempted (registry : RegistrationRegistry) (attempt : Journal.Attempt)
    (canonical : Ledger.Report) (selection : String) (items : Array Materialized) : Prop :=
  ∃ item ∈ items, item.canonical = canonical ∧ ∃ registrations reply u v,
    item.registrations = .ok registrations ∧
    (citation attempt canonical selection, reply) ∈ registrations ∧
    ((∃ (intents : Array SelectedIntent), ∃ (results : Array Realization.Registration.Result), ∃ r,
        reply = .ok r ∧
        citation attempt canonical selection ∈ intents ∧
        (registry.ensureBatch intents).toBaseIO u = ⟨.ok results, v⟩ ∧
        results.size = intents.size ∧
        registrations = intents.zip (results.map .ok)) ∨
      (registry.ensure (citation attempt canonical selection)).toBaseIO u = ⟨reply, v⟩)

variable {authority : Ledger.Registry} {items : Array Materialized} {s t u : World}

/-- Follow both traversals in the controller, including unrelated reports
and selections before and after the requested one. -/
private theorem reconcile_selected {rows : Array Ledger.Report}
    (parent : canonical.parent.id = parentId attempt) (decoded : Report.job canonical = .ok job)
    (required : selection ∈ select canonical.name job) (read : authority.reports (parentId attempt) s = .ok (some rows) u)
    (included : canonical ∈ rows) (done : reconcile authority registry select attempt s = .ok (some items) t) :
    Attempted registry attempt canonical selection items := by
  unfold reconcile at done; generalize hg : Array.mapM (register registry attempt select) = go at done
  have hmap : go rows u = .ok items t := by
    apply Triple.of_ok done; vcgen <;> [ (cases read.symm.trans (by assumption : authority.reports _ _ = _); simp_all); cases ‹_ = some _› ]
  rw [← hg] at hmap; obtain ⟨item, found, _, _, call⟩ := visited included hmap
  obtain ⟨hcan, regs, reply, u', v', hregs, hmem, hcall⟩ := selected parent decoded required call
  refine ⟨item, found, hcan, regs, reply, u', v', hregs, hmem, ?_⟩
  rcases hcall with ⟨results, r, hrep, hbatch, hsz, hzip⟩ | hsingle
  · exact Or.inl ⟨(select canonical.name job).map (citation attempt canonical), results, r, hrep,
      Array.mem_map.mpr ⟨selection, required, rfl⟩, hbatch, hsz, hzip⟩
  · exact Or.inr hsingle

/-- A static shard may have changed owners between protected checkpoints.
The first publication was authorized at its own cut. Reconciliation
attempts its selection with that citation, even if a newer worker has
since published the same fact at another position. -/
public theorem protected_reconcile {c : Config} {earlier later : SQLite.Checkpoint} {before after : Array Ledger.Obligation}
    {initial final : Hydra.AuthorityPromotion.State Row} {epoch : Nat} {exe db otherExe otherDb : System.FilePath}
    {a b x y : World} {prior tail : List Row}
    (original : SQLite.readStaticCheckpoint exe db c.parent before a = .ok earlier b)
    (first : earlier.history.toList = prior ++ .report canonical canonical :: tail)
    (covered : earlier.history.toList <+: initial.protectedLog) (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step initial final)
    (returned : SQLite.readStaticCheckpoint otherExe otherDb c.parent after x = .ok later y) (same : before.toList.Perm after.toList)
    (served : final.CanServe epoch later.history.toList) (checked : CheckedFrom c (peerFrontier after) later.history.toList)
    (faithful : ∀ report, (restoreFrom c (peerFrontier after) later.history.toList).2.canonical
      (ReportRefinement.cite report).logicalKey = some (ReportRefinement.cite report) → report ∈ later.canonical)
    (parent : c.parent.id = parentId attempt) (decoded : Report.job canonical = .ok job) (required : selection ∈ select canonical.name job)
    (read : authority.reports (parentId attempt) s = .ok (some later.canonical) u) (done : reconcile authority registry select attempt s = .ok (some items) t) :
    (canonical.shard, canonical.assignment.worker) ∈ c.roster ∧
    Hydra.Evaluation.ShardReportAuthority.Authorized (restoreFrom c (peerFrontier after) prior).1
      c.policy.denote c.parent c.boundInput (ReportRefinement.cite canonical) ∧ Attempted registry attempt canonical selection items := by
  obtain ⟨⟨_, kept⟩, _⟩ := SQLite.static_recovery original covered steps returned same served checked
  rw [first, List.append_assoc, List.cons_append] at kept
  obtain ⟨member, authorized, known, _⟩ := checked.report kept.symm
  have bound : canonical.parent = c.parent := authorized.1
  exact ⟨member, authorized, reconcile_selected (by rw [bound, parent]) decoded required read (faithful canonical known) done⟩

end Hydra.Controller.ShardAuthority.Materialize
