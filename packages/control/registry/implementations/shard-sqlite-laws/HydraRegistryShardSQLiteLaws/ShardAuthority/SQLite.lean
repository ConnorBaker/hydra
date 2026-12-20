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

open Delegation.Joint
open Hydra.WP
open scoped Hydra.WP
set_option experimental.vcgen true

private theorem registryM_read_bind {α : Type} (ctx : Context) (k : Context → RegistryM α) :
    ReaderT.run (do let c ← read; k c) ctx = ReaderT.run (k ctx) ctx :=
  pure_bind ctx (fun c => ReaderT.run (k c) ctx)

variable {exe db : System.FilePath} {pin : Ledger.Roster} {s t u v : World}

private theorem openRegistry_ok {exe db : System.FilePath} {verify : CheckSettlement} {report : Option CheckReport}
    {eligible : Option CheckClaim} {pin : Option Ledger.Roster} {port : Registry} {s t : World}
    (opened : openRegistry exe db verify report eligible pin s = .ok port t) :
    ∃ path, (pin = none → port.ensurePartition = ensurePartition exe path) ∧
      port.submit = (fun parent op cmd => apply exe path verify eligible parent op cmd pin) ∧
      port.snapshot = (fun parent => (snapshotM parent).run ⟨exe, path, pin⟩) := by
  apply Triple.of_ok opened; unfold openRegistry; vcgen; subst port; exact ⟨_, fun h => by simp [h], rfl, rfl⟩

/-- A successful static registration or retry through the installed SQLite
port observed the exact initial peers under the requested parent. This is
a separate snapshot after the registration transaction. -/
public theorem static_registration {verify : CheckSettlement} {report : Option CheckReport} {eligible : Option CheckClaim}
    {port : Registry} {parent : Parent} {scopes : Array Obligation} {answer : Registration}
    (opened : openRegistry exe db verify report eligible none s = .ok port t)
    (called : port.ensurePartition parent scopes u = .ok answer v) (accepted : answer ≠ .conflict) :
    ∃ mid view, port.snapshot parent.id mid = .ok (some view) v ∧ view.parent = parent ∧
      view.peers.toList.Perm scopes.toList ∧ (scopes.toList.map Ledger.Obligation.id).Nodup ∧ scopes.toList ≠ [] := by
  obtain ⟨path, hensure, _, hsnap⟩ := openRegistry_ok opened; rw [hensure rfl] at called
  cases normalized : initialPartition scopes with
  | none => apply False.elim <| Triple.of_ok called ?_; unfold ensurePartition; simp [normalized]; vcgen; grind
  | some canonical =>
    have hsnap : ∃ mid view, (snapshotM parent.id).run ⟨exe, path, none⟩ mid = .ok (some view) v ∧
        view.matchesInitial parent canonical = true := by
      apply Triple.of_ok called; unfold ensurePartition; simp only [normalized]; vcgen <;> simp_all; exact ⟨_, _, ‹_›, ‹_›⟩
    obtain ⟨mid, view, hview, hmatch⟩ := hsnap
    obtain ⟨same, peers⟩ := (Ledger.Snapshot.matchesInitial_iff normalized).mp hmatch
    obtain ⟨perm, unique, nonempty⟩ := initialPartition_exact normalized
    exact ⟨mid, view, hsnap ▸ hview, same, peers, (perm.map _).nodup_iff.mp unique,
      fun empty => nonempty ((perm.trans (by rw [empty])).eq_nil)⟩

/-- Even an exact retry through the installed port must name an eligible
worker on this parent and this particular obligation. -/
public theorem roster_claim {verify : CheckSettlement} {report : Option CheckReport} {eligible : Option CheckClaim}
    {port : Registry} {parent operation id worker : String} {epoch : Nat} {answer : Result}
    (opened : openRegistry exe db verify report eligible (some pin) s = .ok port t)
    (called : port.submit parent operation (.claim id epoch worker) u = .ok answer v) :
    pin.parent.id = parent ∧ (id, worker) ∈ pin.members := by
  obtain ⟨path, _, hsubmit, _⟩ := openRegistry_ok opened; rw [hsubmit] at called; dsimp only at called
  unfold apply applyM at called; rw [registryM_read_bind] at called; dsimp only [ReaderT.run] at called
  by_contra invalid
  have denied : ¬ (pin.parent.id == parent && pin.admits (.claim id epoch worker)) = true := by simpa [Ledger.Roster.admits] using invalid
  simp only [denied, Bool.false_eq_true, ↓reduceIte] at called; exact EIO.throw_bind_ok_absurd called

/-- The successful decoder checks even the worker identities hidden by
later reassignment. This much requires no premise about storage order. -/
public theorem read_permitted {view : Checkpoint} (heard : readCheckpoint exe db pin s = .ok view t) : view.permitted pin = true := by
  apply Triple.of_ok heard; unfold readCheckpoint; vcgen; grind

/-- Carry a concrete decoded checkpoint across promotion. The order and
per-entry comparisons are explicit provider premises. In particular the
new writer cannot substitute a roster-matching fork of a protected root. -/
public theorem read_recovery {earlier later : Checkpoint} {policy : String} {c : Delegation.Config}
    {initial final : Hydra.AuthorityPromotion.State Ledger.Committed} {epoch : Nat} {otherExe otherDb : System.FilePath}
    (bound : Bound policy pin c) (original : readCheckpoint exe db pin s = .ok earlier t)
    (covered : earlier.history.toList <+: initial.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step initial final)
    (returned : readCheckpoint otherExe otherDb pin u = .ok later v)
    (served : final.CanServe epoch later.history.toList) (checked : Checked pin c later.history.toList) :
    earlier.permitted pin = true ∧ later.permitted pin = true ∧ earlier.history.toList <+: later.history.toList ∧
    Delegation.Progress c (restore c earlier.history.toList) (restore c later.history.toList) ∧
    (restore c later.history.toList).1.accounted c.policy.denote = c.policy.denote c.parent.root.scope ∧
    (restore c later.history.toList).2.Valid :=
  ⟨read_permitted original, read_permitted returned, protected_recovery bound covered steps served checked⟩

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
public theorem static_history {parent : Parent} {scopes : Array Obligation} {view : Checkpoint}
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
    have accepted : view.frontier.matchesInitial parent canonical ∧
        distinctKeys {} view.history.toList = true ∧ fenced {} view.history.toList = true ∧
        view.canonical.all (fun r => decide (r.parent = parent)) = true ∧
        view.history.all (fun
          | .command .. => true
          | .report submitted first => decide (submitted.parent = parent ∧ first.parent = parent)) = true := by
      apply Triple.of_ok heard; unfold readStaticCheckpoint; simp only [normalized]; vcgen; all_goals grind
    obtain ⟨binding, keys, guard, _, rows⟩ := accepted
    obtain ⟨same, peers⟩ := (Ledger.Snapshot.matchesInitial_iff normalized).mp binding
    refine ⟨same, peers, fun before op cmd reply after order prior answer mem => by
      rw [order] at keys; exact (distinct_before keys).2 _ mem rfl, fun before r first after order => ?_⟩
    rw [order] at keys guard
    have parents := (Array.all_eq_true_iff_forall_mem.mp rows) _
      (Array.mem_toList_iff.mp (order ▸ List.mem_append_right _ List.mem_cons_self))
    simp only [decide_eq_true_eq] at parents
    exact ⟨parents.1, parents.2, fenced_before guard, fun _ _ mem =>
      address_ne_of_receiptKey ((distinct_before keys).2 _ mem)⟩

private theorem authorized_before {c : Delegation.Config} {log before after : List Ledger.Committed}
    {base : ReportRefinement.Frontier} (empty : ∀ id, base.records id = none)
    (unique : ∀ prior op cmd reply suffix,
      log = prior ++ Ledger.Committed.command op cmd reply :: suffix →
      ∀ earlier answer, Ledger.Committed.command op earlier answer ∉ prior)
    (commands : ∀ prior op cmd reply suffix,
      log = prior ++ Ledger.Committed.command op cmd reply :: suffix →
      reply ≠ .refused →
        ((restoreFrom c base prior).1.perform c.policy op (action cmd)).1 = .recorded (result reply))
    (order : log = before ++ after) (id : String) (a : Ledger.Assignment)
    (held : (before.foldl updateAssignment {})[id]? = some a) :
    (restoreFrom c base before).1.authorized id ⟨a.epoch, a.worker⟩ := by
  induction before using List.reverseRecOn generalizing after with
  | nil => simp at held
  | append_singleton prior row ih =>
    simp only [List.append_assoc, List.singleton_append] at order
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at held; rw [snoc_from]
    cases row with
    | report => exact ih order held
    | command op cmd reply =>
      refine command_authority (command_unused_from empty (unique _ _ _ _ _ order))
        (commands _ _ _ _ _ order) ?_
      cases cmd <;> cases reply <;> first
        | exact ih order held
        | (simp only [updateAssignment, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, beq_iff_eq] at held
           split at held <;> simp_all)

/-- The retained initial peers and the request present the same starting
frontier even if the caller enumerated the peers in a different order. -/
public theorem static_frontier {view : Checkpoint} {parent : Parent} {scopes : Array Obligation}
    (heard : readStaticCheckpoint exe db parent scopes s = .ok view t) :
    (scopes.toList.map Ledger.Obligation.id).Nodup ∧
      peerFrontier view.frontier.peers = peerFrontier scopes := by
  cases normalized : initialPartition scopes with
  | none => apply False.elim <| Triple.of_ok heard ?_; unfold readStaticCheckpoint; simp [normalized]; vcgen
  | some canonical =>
    obtain ⟨perm, unique, _⟩ := initialPartition_exact normalized; have d := (perm.map _).nodup_iff.mp unique
    exact ⟨d, peer_permutation d (static_history heard).2.1⟩

/-- A fixed SQLite partition starts with its own peers. The successful
read supplies fresh receipt addresses and the assignment at submission.
Worker permission for successful claims, settlement policy, authenticated
input, name membership and agreement with the first answer remain explicit. -/
public theorem static_checked {view : Checkpoint} {c : Delegation.Config} {scopes : Array Obligation}
    (heard : readStaticCheckpoint exe db c.parent scopes s = .ok view t) (owner : List String → String)
    (routes : ∀ peer ∈ scopes, ∀ name ∈ c.policy.denote peer.scope, owner name = peer.id)
    (commands : ∀ before op cmd reply after, view.history.toList = before ++ Ledger.Committed.command op cmd reply :: after →
      reply ≠ .refused → Delegation.Allowed c (action cmd) ∧ ScopeCheck c cmd ∧
        ((restoreFrom c (peerFrontier scopes) before).1.perform c.policy op (action cmd)).1 = .recorded (result reply))
    (reports : ∀ before submitted first after, view.history.toList = before ++ Ledger.Committed.report submitted first :: after →
      c.boundInput (ReportRefinement.cite submitted) ∧
      (∃ ob, (restoreFrom c (peerFrontier scopes) before).1.frontier submitted.shard = some ob ∧ submitted.name ∈ c.policy.denote ob.scope) ∧
      match (restoreFrom c (peerFrontier scopes) before).2.canonical (ReportRefinement.cite submitted).logicalKey with
      | none => submitted = first | some known => known = ReportRefinement.cite first ∧ known.fact = submitted.fact) :
    CheckedFrom c (peerFrontier scopes) view.history.toList := by
  obtain ⟨_, _, fresh, published⟩ := static_history heard
  refine ⟨peer_valid (static_frontier heard).1 owner routes, fun before row after order => ?_⟩
  cases row with
  | command => exact ⟨command_unused_from (fun _ => rfl) (fresh _ _ _ _ _ order), commands _ _ _ _ _ order⟩
  | report submitted first =>
    obtain ⟨same, _, held, unused⟩ := published _ _ _ _ order
    have empty := report_unused_from (c := c) (base := peerFrontier scopes) (log := before) (r := submitted) unused
    obtain ⟨input, scope, canonical⟩ := reports _ _ _ _ order
    exact ⟨empty, report_effect empty (authorized_before (c := c) (base := peerFrontier scopes) (fun _ => rfl) fresh
      (fun _ _ _ _ _ eq pos => (commands _ _ _ _ _ eq pos).2.2) order _ _ held) same input scope canonical⟩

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

/-- A returned checkpoint supplies operation and physical receipt freshness
at every prefix of its decoded order. Given successful command comparisons,
the submitted assignment is current at that prefix. The provider still
establishes input, scope membership and canonical agreement. -/
public theorem read_checked {view : Checkpoint} {c : Delegation.Config} (heard : readCheckpoint exe db pin s = .ok view t)
    (commands : ∀ before op cmd reply after, view.history.toList = before ++ Ledger.Committed.command op cmd reply :: after →
      reply ≠ .refused → ScopeCheck c cmd ∧ ((restore c before).1.perform c.policy op (action cmd)).1 = .recorded (result reply))
    (parent : pin.parent = c.parent)
    (reports : ∀ before submitted first after, view.history.toList = before ++ Ledger.Committed.report submitted first :: after →
      c.boundInput (ReportRefinement.cite submitted) ∧
      (∃ ob, (restore c before).1.frontier submitted.shard = some ob ∧ submitted.name ∈ c.policy.denote ob.scope) ∧
      match (restore c before).2.canonical (ReportRefinement.cite submitted).logicalKey with
      | none => submitted = first | some known => known = ReportRefinement.cite first ∧ known.fact = submitted.fact) :
    Checked pin c view.history.toList := by
  have permitted := read_permitted heard; simp only [Checkpoint.permitted, Bool.and_eq_true_iff] at permitted
  obtain ⟨⟨⟨_, allKeys⟩, guard⟩, rows⟩ := permitted; intro before row after order
  have unique := allKeys; rw [order] at unique; have fresh := (distinct_before unique).2
  have allowed := (Array.all_eq_true_iff_forall_mem.mp rows) row (Array.mem_toList_iff.mp (order ▸ by simp))
  cases row with
  | command => exact ⟨command_unused fun _ _ mem => fresh _ mem rfl, allowed, commands _ _ _ _ _ order⟩
  | report submitted first =>
    rw [order] at guard; obtain ⟨input, scope, canonical⟩ := reports _ _ _ _ order
    simp only [eligible, Bool.and_eq_true_iff, decide_eq_true_eq] at allowed
    have empty := report_unused (c := c) (log := before) (r := submitted) fun _ _ m => address_ne_of_receiptKey (fresh _ m)
    exact ⟨empty, report_effect empty (authorized_before (c := c) (base := (Delegation.initial c).1) (fun _ => rfl)
      (fun _ _ _ _ _ eq _ _ m => by rw [eq] at allKeys; exact (distinct_before allKeys).2 _ m rfl)
      (fun _ _ _ _ _ eq pos => (commands _ _ _ _ _ eq pos).2) order _ _ (fenced_before guard))
      (allowed.1.1.trans parent) input scope canonical⟩

end Hydra.Controller.ShardAuthority.SQLite

namespace Hydra.Controller.ShardAuthority.Materialize

open Hydra.Evaluator
open Delegation Delegation.Joint
open Hydra.WP Std.WP
set_option experimental.vcgen true

local notation "Row" => Ledger.Committed

private theorem visited {α β : Type} {f : α → IO β} {xs : Array α} {ys : Array β}
    {x : α} {s t : World} (mem : x ∈ xs) (done : xs.mapM f s = .ok ys t) :
    ∃ y ∈ ys, ∃ u v, f x u = .ok y v := by
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp (Array.mem_toList_iff.mpr mem)
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp, split, List.mapM_append, List.mapM_cons] at done
  generalize before.mapM f = goBefore at done
  generalize after.mapM f = goAfter at done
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
      (registry.ensure (citation attempt canonical selection)).toBaseIO u = ⟨reply, v⟩ := by
  have make : intentFor attempt canonical =
      fun value => (pure (citation attempt canonical value) : Except String SelectedIntent) := by
    funext value; simp [intentFor, parent, citation]
  unfold register at done; simp only [decoded, make, Array.mapM_pure] at done
  rw [show (do let job ← Except.ok job; pure ((select canonical.name job).map (citation attempt canonical)) :
    Except String _) = .ok _ from rfl] at done
  dsimp only at done
  generalize hm : (Array.mapM (fun intent => do return (intent, ← (registry.ensure intent).toBaseIO))
    ((select canonical.name job).map (citation attempt canonical)) : IO _) = act at done
  have hmap : ∃ xs, act s = .ok xs t ∧ item = ⟨canonical, .ok xs⟩ := by
    apply Triple.of_ok done; vcgen; subst_vars; exact ⟨_, ‹_›, rfl⟩
  obtain ⟨xs, mapped, rfl⟩ := hmap; rw [← hm] at mapped
  obtain ⟨⟨_, reply⟩, found, u, w, called⟩ := visited (Array.mem_map.mpr ⟨selection, required, rfl⟩) mapped
  apply Triple.of_ok called; vcgen
  · cases ‹(_, _) = (_, reply)›; exact ⟨_, _, u, _, rfl, found, EIO.toBaseIO_eq_ok.mpr ‹_›⟩
  · cases ‹(_, _) = (_, reply)›; exact ⟨_, _, u, _, rfl, found, EIO.toBaseIO_eq_error.mpr ‹_›⟩

/-- Reconciliation includes the result of the actual registration call
for this report and selection. Even a successful outer IO action can
return an uncertain or conflicting individual registration. -/
@[expose] public def Attempted (registry : RegistrationRegistry) (attempt : Journal.Attempt)
    (canonical : Ledger.Report) (selection : String) (items : Array Materialized) : Prop :=
  ∃ item ∈ items, item.canonical = canonical ∧ ∃ registrations reply u v,
    item.registrations = .ok registrations ∧
    (citation attempt canonical selection, reply) ∈ registrations ∧
    (registry.ensure (citation attempt canonical selection)).toBaseIO u = ⟨reply, v⟩

variable {authority : Ledger.Registry} {items : Array Materialized} {s t u : World}

/-- Follow both traversals in the controller, including unrelated reports
and selections before and after the requested one. -/
public theorem reconcile_selected {rows : Array Ledger.Report}
    (parent : canonical.parent.id = parentId attempt) (decoded : Report.job canonical = .ok job)
    (required : selection ∈ select canonical.name job) (read : authority.reports (parentId attempt) s = .ok (some rows) u)
    (included : canonical ∈ rows) (done : reconcile authority registry select attempt s = .ok (some items) t) :
    Attempted registry attempt canonical selection items := by
  unfold reconcile at done; generalize hg : Array.mapM (register registry attempt select) = go at done
  have hmap : go rows u = .ok items t := by
    apply Triple.of_ok done; vcgen
    · cases read.symm.trans (by assumption : authority.reports _ _ = _); simp_all
    · cases ‹_ = some _›
  rw [← hg] at hmap; obtain ⟨item, found, _, _, call⟩ := visited included hmap
  exact ⟨item, found, selected parent decoded required call⟩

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
