module

public import HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
public import HydraRegistryShardSQLite.Delegation
import all HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
import all HydraEvaluationLaws.Execution.ShardReportIdentity
import Std.Data.HashSet.Lemmas
import all HydraRegistryShardSQLite.Registry
import all HydraRegistryShardSQLite.Delegation
import all HydraEvaluationShards.ShardAuthority.Registry
import HydraFoundationProof.WP

/-! Relate the installed dynamic SQLite root and a successful joint
checkpoint read to the typed interpretation. The actual database and
storage history remain provider obligations. -/

namespace Hydra.Controller.ShardAuthority.SQLite

open Delegation.Joint
open scoped Hydra.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Token} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem eio_throw_ne_ok {ε α : Type} {e : ε} {a : α} {s t : Token}
    (h : (throw e : EIO ε α) s = .ok a t) : False := by
  apply Hydra.WP.Triple.of_ok h
  vcgen

private theorem registryM_read_bind {α : Type} (ctx : Context) (k : Context → RegistryM α) :
    ReaderT.run (do let c ← read; k c) ctx = ReaderT.run (k ctx) ctx :=
  pure_bind ctx (fun c => ReaderT.run (k c) ctx)

variable {exe db : System.FilePath} {pin : Ledger.Roster} {s t u v : Token}

/-- A successful static registration or retry through the installed SQLite
port observed the exact initial peers under the requested parent. This is
a separate snapshot after the registration transaction. -/
public theorem static_registration {verify : CheckSettlement} {report : Option CheckReport}
    {eligible : Option CheckClaim} {port : Registry} {parent : Parent}
    {scopes : Array Obligation} {answer : Registration}
    (opened : openRegistry exe db verify report eligible none s = .ok port t)
    (called : port.ensurePartition parent scopes u = .ok answer v)
    (accepted : answer ≠ .conflict) :
    ∃ mid view, port.snapshot parent.id mid = .ok (some view) v ∧
      view.parent = parent ∧ view.peers.toList.Perm scopes.toList ∧
      (scopes.toList.map Ledger.Obligation.id).Nodup ∧ scopes.toList ≠ [] := by
  unfold openRegistry at opened
  obtain ⟨path, _, _, built⟩ := io_bind_ok.mp opened
  obtain ⟨hb, rfl⟩ := eio_pure_ok built
  cases hb
  change ensurePartition exe path parent scopes u = .ok answer v at called
  unfold ensurePartition at called
  cases normalized : initialPartition scopes with
  | none =>
    rw [normalized] at called
    dsimp only at called
    obtain ⟨hc, _⟩ := eio_pure_ok called
    cases hc
    contradiction
  | some canonical =>
    rw [normalized] at called
    dsimp only at called
    obtain ⟨result, mid, _, continued⟩ := io_bind_ok.mp called
    split at continued
    · obtain ⟨hc, _⟩ := eio_pure_ok continued
      cases hc
      contradiction
    obtain ⟨observed, last, read, checked⟩ := io_bind_ok.mp continued
    cases observed with
    | none =>
      obtain ⟨hc, _⟩ := eio_pure_ok checked
      cases hc
      contradiction
    | some view =>
      dsimp only at checked
      split at checked
      · rename_i checkedPeers
        obtain ⟨hc, rfl⟩ := eio_pure_ok checked
        cases hc
        obtain ⟨same, peers⟩ := (Ledger.Snapshot.matchesInitial_iff normalized).mp checkedPeers
        obtain ⟨perm, unique, nonempty⟩ := initialPartition_exact normalized
        exact ⟨mid, view, read, same, peers, (perm.map _).nodup_iff.mp unique,
          fun empty => nonempty ((perm.trans (by rw [empty])).eq_nil)⟩
      · obtain ⟨hc, _⟩ := eio_pure_ok checked
        cases hc
        contradiction

/-- Even an exact retry through the installed port must name an eligible
worker on this parent and this particular obligation. -/
public theorem roster_claim {verify : CheckSettlement} {report : Option CheckReport}
    {eligible : Option CheckClaim} {port : Registry} {parent operation id worker : String}
    {epoch : Nat} {answer : Result}
    (opened : openRegistry exe db verify report eligible (some pin) s = .ok port t)
    (called : port.submit parent operation (.claim id epoch worker) u = .ok answer v) :
    pin.parent.id = parent ∧ (id, worker) ∈ pin.members := by
  unfold openRegistry at opened
  obtain ⟨path, _, _, built⟩ := io_bind_ok.mp opened
  obtain ⟨hb, rfl⟩ := eio_pure_ok built
  cases hb
  change apply exe path verify eligible parent operation (.claim id epoch worker) (some pin) u =
    .ok answer v at called
  unfold apply applyM at called
  rw [registryM_read_bind] at called
  dsimp only [ReaderT.run] at called
  by_contra invalid
  have denied : ¬ (pin.parent.id == parent && pin.admits (.claim id epoch worker)) = true := by
    simpa [Ledger.Roster.admits] using invalid
  simp only [denied, Bool.false_eq_true, ↓reduceIte] at called
  obtain ⟨_, _, hthrow, _⟩ := io_bind_ok.mp called
  exact eio_throw_ne_ok hthrow

/-- The successful decoder checks even the worker identities hidden by
later reassignment. This much requires no premise about storage order. -/
public theorem read_permitted {view : Checkpoint}
    (heard : readCheckpoint exe db pin s = .ok view t) :
    view.permitted pin = true := by
  unfold readCheckpoint at heard
  obtain ⟨decoded, _, _, ok⟩ := io_bind_ok.mp heard
  split at ok
  · obtain ⟨ho, rfl⟩ := eio_pure_ok ok
    cases ho
    assumption
  · obtain ⟨_, _, hthrow, _⟩ := io_bind_ok.mp ok
    exact False.elim (eio_throw_ne_ok hthrow)

/-- Carry a concrete decoded checkpoint across promotion. The order and
per-entry comparisons are explicit provider premises. In particular the
new writer cannot substitute a roster-matching fork of a protected root. -/
public theorem read_recovery {earlier later : Checkpoint} {policy : String} {c : Delegation.Config}
    {initial final : Hydra.AuthorityPromotion.State Ledger.Committed} {epoch : Nat}
    {otherExe otherDb : System.FilePath}
    (bound : Bound policy pin c)
    (original : readCheckpoint exe db pin s = .ok earlier t)
    (covered : earlier.history.toList <+: initial.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step initial final)
    (returned : readCheckpoint otherExe otherDb pin u = .ok later v)
    (served : final.CanServe epoch later.history.toList)
    (checked : Checked pin c later.history.toList) :
    earlier.permitted pin = true ∧ later.permitted pin = true ∧
    earlier.history.toList <+: later.history.toList ∧
    Delegation.Progress c (restore c earlier.history.toList) (restore c later.history.toList) ∧
    (restore c later.history.toList).1.accounted c.policy.denote = c.policy.denote c.parent.root.scope ∧
    (restore c later.history.toList).2.Valid :=
  ⟨read_permitted original, read_permitted returned, protected_recovery bound covered steps served checked⟩

private theorem distinct_before {seen : Std.HashSet ReceiptKey} {before after : List Ledger.Committed}
    {row : Ledger.Committed} (valid : distinctKeys seen (before ++ row :: after) = true) :
    receiptKey row ∉ seen ∧ ∀ prior ∈ before, receiptKey row ≠ receiptKey prior := by
  induction before generalizing seen with
  | nil =>
    simp only [List.nil_append, distinctKeys] at valid
    split at valid
    · contradiction
    · simp_all
  | cons prior rest ih =>
    simp only [List.cons_append, distinctKeys] at valid
    split at valid
    · contradiction
    obtain ⟨absent, earlier⟩ := ih valid
    simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at absent
    exact ⟨absent.2, fun x mem => by
      rcases List.mem_cons.mp mem with rfl | later
      · exact Ne.symm absent.1
      · exact earlier x later⟩

private theorem fenced_before {live : Assignments} {before after : List Ledger.Committed}
    {r first : Ledger.Report} (valid : fenced live (before ++ .report r first :: after) = true) :
    (before.foldl updateAssignment live)[r.shard]? = some r.assignment := by
  induction before generalizing live with
  | nil => simp [fenced] at valid; exact valid.1
  | cons prior rest ih =>
    simp only [List.cons_append, fenced] at valid
    split at valid <;> simp_all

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
  unfold readStaticCheckpoint at heard
  cases normalized : initialPartition scopes with
  | none =>
    rw [normalized] at heard
    dsimp only at heard
    exact False.elim (eio_throw_ne_ok heard)
  | some canonical =>
    rw [normalized] at heard
    dsimp only at heard
    obtain ⟨decoded, _, _, ok⟩ := io_bind_ok.mp heard
    split at ok
    · rename_i accepted
      obtain ⟨ho, rfl⟩ := eio_pure_ok ok
      cases ho
      simp only [Bool.and_eq_true_iff] at accepted
      obtain ⟨⟨⟨⟨binding, keys⟩, guard⟩, _⟩, rows⟩ := accepted
      obtain ⟨same, peers⟩ := (Ledger.Snapshot.matchesInitial_iff normalized).mp binding
      refine ⟨same, peers, ?_, ?_⟩
      · intro before op cmd reply after order prior answer mem
        rw [order] at keys
        exact (distinct_before keys).2 _ mem rfl
      · intro before r first after order
        rw [order] at keys guard
        have member : Ledger.Committed.report r first ∈ view.history :=
          Array.mem_toList_iff.mp (order ▸ by simp)
        have parents := (Array.all_eq_true_iff_forall_mem.mp rows) _ member
        simp only [decide_eq_true_eq] at parents
        refine ⟨parents.1, parents.2, fenced_before guard, ?_⟩
        intro other answer mem eq
        apply (distinct_before keys).2 _ mem
        simpa [receiptKey, ReportRefinement.cite, Hydra.Evaluation.ShardReportIdentity.Report.address, and_assoc] using eq
    · obtain ⟨_, _, hthrow, _⟩ := io_bind_ok.mp ok
      exact False.elim (eio_throw_ne_ok hthrow)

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
    specialize ih order
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at held
    rw [snoc_from]
    cases row with
    | report => exact ih held
    | command op cmd reply =>
      refine command_authority (command_unused_from empty (unique _ _ _ _ _ order))
        (commands _ _ _ _ _ order) ?_
      cases cmd <;> cases reply <;> first
        | exact ih held
        | simp only [updateAssignment, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase,
            beq_iff_eq] at held
          split at held <;> simp_all

/-- The retained initial peers and the request present the same starting
frontier even if the caller enumerated the peers in a different order. -/
public theorem static_frontier {view : Checkpoint} {parent : Parent} {scopes : Array Obligation}
    (heard : readStaticCheckpoint exe db parent scopes s = .ok view t) :
    (scopes.toList.map Ledger.Obligation.id).Nodup ∧
      peerFrontier view.frontier.peers = peerFrontier scopes := by
  have peers := (static_history heard).2.1
  cases normalized : initialPartition scopes with
  | none =>
    unfold readStaticCheckpoint at heard
    rw [normalized] at heard
    dsimp only at heard
    exact False.elim (eio_throw_ne_ok heard)
  | some canonical =>
    obtain ⟨perm, unique, _⟩ := initialPartition_exact normalized
    have distinct := (perm.map _).nodup_iff.mp unique
    exact ⟨distinct, peer_permutation distinct peers⟩

/-- A fixed SQLite partition starts with its own peers. The successful
read supplies fresh receipt addresses and the assignment at submission.
Worker permission for successful claims, settlement policy, authenticated
input, name membership and agreement with the first answer remain explicit. -/
public theorem static_checked {view : Checkpoint} {c : Delegation.Config}
    {scopes : Array Obligation}
    (heard : readStaticCheckpoint exe db c.parent scopes s = .ok view t)
    (owner : List String → String)
    (routes : ∀ peer ∈ scopes, ∀ name ∈ c.policy.denote peer.scope, owner name = peer.id)
    (commands : ∀ before op cmd reply after,
      view.history.toList = before ++ Ledger.Committed.command op cmd reply :: after →
      reply ≠ .refused → Delegation.Allowed c (action cmd) ∧ ScopeCheck c cmd ∧
        ((restoreFrom c (peerFrontier scopes) before).1.perform c.policy op (action cmd)).1 =
          .recorded (result reply))
    (reports : ∀ before submitted first after,
      view.history.toList = before ++ Ledger.Committed.report submitted first :: after →
      c.boundInput (ReportRefinement.cite submitted) ∧
      (∃ ob, (restoreFrom c (peerFrontier scopes) before).1.frontier submitted.shard = some ob ∧
        submitted.name ∈ c.policy.denote ob.scope) ∧
      match (restoreFrom c (peerFrontier scopes) before).2.canonical (ReportRefinement.cite submitted).logicalKey with
      | none => submitted = first
      | some known => known = ReportRefinement.cite first ∧ known.fact = submitted.fact) :
    CheckedFrom c (peerFrontier scopes) view.history.toList := by
  have distinct := (static_frontier heard).1
  obtain ⟨_, _, fresh, published⟩ := static_history heard
  refine ⟨peer_valid distinct owner routes, ?_⟩
  intro before row after order
  cases row with
  | command op cmd reply =>
    exact ⟨command_unused_from (fun _ => rfl) (fresh _ _ _ _ _ order), commands _ _ _ _ _ order⟩
  | report submitted first =>
    obtain ⟨same, _, held, unused⟩ := published _ _ _ _ order
    have current := authorized_before (c := c) (base := peerFrontier scopes) (fun _ => rfl) fresh
      (fun _ _ _ _ _ eq positive => (commands _ _ _ _ _ eq positive).2.2) order _ _ held
    have empty := report_unused_from (c := c) (base := peerFrontier scopes) (log := before)
      (r := submitted) unused
    obtain ⟨input, scope, canonical⟩ := reports _ _ _ _ order
    exact ⟨empty, report_effect empty current same input scope canonical⟩

/-- Connect two actual reads across a protected handoff. The caller can
reorder the static peers. The served order must extend the protected prefix,
and the same interpretation must justify its checked effects. -/
public theorem static_recovery {earlier later : Checkpoint} {c : Delegation.Config}
    {before after : Array Obligation}
    {initial final : Hydra.AuthorityPromotion.State Ledger.Committed} {epoch : Nat}
    {otherExe otherDb : System.FilePath}
    (original : readStaticCheckpoint exe db c.parent before s = .ok earlier t)
    (covered : earlier.history.toList <+: initial.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step initial final)
    (returned : readStaticCheckpoint otherExe otherDb c.parent after u = .ok later v)
    (same : before.toList.Perm after.toList)
    (served : final.CanServe epoch later.history.toList)
    (checked : CheckedFrom c (peerFrontier after) later.history.toList) :
    earlier.history.toList <+: later.history.toList ∧
    Delegation.Progress c (restoreFrom c (peerFrontier earlier.frontier.peers) earlier.history.toList)
      (restoreFrom c (peerFrontier later.frontier.peers) later.history.toList) ∧
    (restoreFrom c (peerFrontier after) later.history.toList).1.accounted c.policy.denote =
      (children after).names c.policy.denote ∧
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
public theorem read_checked {view : Checkpoint} {c : Delegation.Config}
    (heard : readCheckpoint exe db pin s = .ok view t)
    (commands : ∀ before op cmd reply after,
      view.history.toList = before ++ Ledger.Committed.command op cmd reply :: after →
      reply ≠ .refused → ScopeCheck c cmd ∧
        ((restore c before).1.perform c.policy op (action cmd)).1 = .recorded (result reply))
    (parent : pin.parent = c.parent)
    (reports : ∀ before submitted first after,
      view.history.toList = before ++ Ledger.Committed.report submitted first :: after →
      c.boundInput (ReportRefinement.cite submitted) ∧
      (∃ ob, (restore c before).1.frontier submitted.shard = some ob ∧
        submitted.name ∈ c.policy.denote ob.scope) ∧
      match (restore c before).2.canonical (ReportRefinement.cite submitted).logicalKey with
      | none => submitted = first
      | some known => known = ReportRefinement.cite first ∧ known.fact = submitted.fact) :
    Checked pin c view.history.toList := by
  have permitted := read_permitted heard
  simp only [Checkpoint.permitted, Bool.and_eq_true_iff] at permitted
  obtain ⟨⟨⟨_, unique⟩, guard⟩, rows⟩ := permitted
  intro before row after order
  have allKeys := unique
  rw [order] at unique
  have fresh := (distinct_before unique).2
  have member : row ∈ view.history := Array.mem_toList_iff.mp (order ▸ by simp)
  have allowed := (Array.all_eq_true_iff_forall_mem.mp rows) row member
  cases row with
  | command op cmd reply =>
    refine ⟨command_unused ?_, allowed, commands _ _ _ _ _ order⟩
    intro prior answer mem
    exact fresh _ mem rfl
  | report submitted first =>
    rw [order] at guard
    have current := authorized_before (c := c) (base := (Delegation.initial c).1) (fun _ => rfl)
      (fun _ _ _ _ _ eq _ _ mem => by rw [eq] at allKeys; exact (distinct_before allKeys).2 _ mem rfl)
      (fun _ _ _ _ _ eq positive => (commands _ _ _ _ _ eq positive).2) order _ _ (fenced_before guard)
    obtain ⟨input, scope, canonical⟩ := reports _ _ _ _ order
    simp only [eligible, Bool.and_eq_true_iff, decide_eq_true_eq] at allowed
    have empty := report_unused (c := c) (log := before) (r := submitted) (by
      intro other answer mem same
      apply fresh _ mem
      simpa [receiptKey, ReportRefinement.cite, Hydra.Evaluation.ShardReportIdentity.Report.address, and_assoc] using same)
    exact ⟨empty, report_effect empty current (allowed.1.1.trans parent) input scope canonical⟩

end Hydra.Controller.ShardAuthority.SQLite
