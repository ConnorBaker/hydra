module

public import HydraAuthority.AuthorityPromotion
public import HydraRegistryShardSQLiteLaws.ShardAuthority.Delegation
import all HydraRegistryShardSQLiteLaws.ShardAuthority.Delegation
import all HydraRegistryShardSQLiteLaws.ShardAuthority.ReportRefinement
import all HydraEvaluationShards.ShardAuthority.Registry
import all HydraEvaluationLaws.Execution.ShardAuthority
import all HydraEvaluationLaws.Execution.ShardReportAuthority
import all HydraEvaluationLaws.Execution.ShardReportIdentity

/-! A single parent journal of typed provider receipts. The provider
establishes the order and the per-entry comparison. Refused settlements
can lack a partition proof. They still consume their operation identity. -/

namespace Hydra.Controller.ShardAuthority.Delegation.Joint

open Hydra.Evaluation
open Hydra.Evaluation.ShardAuthority
open ReportRefinement (Citation Frontier cite)

local notation "Pair" => ReportRefinement.Ledger
local notation "Action" => Command String String String String
local notation "Row" => Ledger.Committed

variable {c : Config} {pin : Ledger.Roster} {s t : Pair} {log prior : List Row}

/-- The policy tag selects the interpretation of scopes, certificates and
bound inputs. The roster binds this interpretation to one exact root. -/
public structure Bound (policy : String) (pin : Ledger.Roster) (c : Config) : Prop where
  /-- The same parent and root are interpreted. -/
  parent : pin.parent = c.parent
  /-- The configured policy identifier agrees. -/
  tag : pin.policy = policy
  /-- Every roster entry is retained in order. -/
  workers : pin.members = c.roster

/-- Interpret a normalized successor inventory. For accepted settlements
the comparison below requires an exact list of distinct successors. -/
public def children (rows : Array Ledger.Obligation) : Successors String String :=
  fun i => (rows.toList.find? (·.id == i)).map (·.scope)

/-- Distinct identifiers give an exact interpretation of the stored
successor array, including the empty case. -/
public theorem children_exact {rows : Array Ledger.Obligation}
    (distinct : (rows.toList.map (·.id)).Nodup) (i scope : String) :
    children rows i = some scope ↔ (⟨i, scope⟩ : Ledger.Obligation) ∈ rows.toList := by
  unfold children
  constructor
  · intro found
    obtain ⟨⟨id, value⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp found
    have eq : id = i := by simpa using List.find?_some hit
    subst id
    exact List.mem_of_find?_eq_some hit
  · intro present
    cases hit : rows.toList.find? (·.id == i) with
    | none => simpa using List.find?_eq_none.mp hit _ present
    | some row =>
      have same := Ledger.eq_of_obligation_key distinct row _ (List.mem_of_find?_eq_some hit)
        present (by simpa using List.find?_some hit)
      subst row
      rfl

/-- A fixed partition starts with just its waiting peers. The manifest
root describes the request and contributes no additional obligation. -/
public def peerFrontier (scopes : Array Ledger.Obligation) : Frontier :=
  ⟨fun id => (children scopes id).map Obligation.waiting, (children scopes).keys, ∅, ∅, fun _ => none⟩

/-- Replay has the same starting frontier under a permutation of peers. -/
public theorem peer_permutation {left right : Array Ledger.Obligation}
    (distinct : (right.toList.map Ledger.Obligation.id).Nodup)
    (same : left.toList.Perm right.toList) :
    peerFrontier left = peerFrontier right := by
  have unique := (same.map Ledger.Obligation.id).nodup_iff.mpr distinct
  have equal : children left = children right := by
    funext id
    apply Option.ext
    intro scope
    rw [children_exact unique, children_exact distinct]
    exact same.mem_iff
  unfold peerFrontier
  rw [equal]

/-- Each peer's denotation routes to its own identifier. This excludes
overlap, without any requirement that every requested name occurs. -/
public theorem peer_valid {scopes : Array Ledger.Obligation}
    (distinct : (scopes.toList.map Ledger.Obligation.id).Nodup)
    (owner : List String → String)
    (routes : ∀ peer ∈ scopes, ∀ name ∈ c.policy.denote peer.scope, owner name = peer.id) :
    Valid c (peerFrontier scopes) := by
  constructor
  · apply (scopes.toList.map Ledger.Obligation.id).finite_toSet.subset
    rintro i ⟨scope, hit⟩
    exact List.mem_map_of_mem (f := Ledger.Obligation.id) ((children_exact distinct i scope).mp hit)
  · intro i r found
    obtain ⟨scope, hit, _⟩ := Option.map_eq_some_iff.mp found
    exact ⟨scope, hit⟩
  · intro i r found
    obtain ⟨scope, _, rfl⟩ := Option.map_eq_some_iff.mp found
    simp [Obligation.waiting]
  · intro i a found j b other
    obtain ⟨x, left, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨y, right, rfl⟩ := Option.map_eq_some_iff.mp other
    intro name hx hy
    have route {k z} (hit : children scopes k = some z) (inside : name ∈ c.policy.denote z) :
        owner name = k :=
      routes ⟨k, z⟩ (Array.mem_toList_iff.mp ((children_exact distinct k z).mp hit)) name inside
    exact (route left hx).symm.trans (route right hy)

/-- The conserved initial domain is the union of peer meanings. -/
public theorem peer_accounted (c : Config) (scopes : Array Ledger.Obligation) :
    (peerFrontier scopes).accounted c.policy.denote = (children scopes).names c.policy.denote := by
  ext name
  simp [State.accounted, State.failedNames, State.pendingNames, peerFrontier, Successors.names,
    Option.map_eq_some_iff, Obligation.waiting]

/-- Translate provider commands without changing scope or epoch. -/
public def action : Ledger.Command → Action
  | .claim i epoch worker => .claim i epoch worker
  | .settle i a covered proof next => .settle i ⟨a.epoch, a.worker⟩ covered proof (children next)
  | .abandon i a => .abandon i ⟨a.epoch, a.worker⟩

public def result : Ledger.Receipt → Receipt String
  | .assigned a => .assigned ⟨a.epoch, a.worker⟩
  | .settled => .settled
  | .abandoned => .abandoned
  | .refused => .refused

/-- A refusal remembers the submitted request, including when the
certificate checker rejected it before delegation was possible. -/
private noncomputable def refused (s : Pair) (op : String) (cmd : Ledger.Command) : Pair :=
  ({ s.1 with records := Function.update s.1.records op (some ⟨action cmd, .refused⟩) }, s.2)

/-- Recover both states together, preserving unsuccessful operation IDs. -/
public noncomputable def advance (c : Config) (s : Pair) : Row → Pair
  | .command op cmd reply =>
    if reply = .refused then refused s op cmd else ((s.1.perform c.policy op (action cmd)).2, s.2)
  | .report report _ => (c.perform s report).2

/-- Replay from the supplied initial obligations with no published reports. -/
public noncomputable def restoreFrom (c : Config) (base : Frontier) (log : List Row) : Pair :=
  log.foldl (advance c) (base, ShardReportIdentity.State.empty)

/-- Specialize replay to the dynamic root. -/
public noncomputable def restore (c : Config) (log : List Row) : Pair :=
  restoreFrom c (initial c).1 log

/-- Semantic conditions on a successful command in addition to a matching
model result. A finite scope provider can use checked_partition. -/
public def ScopeCheck (c : Config) : Ledger.Command → Prop
  | .settle _ _ covered _ next =>
    (next.toList.map (·.id)).Nodup ∧
      Partition c covered (children next)
  | _ => True

/-- Per-entry provider comparison. A refused command attests only a fresh
stable negative result and no frontier effect. A successful receipt uses
the immediately preceding joint state, even when the reply was lost. -/
public def Compared (pin : Ledger.Roster) (c : Config) (s : Pair) : Row → Prop
  | .command op cmd reply =>
    s.1.records op = none ∧ pin.admits cmd = true ∧
      (reply ≠ .refused → ScopeCheck c cmd ∧
        (s.1.perform c.policy op (action cmd)).1 = .recorded (result reply))
  | .report submitted canonical =>
    s.2.receipts (cite submitted).address = none ∧
      (c.perform s submitted).1 = .accepted (cite canonical)

/-- Compare every occurrence at its exact position in the same order. -/
public def Checked (pin : Ledger.Roster) (c : Config) (log : List Row) : Prop :=
  ∀ before event after, log = before ++ event :: after → Compared pin c (restore c before) event

variable {policy : String}

variable {base : Frontier}

/-- Check the effect of one receipt. Only a successful command needs
permission. A refused claim can name a worker outside the permitted set. -/
public def Effect (c : Config) (s : Pair) : Row → Prop
  | .command op cmd reply =>
    s.1.records op = none ∧
      (reply ≠ .refused → Allowed c (action cmd) ∧ ScopeCheck c cmd ∧
        (s.1.perform c.policy op (action cmd)).1 = .recorded (result reply))
  | .report submitted first =>
    s.2.receipts (cite submitted).address = none ∧
      (c.perform s submitted).1 = .accepted (cite first)

/-- The comparison starts from the actual parent inventory. -/
public structure CheckedFrom (c : Config) (base : Frontier) (log : List Row) : Prop where
  /-- Live scopes start disjoint with eligible assignments. -/
  valid : Valid c base
  /-- Each comparison uses precisely the preceding receipts. -/
  atCut : ∀ before row after, log = before ++ row :: after →
    Effect c (restoreFrom c base before) row

private theorem Checked.fromRoot (checked : Checked pin c log) (bound : Bound policy pin c) :
    CheckedFrom c (initial c).1 log := by
  refine ⟨start c, ?_⟩
  intro before row after place
  have compared := checked _ _ _ place
  cases row with
  | report => exact compared
  | command op cmd reply =>
    obtain ⟨fresh, member, accepted⟩ := compared
    refine ⟨fresh, fun positive => ⟨?_, accepted positive⟩⟩
    cases cmd with
    | claim id epoch worker => simpa [Ledger.Roster.admits, bound.workers, action, Allowed] using member
    | settle => exact (accepted positive).1.2
    | abandon => trivial

private theorem progress (valid : Valid c s.1)
    {event : Row} (ok : Effect c s event) : Progress c s (advance c s event) := by
  cases event with
  | report report canonical => exact one valid (.report report)
  | command op cmd reply =>
    obtain ⟨fresh, accepted⟩ := ok
    simp only [advance]
    split
    · refine ⟨(with_records (unchanged valid) _).1, (with_records (unchanged valid) _).2, rfl, ?_, .refl⟩
      intro other record found
      have ne : other ≠ op := by rintro rfl; simp [fresh] at found
      simpa only [refused, Function.update_of_ne ne] using found
    · rename_i positive
      exact one valid (.command op _ (accepted positive).1)

private theorem CheckedFrom.earlier (checked : CheckedFrom c base log) (part : prior <+: log) :
    CheckedFrom c base prior := by
  obtain ⟨tail, rfl⟩ := part
  exact ⟨checked.valid, fun before event after split =>
    checked.atCut before event (after ++ tail) (by simp [split])⟩

private theorem CheckedFrom.full (checked : CheckedFrom c base log) :
    Progress c (base, ShardReportIdentity.State.empty) (restoreFrom c base log) := by
  induction log using List.reverseRecOn with
  | nil => exact many (s := (base, ShardReportIdentity.State.empty)) checked.valid []
  | append_singleton rest event ih =>
    have pre := ih (checked.earlier (List.prefix_append _ _))
    have last := progress pre.valid (checked.atCut rest event [] rfl)
    simpa only [restoreFrom, List.foldl_append, List.foldl_cons, List.foldl_nil] using pre.trans last

/-- At every cut, the suffix preserves prior receipts and accounts for
exactly the domains of the starting frontier. -/
public theorem CheckedFrom.recovery (checked : CheckedFrom c base log) (part : prior <+: log) :
    Progress c (restoreFrom c base prior) (restoreFrom c base log) ∧
    (restoreFrom c base log).1.accounted c.policy.denote = base.accounted c.policy.denote ∧
    (restoreFrom c base log).2.Valid := by
  have full := checked.full
  refine ⟨?_, full.accounted,
    ShardReportIdentity.State.valid_of_steps full.reports ShardReportIdentity.State.valid_empty⟩
  obtain ⟨tail, rfl⟩ := part
  induction tail using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at full ⊢
    exact many (s := restoreFrom c base prior) full.valid []
  | append_singleton rest event ih =>
    rw [← List.append_assoc] at checked ⊢
    have smaller := checked.earlier (List.prefix_append _ _)
    have pre := ih smaller smaller.full
    have last := progress pre.valid (checked.atCut _ event [] rfl)
    simpa only [restoreFrom, List.foldl_append, List.foldl_cons, List.foldl_nil] using pre.trans last

/-- Any earlier cut recovers its entire typed prefix. The later state
preserves old operation receipts, physical and logical citations, fences
and scope ownership, and accounts for the original root. -/
public theorem Checked.recovery (checked : Checked pin c log) (bound : Bound policy pin c)
    (part : prior <+: log) :
    Progress c (restore c prior) (restore c log) ∧
    (restore c log).1.accounted c.policy.denote = c.policy.denote c.parent.root.scope ∧
    (restore c log).2.Valid := by
  obtain ⟨steps, accounted, valid⟩ := (checked.fromRoot bound).recovery part
  exact ⟨steps, accounted.trans (State.initial_accounted _ _ _), valid⟩

/-- A replacement serving after promotion covers the protected joint
history. Unprotected suffixes and forks are outside this premise. -/
public theorem protected_recovery {before after : Hydra.AuthorityPromotion.State Row} {epoch : Nat}
    (bound : Bound policy pin c) (covered : prior <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch log) (checked : Checked pin c log) :
    prior <+: log ∧ Progress c (restore c prior) (restore c log) ∧
    (restore c log).1.accounted c.policy.denote = c.policy.denote c.parent.root.scope ∧
    (restore c log).2.Valid := by
  have kept := covered.trans (Hydra.AuthorityPromotion.State.served_prefix_of_steps steps served)
  exact ⟨kept, checked.recovery bound kept⟩

private theorem snoc_from (c : Config) (base : Frontier) (xs : List Row) (event : Row) :
    restoreFrom c base (xs ++ [event]) = advance c (restoreFrom c base xs) event := by
  simp [restoreFrom, List.foldl_append]

private theorem snoc (c : Config) (xs : List Row) (event : Row) :
    restore c (xs ++ [event]) = advance c (restore c xs) event := by
  exact snoc_from c (initial c).1 xs event

/-- A successful command changes authority only on its own shard. A settlement
may introduce successors, but each such identifier must have been fresh. -/
public theorem command_authority {op id : String} {cmd : Ledger.Command} {reply : Ledger.Receipt}
    {a : Ledger.Assignment} (fresh : s.1.records op = none)
    (effect : reply ≠ .refused →
      (s.1.perform c.policy op (action cmd)).1 = .recorded (result reply))
    (held : match cmd, reply with
      | .claim i .., .assigned b => if i = id then b = a else s.1.authorized id ⟨a.epoch, a.worker⟩
      | .settle i .., .settled | .abandon i .., .abandoned =>
        i ≠ id ∧ s.1.authorized id ⟨a.epoch, a.worker⟩
      | _, _ => s.1.authorized id ⟨a.epoch, a.worker⟩) :
    (advance c s (.command op cmd reply)).1.authorized id ⟨a.epoch, a.worker⟩ := by
  by_cases refused : reply = .refused
  · subst reply
    cases cmd <;> exact held
  have matched := effect refused
  simp only [advance, ite_eq_right refused, State.perform, fresh, State.attempt] at matched ⊢
  cases cmd with
  | claim i epoch worker =>
    simp only [action] at matched ⊢
    split at matched
    · rename_i ob found
      split at matched
      · rename_i same
        cases reply <;> simp [result] at matched
        simp only at held
        simp only [same, ↓reduceIte, State.replacement, State.authorized]
        split at held
        · subst i
          subst a
          simp [Obligation.holds, matched.1, matched.2]
        · rename_i ne
          rwa [Function.update_of_ne (Ne.symm ne)]
      · cases reply <;> simp_all [result]
    · cases reply <;> simp_all [result]
  | settle i b covered evidence next =>
    simp only [action] at matched ⊢
    split at matched
    · rename_i ob found
      split at matched
      · rename_i accepted
        cases reply <;> simp [result] at matched
        obtain ⟨ne, old, live, current⟩ := held
        have absent : children next id = none := by
          cases h : children next id with
          | none => rfl
          | some scope => exact absurd ((accepted.2.2.2.1 id scope h).2.1.symm.trans live) (by simp)
        exact ⟨old, by simp [accepted, State.delegated, State.delegatingFrontier, absent,
          Ne.symm ne, live], current⟩
      · cases reply <;> simp_all [result]
    · cases reply <;> simp_all [result]
  | abandon i b =>
    simp only [action] at matched ⊢
    split at matched
    · rename_i ob found
      split at matched
      · rename_i accepted
        cases reply <;> simp [result] at matched
        obtain ⟨ne, old, live, current⟩ := held
        exact ⟨old, by simp [accepted, State.abandoned, Ne.symm ne, live], current⟩
      · cases reply <;> simp_all [result]
    · cases reply <;> simp_all [result]

/-- The report comparison needs authenticated evidence, name membership and
the first citation in addition to a fresh address and current assignment. -/
public theorem report_effect {r first : Ledger.Report}
    (fresh : s.2.receipts (cite r).address = none)
    (current : s.1.authorized r.shard ⟨r.assignment.epoch, r.assignment.worker⟩)
    (parent : r.parent = c.parent)
    (input : c.boundInput (cite r))
    (member : ∃ ob, s.1.frontier r.shard = some ob ∧ r.name ∈ c.policy.denote ob.scope)
    (canonical : match s.2.canonical (cite r).logicalKey with
      | none => r = first
      | some known => known = cite first ∧ known.fact = r.fact) :
    (c.perform s r).1 = .accepted (cite first) := by
  classical
  have allowed : ShardReportAuthority.Authorized s.1 c.policy.denote c.parent c.boundInput (cite r) :=
    ⟨parent, input, current, member⟩
  have same : (cite r).parent = c.parent := parent
  simp only [ReportRefinement.Contract.perform, ShardReportAuthority.admit, same, ↓reduceIte,
    decide_eq_true allowed]
  split at canonical
  · subst first
    exact (s.2.admit_first (cite r) fresh ‹_›).1
  · obtain ⟨rfl, agrees⟩ := canonical
    exact (s.2.admit_compatible (cite r) (cite first) fresh ‹_› agrees).1

/-- Restoring a prefix cannot install a record for a command ID that
does not occur there, even if another operation was refused. -/
public theorem command_unused_from (empty : ∀ id, base.records id = none) {op : String}
    (absent : ∀ cmd reply, Ledger.Committed.command op cmd reply ∉ log) :
    (restoreFrom c base log).1.records op = none := by
  induction log using List.reverseRecOn with
  | nil => exact empty op
  | append_singleton xs row ih =>
    have prior := ih (fun cmd reply mem => absent cmd reply (List.mem_append_left _ mem))
    rw [snoc_from]
    cases row with
    | report => exact prior
    | command id cmd reply =>
      have ne : op ≠ id := by rintro rfl; exact absent cmd reply (by simp)
      simp only [advance]
      split
      · simpa only [refused, Function.update_of_ne ne]
      · unfold State.perform
        split
        · exact prior
        · rename_i absent
          simp [Hydra.Semantics.WithReceipts.replayOrRun, absent,
            Hydra.Semantics.WithReceipts.updateKey, ne, prior]

/-- Restoring a prefix can only install receipts at the submitted
producer's address, independently of the returned canonical citation. -/
public theorem report_unused_from {r : Ledger.Report}
    (absent : ∀ submitted first, Ledger.Committed.report submitted first ∈ log →
      (cite r).address ≠ (cite submitted).address) :
    (restoreFrom c base log).2.receipts (cite r).address = none := by
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs row ih =>
    have prior := ih (fun submitted first mem => absent submitted first (List.mem_append_left _ mem))
    rw [snoc_from]
    cases row with
    | command => simp only [advance]; split <;> exact prior
    | report submitted first =>
      have ne := absent submitted first (by simp)
      simp only [advance, ReportRefinement.Contract.perform, ShardReportAuthority.admit]
      split
      · unfold ShardReportIdentity.State.admit
        split <;> split <;> try exact prior
        split
        · split <;> simp [ne, prior]
        · simp [ne, prior]
      · exact prior

/-- Restoring a prefix cannot install a record for a command ID that
does not occur there, even if another operation was refused. -/
public theorem command_unused {op : String}
    (absent : ∀ cmd reply, Ledger.Committed.command op cmd reply ∉ log) :
    (restore c log).1.records op = none := by
  exact command_unused_from (base := (initial c).1) (fun _ => rfl) absent

/-- Restoring a prefix can only install receipts at the submitted
producer's address, independently of the returned canonical citation. -/
public theorem report_unused {r : Ledger.Report}
    (absent : ∀ submitted first, Ledger.Committed.report submitted first ∈ log →
      (cite r).address ≠ (cite submitted).address) :
    (restore c log).2.receipts (cite r).address = none := by
  exact report_unused_from (base := (initial c).1) absent

/-- Every entry for an operation recovers its submitted response in the
later state. This includes failed partition checks. The concrete provider
also retains the normalized successor array for exact retry comparison. -/
public theorem CheckedFrom.command (checked : CheckedFrom c base log)
    {op : String} {cmd : Ledger.Command} {reply : Ledger.Receipt}
    (present : .command op cmd reply ∈ log) :
    (restoreFrom c base log).1.records op = some ⟨action cmd, result reply⟩ ∧
    (restoreFrom c base log).1.perform c.policy op (action cmd) =
      (.recorded (result reply), (restoreFrom c base log).1) := by
  obtain ⟨front, tail, place⟩ := List.append_of_mem present
  have part : front ++ [Ledger.Committed.command op cmd reply] <+: log :=
    ⟨tail, by simp [place]⟩
  suffices (restoreFrom c base log).1.records op = some ⟨action cmd, result reply⟩ from
    ⟨this, State.perform_replay _ _ _ _ _ this⟩
  apply (checked.recovery part).1.saved
  rw [snoc_from]
  obtain ⟨fresh, agrees⟩ := checked.atCut _ _ _ place
  simp only [advance]
  split
  · rename_i no
    subst reply
    simp [refused, result]
  · rename_i yes
    obtain ⟨r, got, kept⟩ := (restoreFrom c base front).1.perform_remembers c.policy op (action cmd) fresh
    cases got.symm.trans (agrees yes).2.2
    exact kept

/-- Dynamic root specialization of the command retry law. -/
public theorem Checked.command (checked : Checked pin c log) (bound : Bound policy pin c)
    {op : String} {cmd : Ledger.Command} {reply : Ledger.Receipt}
    (present : .command op cmd reply ∈ log) :
    (restore c log).1.records op = some ⟨action cmd, result reply⟩ ∧
    (restore c log).1.perform c.policy op (action cmd) =
      (.recorded (result reply), (restore c log).1) :=
  (checked.fromRoot bound).command present

/-- Each physical report was authorized at submission. Exact retries of
the submission and its first citation both recover the same answer, even
after the producer loses the assignment. -/
public theorem CheckedFrom.report (checked : CheckedFrom c base log)
    {submitted canonical : Ledger.Report} {tail : List Row}
    (place : log = prior ++ .report submitted canonical :: tail) :
    (submitted.shard, submitted.assignment.worker) ∈ c.roster ∧
    ShardReportAuthority.Authorized (restoreFrom c base prior).1 c.policy.denote c.parent c.boundInput (cite submitted) ∧
    (restoreFrom c base log).2.canonical (cite submitted).logicalKey = some (cite canonical) ∧
    (restoreFrom c base log).2.receipts (cite submitted).address = some ⟨cite submitted, cite canonical⟩ ∧
    (restoreFrom c base log).2.receipts (cite canonical).address = some ⟨cite canonical, cite canonical⟩ ∧
    c.perform (restoreFrom c base log) submitted = (.accepted (cite canonical), restoreFrom c base log) ∧
    c.perform (restoreFrom c base log) canonical = (.accepted (cite canonical), restoreFrom c base log) := by
  have earlier := (checked.earlier (show prior <+: log from ⟨_, place.symm⟩)).full
  obtain ⟨fresh, accepted⟩ := checked.atCut _ _ _ place
  have member := (earlier.valid.producer (s := restoreFrom c base prior) submitted _ fresh accepted).1
  have authorized := ShardReportAuthority.fresh_accepted_authorized (restoreFrom c base prior).1 c.policy.denote
    c.parent c.boundInput (restoreFrom c base prior).2 (cite submitted) (cite canonical) fresh accepted
  have valid := ShardReportIdentity.State.valid_of_steps earlier.reports ShardReportIdentity.State.valid_empty
  have part : prior ++ [Ledger.Committed.report submitted canonical] <+: log :=
    ⟨tail, by simp [place]⟩
  have more := (checked.recovery part).1.reports
  have parent := authorized.1
  rw [snoc_from] at more
  simp only [advance, ReportRefinement.Contract.perform, ShardReportAuthority.admit, parent,
    ↓reduceIte] at more accepted
  obtain ⟨sameKey, _, known, physical, original⟩ := (restoreFrom c base prior).2.accepted_cites _ _ _ valid accepted
  have kept := ShardReportIdentity.State.extends_of_steps more
  have receipt := kept.2 _ _ physical
  have first := kept.2 _ _ original
  have sameParent : (cite canonical).parent = c.parent := (congrArg Prod.fst sameKey).trans parent
  have replay := ShardReportAuthority.replay_receipt (restoreFrom c base log).1 c.policy.denote c.parent
    c.boundInput (restoreFrom c base log).2
  refine ⟨member, authorized, kept.1 _ _ known, receipt, first, ?_, ?_⟩
  · simp [ReportRefinement.Contract.perform, replay _ _ parent receipt]
  · simp [ReportRefinement.Contract.perform, replay _ _ sameParent first]

/-- A committed physical publication came from the named roster and
passed the scope and input checks at the instant of its effect. A later
retry recovers the old citation without renewing the worker assignment. -/
public theorem Checked.report (checked : Checked pin c log) (bound : Bound policy pin c)
    {submitted canonical : Ledger.Report} {tail : List Row}
    (place : log = prior ++ .report submitted canonical :: tail) :
    (submitted.shard, submitted.assignment.worker) ∈ pin.members ∧
    ShardReportAuthority.Authorized (restore c prior).1 c.policy.denote c.parent c.boundInput (cite submitted) ∧
    (restore c log).2.canonical (cite submitted).logicalKey = some (cite canonical) ∧
    (restore c log).2.receipts (cite submitted).address = some ⟨cite submitted, cite canonical⟩ ∧
    (restore c log).2.receipts (cite canonical).address = some ⟨cite canonical, cite canonical⟩ ∧
    c.perform (restore c log) submitted = (.accepted (cite canonical), restore c log) := by
  obtain ⟨member, auth, known, physical, first, replay, _⟩ := (checked.fromRoot bound).report place
  exact ⟨bound.workers.symm ▸ member, auth, known, physical, first, replay⟩

/-- At the settlement cut, the current assignment's certificate accounts
for its exact scope with the uncovered successors. Every one of those
successors is installed waiting and the original obligation is retired. -/
public theorem Checked.settled (checked : Checked pin c log)
    {op i covered evidence : String} {a : Ledger.Assignment} {rows : Array Ledger.Obligation}
    {tail : List Row}
    (place : log = prior ++ .command op (.settle i a covered evidence rows) .settled :: tail) :
    let before := (restore c prior).1
    let after := (restore c (prior ++ [.command op (.settle i a covered evidence rows) .settled])).1
    (∃ old, before.frontier i = some old ∧ old.holds ⟨a.epoch, a.worker⟩ ∧
      c.policy.certifies i ⟨a.epoch, a.worker⟩ old.scope covered evidence ∧
      c.policy.denote covered ∪ (children rows).names c.policy.denote = c.policy.denote old.scope) ∧
    Partition c covered (children rows) ∧ after.frontier i = none ∧
    ∀ child ∈ rows, after.frontier child.id = some (.waiting child.scope) := by
  obtain ⟨fresh, _, confirm⟩ := checked _ _ _ place
  obtain ⟨⟨distinct, separate⟩, ok⟩ := confirm (by decide)
  have installed := State.settle_installs (restore c prior).1 c.policy op i ⟨a.epoch, a.worker⟩
    covered evidence (children rows) fresh ok
  obtain ⟨old, found, holds, cert, _, union⟩ := State.settle_justified (restore c prior).1 c.policy
    op i ⟨a.epoch, a.worker⟩ covered evidence (children rows) fresh ok
  rw [snoc]
  refine ⟨⟨old, found, holds, cert, union⟩, separate, installed.2.1, ?_⟩
  intro child member
  have hit := (children_exact distinct child.id child.scope).mpr (Array.mem_toList_iff.mpr member)
  have other := State.settled_successor_was_fresh (restore c prior).1 c.policy op i
    ⟨a.epoch, a.worker⟩ covered evidence (children rows) fresh ok child.id child.scope hit
  have update := installed.2.2.2 child.id other.1
  rw [hit] at update
  exact update

end Hydra.Controller.ShardAuthority.Delegation.Joint
