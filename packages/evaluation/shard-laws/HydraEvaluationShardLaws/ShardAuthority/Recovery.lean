module

public import HydraAuthority.AuthorityPromotion
public import HydraEvaluationShardLaws.ShardAuthority.Delegation
import all HydraEvaluationShardLaws.ShardAuthority.Delegation
import all HydraEvaluationShardLaws.ShardAuthority.ReportRefinement
import all HydraEvaluationShards.ShardAuthority.Registry
import all HydraExecutionLaws.ShardAuthority
import all HydraExecutionLaws.ShardReportAuthority
import all HydraExecutionLaws.ShardReportIdentity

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

public noncomputable def restore (c : Config) (log : List Row) : Pair :=
  log.foldl (advance c) (initial c)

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

private theorem progress (bound : Bound policy pin c) (valid : Valid c s.1)
    {event : Row} (ok : Compared pin c s event) : Progress c s (advance c s event) := by
  cases event with
  | report report canonical => exact one valid (.report report)
  | command op cmd reply =>
    obtain ⟨fresh, member, accepted⟩ := ok
    simp only [advance]
    split
    · refine ⟨(with_records (unchanged valid) _).1, (with_records (unchanged valid) _).2, rfl, ?_, .refl⟩
      intro other record found
      have ne : other ≠ op := by rintro rfl; simp [fresh] at found
      simpa only [refused, Function.update_of_ne ne] using found
    · rename_i positive
      have allowed : Allowed c (action cmd) := by
        cases cmd with
        | claim id epoch worker => simpa [Ledger.Roster.admits, bound.workers, action, Allowed] using member
        | settle => exact (accepted positive).1.2
        | abandon => trivial
      exact one valid (.command op _ allowed)

private theorem Checked.earlier (checked : Checked pin c log) (part : prior <+: log) :
    Checked pin c prior := by
  obtain ⟨tail, rfl⟩ := part
  exact fun before event after split => checked before event (after ++ tail) (by simp [split])

private theorem Checked.full (checked : Checked pin c log) (bound : Bound policy pin c) :
    Progress c (initial c) (restore c log) := by
  induction log using List.reverseRecOn with
  | nil => exact many (s := initial c) (start c) []
  | append_singleton rest event ih =>
    have pre := ih (checked.earlier (List.prefix_append _ _))
    have last := progress bound pre.valid (checked rest event [] rfl)
    simpa only [restore, List.foldl_append, List.foldl_cons, List.foldl_nil] using pre.trans last

/-- Any earlier cut recovers its entire typed prefix. The later state
preserves old operation receipts, physical and logical citations, fences
and scope ownership, and accounts for the original root. -/
public theorem Checked.recovery (checked : Checked pin c log) (bound : Bound policy pin c)
    (part : prior <+: log) :
    Progress c (restore c prior) (restore c log) ∧
    (restore c log).1.accounted c.policy.denote = c.policy.denote c.parent.root.scope ∧
    (restore c log).2.Valid := by
  have full := checked.full bound
  refine ⟨?_, full.accounted.trans (State.initial_accounted _ _ _),
    ShardReportIdentity.State.valid_of_steps full.reports ShardReportIdentity.State.valid_empty⟩
  obtain ⟨tail, rfl⟩ := part
  induction tail using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at full ⊢
    exact many (s := restore c prior) full.valid []
  | append_singleton rest event ih =>
    rw [← List.append_assoc] at checked ⊢
    have smaller := checked.earlier (List.prefix_append _ _)
    have pre := ih smaller (smaller.full bound)
    have last := progress bound pre.valid (checked _ event [] rfl)
    simpa only [restore, List.foldl_append, List.foldl_cons, List.foldl_nil] using pre.trans last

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

private theorem snoc (c : Config) (xs : List Row) (event : Row) :
    restore c (xs ++ [event]) = advance c (restore c xs) event := by
  simp [restore, List.foldl_append]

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
public theorem command_unused {op : String}
    (absent : ∀ cmd reply, Ledger.Committed.command op cmd reply ∉ log) :
    (restore c log).1.records op = none := by
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs row ih =>
    have prior := ih (fun cmd reply mem => absent cmd reply (List.mem_append_left _ mem))
    rw [snoc]
    cases row with
    | report => exact prior
    | command id cmd reply =>
      have ne : op ≠ id := by rintro rfl; exact absent cmd reply (by simp)
      simp only [advance]
      split
      · simpa only [refused, Function.update_of_ne ne]
      · unfold State.perform
        split
        · split <;> exact prior
        · exact (Function.update_of_ne ne _ _).trans prior

/-- Restoring a prefix can only install receipts at the submitted
producer's address, independently of the returned canonical citation. -/
public theorem report_unused {r : Ledger.Report}
    (absent : ∀ submitted first, Ledger.Committed.report submitted first ∈ log →
      (cite r).address ≠ (cite submitted).address) :
    (restore c log).2.receipts (cite r).address = none := by
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs row ih =>
    have prior := ih (fun submitted first mem => absent submitted first (List.mem_append_left _ mem))
    rw [snoc]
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

/-- Every entry for an operation recovers its submitted response in the
later state. This includes failed partition checks. The concrete provider
also retains the normalized successor array for exact retry comparison. -/
public theorem Checked.command (checked : Checked pin c log) (bound : Bound policy pin c)
    {op : String} {cmd : Ledger.Command} {reply : Ledger.Receipt}
    (present : .command op cmd reply ∈ log) :
    (restore c log).1.records op = some ⟨action cmd, result reply⟩ ∧
    (restore c log).1.perform c.policy op (action cmd) =
      (.recorded (result reply), (restore c log).1) := by
  obtain ⟨front, tail, place⟩ := List.append_of_mem present
  have part : front ++ [Ledger.Committed.command op cmd reply] <+: log :=
    ⟨tail, by simp [place]⟩
  suffices (restore c log).1.records op = some ⟨action cmd, result reply⟩ from
    ⟨this, State.perform_replay _ _ _ _ _ this⟩
  apply (checked.recovery bound part).1.saved
  rw [snoc]
  obtain ⟨fresh, _, agrees⟩ := checked _ _ _ place
  simp only [advance]
  split
  · rename_i no
    subst reply
    simp [refused, result]
  · rename_i yes
    obtain ⟨r, got, kept⟩ := (restore c front).1.perform_remembers c.policy op (action cmd) fresh
    cases got.symm.trans (agrees yes).2
    exact kept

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
  have earlier := (checked.earlier (show prior <+: log from ⟨_, place.symm⟩)).full bound
  obtain ⟨fresh, accepted⟩ := checked _ _ _ place
  have member := (earlier.valid.producer (s := restore c prior) submitted _ fresh accepted).1
  have authorized := ShardReportAuthority.fresh_accepted_authorized (restore c prior).1 c.policy.denote
    c.parent c.boundInput (restore c prior).2 (cite submitted) (cite canonical) fresh accepted
  have valid := ShardReportIdentity.State.valid_of_steps earlier.reports ShardReportIdentity.State.valid_empty
  have part : prior ++ [Ledger.Committed.report submitted canonical] <+: log :=
    ⟨tail, by simp [place]⟩
  have more := (checked.recovery bound part).1.reports
  have parent := authorized.1
  rw [snoc] at more
  simp only [advance, ReportRefinement.Contract.perform, ShardReportAuthority.admit, parent,
    ↓reduceIte] at more accepted
  obtain ⟨_, _, known, physical, original⟩ := (restore c prior).2.accepted_cites _ _ _ valid accepted
  have kept := ShardReportIdentity.State.extends_of_steps more
  have receipt := kept.2 _ _ physical
  refine ⟨bound.workers.symm ▸ member, authorized, kept.1 _ _ known, receipt,
    kept.2 _ _ original, ?_⟩
  have replay := ShardReportAuthority.replay_receipt (restore c log).1 c.policy.denote c.parent
    c.boundInput (restore c log).2 (cite submitted) (cite canonical) parent receipt
  simp [ReportRefinement.Contract.perform, replay]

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
