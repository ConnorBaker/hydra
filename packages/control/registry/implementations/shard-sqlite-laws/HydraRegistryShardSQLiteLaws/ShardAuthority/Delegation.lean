module

public import HydraRegistryShardSQLiteLaws.ShardAuthority.ReportRefinement
public import HydraEvaluation.IetsGeometry
public import HydraEvaluationShards.ShardAuthority.Registry
public import HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryShardSQLiteLaws.ShardAuthority.ReportRefinement
import all HydraEvaluationLaws.Execution.ShardAuthority
import all HydraEvaluationLaws.Execution.ShardReportAuthority
import all HydraEvaluationLaws.Execution.ShardReportIdentity
import all HydraRegistryLaws.Execution.RealizationRegistration

namespace Hydra.Evaluation.ShardReportIdentity

open Hydra.Realization.Registration (Intent)

/-- Construct a realization intent using the canonical citation. All selected
names for one job are attributed to this same positive report. -/
public def Report.intent {Parent Name Producer Fact Selection : Type*}
    (canonical : Report Parent Name Producer Fact) (selection : Selection) :
    Intent Parent Name Selection (Report Parent Name Producer Fact) :=
  ⟨⟨canonical.parent, canonical.name, selection⟩, canonical.ordinal, canonical⟩

/-- A compatible replacement reuses the original realization key by submitting
the canonical evidence to the existing registration interface. Passing the
replacement's physical citation as the selected intent would conflict. -/
public theorem State.compatible_reuses_registration {Parent Name Producer Fact Selection : Type*}
    [DecidableEq Parent] [DecidableEq Name] [DecidableEq Producer] [DecidableEq Fact] [DecidableEq Selection]
    (state : State Parent Name Producer Fact)
    (registry : Hydra.Realization.Registration.State Parent Name Selection (Report Parent Name Producer Fact))
    (upper : Nat) (report canonical : Report Parent Name Producer Fact) (selection : Selection)
    (key : Hydra.Completion.Key)
    (fresh : state.receipts report.address = none)
    (known : state.canonical report.logicalKey = some canonical)
    (agrees : canonical.fact = report.fact)
    (valid : state.Valid)
    (different : canonical ≠ report)
    (registered : registry.bindings (canonical.intent selection).origin =
      some ⟨canonical.ordinal, canonical, key⟩) :
    (state.admit report true).1 = .accepted canonical ∧
      registry.ensure upper (canonical.intent selection) = (.registered key, registry) ∧
      registry.ensure upper (report.intent selection) = (.conflict, registry) := by
  refine ⟨(state.admit_compatible report canonical fresh known agrees).1,
    registry.ensure_replay upper (canonical.intent selection) key registered, ?_⟩
  have sameOrigin := Prod.mk.inj (valid.1 _ _ known).1
  have sameIntentOrigin : (canonical.intent selection).origin = (report.intent selection).origin := by
    simp [Report.intent, sameOrigin.1, sameOrigin.2]
  exact registry.ensure_conflict upper (report.intent selection) ⟨canonical.ordinal, canonical, key⟩
    (sameIntentOrigin ▸ registered) (fun same => different same.2)

end Hydra.Evaluation.ShardReportIdentity

namespace Hydra.Controller.ShardAuthority.Delegation

open Hydra.Evaluation
open Hydra.Evaluation.ShardAuthority
open ReportRefinement (Contract Citation Frontier History cite)
open Hydra.Evaluator.ShardPlanner (Geometry)

local notation "StatePair" => ReportRefinement.Ledger
local notation "Action" => Command String String String String
local notation "Row" => Obligation String String

/-- A fixed parent interpretation, with the eligible pairs of obligation
and producer journal supplied by the authority. Repeating a pair never
licenses an additional assignment. -/
public structure Config extends Contract where
  /-- The eligible obligation and worker identities for this parent. -/
  roster : List (String × String)

variable {c : Config} {f g : Frontier}

/-- The underlying settlement test checks a union. Requiring a partition
additionally excludes two siblings delegating the same name and excludes
delegation of a name just certified. -/
@[expose] public def Partition (c : Config) (covered : String)
    (next : Successors String String) : Prop :=
  ∀ i a, next i = some a → ∀ name ∈ c.policy.denote a,
    name ∉ c.policy.denote covered ∧
      ∀ j b, next j = some b → name ∈ c.policy.denote b → i = j

/-- The finite checker supplies both the disjointness guard and the
coverage equation. The adapter relates submitted rows to the successor
map and interprets its own name and scope encoding. -/
public theorem checked_partition {Name : Type} [DecidableEq Name] (names : String → List Name)
    (key : List String → Name) {original : Ledger.Obligation} {covered : String}
    {children : Array Ledger.Obligation} {next : Successors String String}
    (meaning : ∀ scope path, path ∈ c.policy.denote scope ↔ key path ∈ names scope)
    (rows : ∀ i a, next i = some a ↔ (⟨i, a⟩ : Ledger.Obligation) ∈ children.toList)
    (checked : Ledger.partitionsNames names original covered children = true) :
    Partition c covered next ∧
      c.policy.denote covered ∪ next.names c.policy.denote = c.policy.denote original.scope := by
  unfold Ledger.partitionsNames at checked
  obtain ⟨distinct, same⟩ := of_decide_eq_true checked
  obtain ⟨_, unique, separate⟩ := List.nodup_append.mp distinct
  have disjoint := (List.nodup_flatMap.mp unique).2
  refine ⟨fun i a found path mem => ⟨fun also => separate _ ((meaning covered path).mp also) _
    (List.mem_flatMap.mpr ⟨_, (rows i a).mp found, (meaning a path).mp mem⟩) rfl,
    fun j b hit other => by
      by_contra different
      have ne : (⟨i, a⟩ : Ledger.Obligation) ≠ ⟨j, b⟩ := fun eq => different (congrArg Ledger.Obligation.id eq)
      exact disjoint.forall ((rows i a).mp found) ((rows j b).mp hit) ne
        ((meaning a path).mp mem) ((meaning b path).mp other)⟩, ?_⟩
  ext path
  rw [meaning, ← same.mem_iff, List.mem_append, List.mem_flatMap, Set.mem_union, meaning]
  exact or_congr_right ⟨fun ⟨i, a, found, mem⟩ => ⟨_, (rows i a).mp found, (meaning a path).mp mem⟩,
    fun ⟨⟨i, a⟩, found, mem⟩ => ⟨i, a, (rows i a).mpr found, (meaning a path).mpr mem⟩⟩

/-- It suffices that successor scopes route by the configured Iets geometry
and that each named successor belongs to the uncertified remainder. -/
public theorem by_owner {covered : String} {next : Successors String String}
    (geometry : Geometry) (key : Fin geometry.count → String)
    (routes : ∀ i a, next i = some a → ∀ name ∈ c.policy.denote a,
      name ∉ c.policy.denote covered ∧ key (geometry.owner name) = i) :
    Partition c covered next := by
  intro i a left name inside
  obtain ⟨outside, atLeft⟩ := routes i a left name inside
  exact ⟨outside, fun j b right member => atLeft.symm.trans (routes j b right name member).2⟩

/-- The authority checks the configured worker and partition. The child
does not choose the roster or interpret its own certificate. -/
@[expose] public def Allowed (c : Config) : Action → Prop
  | .claim i _ w => (i, w) ∈ c.roster
  | .settle _ _ covered _ next => Partition c covered next
  | .abandon .. => True

/-- All current assignments are from the finite roster. No path has two
live obligations and retired identifiers remain allocated. -/
public structure Valid (c : Config) (f : Frontier) : Prop where
  /-- Only finitely many obligation identifiers have been allocated. -/
  finite : f.used.Finite
  /-- Each live identifier belongs to the allocation history. -/
  used : ∀ i r, f.frontier i = some r → i ∈ f.used
  /-- An assigned worker is authorized for that obligation. -/
  eligible : ∀ i r, f.frontier i = some r → ∀ w, r.worker = some w → (i, w) ∈ c.roster
  /-- Distinct outstanding obligations cannot share a name. -/
  unique : ∀ i r, f.frontier i = some r → ∀ j s, f.frontier j = some s →
    ∀ name ∈ c.policy.denote r.scope, name ∈ c.policy.denote s.scope → i = j

/-- At any later checkpoint an old identifier is retired or still denotes
the same obligation at an equal or higher epoch. -/
public structure Later (f g : Frontier) : Prop where
  /-- The later state remembers even retired identifiers. -/
  retained : f.used ⊆ g.used
  /-- An old identifier still live has the original scope and no earlier epoch. -/
  active : ∀ i ∈ f.used, ∀ r, g.frontier i = some r →
    ∃ old, f.frontier i = some old ∧ old.scope = r.scope ∧ old.epoch ≤ r.epoch

private theorem unchanged (v : Valid c f) : Valid c f ∧ Later f f :=
  ⟨v, fun _ h => h, fun _ _ r h => ⟨r, h, rfl, Nat.le_refl _⟩⟩

private theorem installed {i w : String} {r : Row} (v : Valid c f)
    (found : f.frontier i = some r) (ok : (i, w) ∈ c.roster) :
    Valid c (f.replacement i r w) ∧ Later f (f.replacement i r w) := by
  have row {j : String} {s : Row} (h : (f.replacement i r w).frontier j = some s) :
      ∃ old, f.frontier j = some old ∧ old.scope = s.scope ∧ old.epoch ≤ s.epoch ∧
        (s.worker = old.worker ∨ (j = i ∧ s.worker = some w)) := by
    by_cases eq : j = i
    · subst j; simp only [State.replacement, Function.update_self, Option.some.injEq] at h; subst s
      exact ⟨r, found, rfl, Nat.le_succ _, .inr ⟨rfl, rfl⟩⟩
    · simp only [State.replacement, Function.update_of_ne eq] at h; exact ⟨s, h, rfl, le_rfl, .inl rfl⟩
  refine ⟨⟨v.finite, fun j s h => (row h).elim fun old m => v.used j old m.1,
    fun j s h worker known => ?_, fun j s h k t hit name mem other => ?_⟩, fun _ h => h,
    fun j _ s h => let ⟨old, hit, same, epoch, _⟩ := row h; ⟨old, hit, same, epoch⟩⟩
  · obtain ⟨old, hit, _, _, same | ⟨rfl, new⟩⟩ := row h
    · exact v.eligible j old hit worker (same.symm.trans known)
    · cases known.symm.trans new; exact ok
  · obtain ⟨a, left, sa, _⟩ := row h; obtain ⟨b, right, sb, _⟩ := row hit
    exact v.unique j a left k b right name (sa.symm ▸ mem) (sb.symm ▸ other)

private theorem removed (v : Valid c f) (i : String) (r : Row) :
    Valid c (f.abandoned i r) ∧ Later f (f.abandoned i r) := by
  have prior {j : String} {s : Row} (h : (f.abandoned i r).frontier j = some s) : f.frontier j = some s := by
    by_cases eq : j = i <;> simp_all [State.abandoned]
  exact ⟨⟨v.finite, fun j s h => v.used j s (prior h), fun j s h => v.eligible j s (prior h),
    fun j s h k t hit => v.unique j s (prior h) k t (prior hit)⟩,
    fun _ h => h, fun _ _ s h => ⟨s, prior h, rfl, le_rfl⟩⟩

private theorem delegated {i covered evidence : String} {r : Row} {a : Assignment String}
    {next : Successors String String} (v : Valid c f)
    (found : f.frontier i = some r) (part : Partition c covered next)
    (allowed : f.canDelegate c.policy i r a covered evidence next) :
    Valid c (f.delegated c.policy i covered next) ∧ Later f (f.delegated c.policy i covered next) := by
  obtain ⟨_, _, finite, fresh, union⟩ := allowed
  have row {j : String} {s : Row}
      (h : (f.delegated c.policy i covered next).frontier j = some s) :
      (j ≠ i ∧ f.frontier j = some s) ∨ (next j = some s.scope ∧ s.worker = none) := by
    simp only [State.delegated, State.delegatingFrontier] at h
    split at h
    · cases h; exact .inr ⟨‹_›, rfl⟩
    · split at h <;> [cases h; exact .inl ⟨‹_›, h⟩]
  have inside {j scope name} (new : next j = some scope) (mem : name ∈ c.policy.denote scope) :
      name ∈ c.policy.denote r.scope := union ▸ .inr ⟨j, scope, new, mem⟩
  refine ⟨⟨v.finite.union finite, ?_, ?_, ?_⟩, fun _ h => .inl h, ?_⟩
  · intro j s h; rcases row h with ⟨_, hit⟩ | ⟨new, _⟩ <;> [exact .inl (v.used j s hit); exact .inr ⟨_, new⟩]
  · intro j s h w known; rcases row h with ⟨_, hit⟩ | ⟨_, waiting⟩
    · exact v.eligible j s hit w known
    · cases waiting.symm.trans known
  · intro j s h k t hit name left right
    rcases row h with ⟨old, prior⟩ | ⟨new, _⟩ <;> rcases row hit with ⟨old', prior'⟩ | ⟨new', _⟩
    · exact v.unique j s prior k t prior' name left right
    · exact (old (v.unique j s prior i r found name left (inside new' right))).elim
    · exact (old' (v.unique k t prior' i r found name right (inside new left))).elim
    · exact (part j _ new name left).2 k _ new' right
  · intro j used s h; rcases row h with ⟨_, hit⟩ | ⟨new, _⟩
    · exact ⟨s, hit, rfl, le_rfl⟩
    · exact ((fresh j _ new).2.2 used).elim

private theorem with_records (h : Valid c g ∧ Later f g)
    (records : String → Option (Record String String String String)) :
    Valid c { g with records } ∧ Later f { g with records } :=
  ⟨⟨h.1.finite, h.1.used, h.1.eligible, h.1.unique⟩, h.2.retained, h.2.active⟩

private theorem valid_action {cmd : Action} (v : Valid c f) (op : String)
    (ok : Allowed c cmd) :
    let g := (f.perform c.policy op cmd).2
    Valid c g ∧ Later f g := by
  classical
  unfold State.perform
  split
  · exact unchanged v
  apply with_records
  cases cmd <;> simp only [State.attempt] <;> split <;> first | exact unchanged v | split <;> first
    | exact unchanged v
    | exact installed v ‹_› ok
    | exact removed v _ _
    | exact delegated v ‹_› ok ‹_›

/-- One effect in the parent authority order. Report guards use the
frontier at this effect, independently of when the journal was read. -/
public inductive Event (c : Config) where
  /-- A roster and partition checked frontier command. -/
  | command (operation : String) (cmd : Action) (allowed : Allowed c cmd)
  /-- A report evaluated against the current frontier. -/
  | report (submitted : Ledger.Report)

/-- The two kinds of operation share a single checkpoint boundary. -/
@[expose] public noncomputable def applyEvent (s : StatePair) : Event c → StatePair
  | .command op cmd _ => ((s.1.perform c.policy op cmd).2, s.2)
  | .report r => (c.perform s r).2

/-- A newly registered parent begins with one waiting obligation. -/
@[expose] public def initial (c : Config) : StatePair :=
  (State.initial c.parent.root.id c.parent.root.scope, ShardReportIdentity.State.empty)

/-- Interpret the serialized history under exactly this parent's policy. -/
@[expose] public noncomputable def recover (c : Config) (events : List (Event c)) : StatePair :=
  events.foldl applyEvent (initial c)

/-- Facts retained across a checkpoint and an arbitrary suffix. -/
public structure Progress (c : Config) (s t : StatePair) : Prop where
  /-- The recovered frontier satisfies roster and scope constraints. -/
  valid : Valid c t.1
  /-- No retired identifier or superseded epoch can be revived. -/
  later : Later s.1 t.1
  /-- The union of covered, failed and outstanding names is conserved. -/
  accounted : t.1.accounted c.policy.denote = s.1.accounted c.policy.denote
  /-- The frontier receipt history extends the earlier history. -/
  saved : ∀ op record, s.1.records op = some record → t.1.records op = some record
  /-- Each intervening report effect follows the citation protocol. -/
  reports : Relation.ReflTransGen ShardReportIdentity.State.Step s.2 t.2

variable {s t u : StatePair}

private theorem Progress.trans (h : Progress c s t) (k : Progress c t u) :
    Progress c s u := by
  refine ⟨k.valid, ⟨fun _ used => k.later.retained (h.later.retained used), fun i used row now => ?_⟩,
    k.accounted.trans h.accounted, fun op r hit => k.saved op r (h.saved op r hit), h.reports.trans k.reports⟩
  obtain ⟨middle, prior, scope, stamp⟩ := k.later.active i (h.later.retained used) row now
  obtain ⟨first, hit, eq, before⟩ := h.later.active i used middle prior
  exact ⟨first, hit, eq.trans scope, before.trans stamp⟩

private theorem one (v : Valid c s.1) (e : Event c) : Progress c s (applyEvent s e) := by
  cases e with
  | command op cmd ok =>
    obtain ⟨valid, later⟩ := valid_action v op ok
    exact ⟨valid, later, s.1.perform_accounted c.policy op cmd,
      fun other => s.1.perform_preserves_record c.policy op other cmd, .refl⟩
  | report r =>
    simp only [applyEvent, Contract.perform, ShardReportAuthority.admit]
    split
    · exact ⟨v, (unchanged v).2, rfl, fun _ _ hit => hit, .single (.admit _ _ _)⟩
    · exact ⟨v, (unchanged v).2, rfl, fun _ _ hit => hit, .refl⟩

private theorem many (v : Valid c s.1) (events : List (Event c)) :
    Progress c s (events.foldl applyEvent s) := by
  induction events generalizing s with
  | nil => exact ⟨v, (unchanged v).2, rfl, fun _ _ hit => hit, .refl⟩
  | cons e _ ih => exact (one v e).trans (ih (one v e).valid)

private theorem start (c : Config) : Valid c (initial c).1 :=
  ⟨Set.finite_singleton _, by simp [initial, State.initial], by simp [initial, State.initial, Obligation.waiting],
    by simp only [initial, State.initial]; intro i a left j b right; split at left <;> split at right <;> grind⟩

/-- Replaying the suffix of a faithful joint checkpoint gives exactly the
uncut state. The suffix can include rejected and replayed commands and
reports. The recovered frontier still accounts for the entire root. -/
public theorem checkpoint (before suffix : List (Event c))
    (saved : s = recover c before) :
    let restored := suffix.foldl applyEvent s
    restored = recover c (before ++ suffix) ∧ Progress c s restored ∧
      restored.1.accounted c.policy.denote = c.policy.denote c.parent.root.scope ∧
      restored.2.Valid := by
  subst s
  have pre := many (s := initial c) (start c) before
  have post := many (s := recover c before) pre.valid suffix
  have both := pre.trans post
  refine ⟨by rw [recover, recover, List.foldl_append], post,
    both.accounted.trans (State.initial_accounted _ _ _), ?_⟩
  exact ShardReportIdentity.State.valid_of_steps both.reports ShardReportIdentity.State.valid_empty

/-- Both kinds of lost reply remain recoverable in the same later state.
Neither receipt licenses another effect. -/
public theorem Progress.retry (p : Progress c s t) (op : String)
    (cmd : Action) (reply : Receipt String) (submitted : Ledger.Report) (original : Citation)
    (saved : s.1.records op = some ⟨cmd, reply⟩)
    (parent : submitted.parent = c.parent)
    (reported : s.2.receipts (cite submitted).address = some ⟨cite submitted, original⟩) :
    t.1.perform c.policy op cmd = (.recorded reply, t.1) ∧
      c.perform t submitted = (.accepted original, t) := by
  have replay := ShardReportAuthority.replay_receipt t.1 c.policy.denote c.parent c.boundInput
    t.2 (cite submitted) original parent ((ShardReportIdentity.State.extends_of_steps p.reports).2 _ _ reported)
  exact ⟨t.1.perform_replay c.policy op cmd reply (p.saved _ _ saved), by simp [Contract.perform, replay]⟩

/-- Once replaced, an old generation never gains report or settlement
rights from later replay. A retired identifier also cannot be reused. -/
public theorem Progress.fenced (p : Progress c s t) (i : String) (a : Assignment String)
    (used : i ∈ s.1.used)
    (older : ∀ r, s.1.frontier i = some r → a.epoch < r.epoch) :
    ¬ t.1.authorized i a ∧
    (∀ op covered evidence next, t.1.records op = none →
      let result := t.1.perform c.policy op (.settle i a covered evidence next)
      result.1 = .recorded .refused ∧ result.2.frontier = t.1.frontier ∧
        result.2.covered = t.1.covered ∧ result.2.failed = t.1.failed) ∧
    ∀ r : Ledger.Report, (cite r).producer = (i, a) → t.2.receipts (cite r).address = none →
      c.perform t r = (.unauthorized, t) := by
  have stale : ¬ t.1.authorized i a := by
    rintro ⟨r, current, same, _⟩
    obtain ⟨old, prior, _, epoch⟩ := p.later.active i used r current
    exact (Nat.not_lt_of_le (epoch.trans same.le)) (older old prior)
  refine ⟨stale, fun op covered evidence next fresh =>
    t.1.stale_settlement_refused c.policy op i a covered evidence next fresh stale, ?_⟩
  intro r producer fresh
  have denied := ShardReportAuthority.refuse_fenced t.1 c.policy.denote c.parent c.boundInput t.2
    (cite r) fresh (by rw [producer]; exact stale)
  simp [Contract.perform, denied]

/-- A fresh accepted citation identifies an eligible producer. No other
obligation at this cut can authorize another report of the same name. -/
public theorem Valid.producer (v : Valid c s.1) (r : Ledger.Report) (original : Citation)
    (fresh : s.2.receipts (cite r).address = none)
    (ok : (c.perform s r).1 = .accepted original) :
    (r.shard, r.assignment.worker) ∈ c.roster ∧
      ∀ j other, s.1.frontier j = some other → r.name ∈ c.policy.denote other.scope → r.shard = j := by
  obtain ⟨_, _, ⟨row, found, _, worker⟩, scope, same, mem⟩ :=
    ShardReportAuthority.fresh_accepted_authorized s.1 c.policy.denote c.parent c.boundInput s.2
      (cite r) original fresh ok
  cases found.symm.trans same
  exact ⟨v.eligible _ _ found _ worker, fun j other hit => v.unique _ _ found j other hit _ mem⟩

/-- A replacement reporting the original fact after recovery uses the
first citation and realization key. The realization registry must also
retain that binding. Replacing the citation in the intent conflicts. -/
public theorem Progress.reuse (p : Progress c s t) (valid : s.2.Valid)
    (registry : Hydra.Realization.Registration.State Ledger.Parent (List String) String Citation)
    (upper : Nat) (r : Ledger.Report) (original : Citation) (selection : String)
    (key : Hydra.Completion.Key)
    (known : s.2.canonical (cite r).logicalKey = some original)
    (fresh : t.2.receipts (cite r).address = none)
    (approved : ShardReportAuthority.Authorized t.1 c.policy.denote c.parent c.boundInput (cite r))
    (same : original.fact = (cite r).fact) (different : original ≠ cite r)
    (registered : registry.bindings (original.intent selection).origin =
      some ⟨original.ordinal, original, key⟩) :
    (c.perform t r).1 = .accepted original ∧
      registry.ensure upper (original.intent selection) = (.registered key, registry) ∧
      registry.ensure upper ((cite r).intent selection) = (.conflict, registry) := by
  classical
  have retained := (ShardReportIdentity.State.extends_of_steps p.reports).1 _ _ known
  have well := ShardReportIdentity.State.valid_of_steps p.reports valid
  obtain ⟨accepted, rest⟩ := t.2.compatible_reuses_registration registry upper (cite r) original
    selection key fresh retained same well different registered
  exact ⟨by simpa only [Contract.perform, ShardReportAuthority.admit, ite_eq_left approved.1,
    decide_eq_true approved] using accepted, rest⟩

/-- Two distinct successors can satisfy the union equation with the same
name. A coverage-only checker would permit both to claim that path. -/
public theorem overlap (c : Config) (empty scope : String)
    (nothing : c.policy.denote empty = ∅) (nonempty : (c.policy.denote scope).Nonempty) :
    let next : Successors String String := fun i =>
      if i = "left" ∨ i = "right" then some scope else none
    next.keys.Finite ∧
      c.policy.denote empty ∪ next.names c.policy.denote = c.policy.denote scope ∧
      ¬ Partition c empty next := by
  intro next
  have left : next "left" = some scope := by simp [next]
  have right : next "right" = some scope := by simp [next]
  refine ⟨(List.finite_toSet ["left", "right"]).subset fun i ⟨_, found⟩ => ?_, ?_, fun part => ?_⟩
  · simp only [next] at found; split at found <;> simp_all
  · rw [nothing, Set.empty_union]; ext name
    exact ⟨fun ⟨_, _, found, mem⟩ => by simp only [next] at found; split at found <;> cases found; exact mem,
      fun mem => ⟨"left", scope, left, mem⟩⟩
  · obtain ⟨name, mem⟩ := nonempty
    exact (by decide : "left" ≠ "right") ((part _ _ left name mem).2 _ _ right mem)

end Hydra.Controller.ShardAuthority.Delegation
