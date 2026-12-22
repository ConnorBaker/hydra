module

public import HydraAuthority.AuthorityPromotion
public import HydraEvaluation.IetsGeometry
public import HydraEvaluationLaws.Execution.ShardReportIdentity
public import HydraEvaluationShards.ShardAuthority.Registry
public import HydraRegistryLaws.Execution.RealizationRegistration
public import HydraSessions.AuthorityCall
import all HydraEvaluationLaws.Execution.ShardAuthority
import all HydraEvaluationLaws.Execution.ShardReportIdentity
import all HydraEvaluationShards.ShardAuthority.Registry
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraSessions.AuthorityCall

/-!
# Report receipt refinement, delegation, and joint recovery

Specialize the shard receipt session to the deployed controller's report and
receipt values, establish per-parent delegation invariants, and connect a
single parent journal of typed provider receipts to joint recovery.
-/

namespace Hydra.Controller.ShardAuthority.ReportRefinement

open Cslib Hydra.Controller.ShardAuthority Hydra.Protocol Hydra.Evaluation
open Hydra.Controller.ShardAuthority.Ledger (Parent Report ReportResult)

public abbrev Citation := ShardReportIdentity.Report Parent (List String) (ShardReportAuthority.Producer String String) String
public abbrev Reply := ShardReportIdentity.Reply Parent (List String) (ShardReportAuthority.Producer String String) String
public abbrev Frontier := ShardAuthority.State String String String String String (List String)
public abbrev History := ShardReportIdentity.State Parent (List String) (ShardReportAuthority.Producer String String) String
public abbrev Ledger := Frontier × History

/-- Interpret the controller's citation, retaining its parent, scope, producer
fence, ordinal, segmented job name, and positive fact. -/
@[expose] public def cite (report : Report) : Citation :=
  ⟨report.parent, report.name, (report.shard, ⟨report.assignment.epoch, report.assignment.worker⟩), report.ordinal, report.fact⟩

/-- The controller registers selected work using the canonical citation returned
by either successful authority outcome. -/
@[expose] public def observe : ReportResult → Reply
  | .recorded canonical | .replayed canonical => .accepted (cite canonical)
  | .conflict => .conflict
  | .unauthorized => .unauthorized

/-- The policy and input of one parent admission authority. -/
public structure Contract where
  /-- The immutable parent and its input context. -/
  parent : Parent
  /-- Interpret the obligations and evidence used by the parent authority. -/
  policy : ShardAuthority.Policy String String String String (List String)
  /-- The cited row was committed by the attributed journal for this input. -/
  boundInput : Citation → Prop

/-- Interpret the parent operation at the current ledger. Completion of the
journal check is evidence for `boundInput`. The current frontier independently
determines the effect of a fresh submission. -/
@[expose] public noncomputable def Contract.perform (contract : Contract) (ledger : Ledger) (submitted : Report) : Reply × Ledger :=
  let (reply, reports) := ShardReportAuthority.admit ledger.1 contract.policy.denote contract.parent contract.boundInput ledger.2 (cite submitted)
  (reply, ledger.1, reports)

/-- Between disconnected calls, a fresh claim at the compared epoch can
replace the child while retaining the report history. -/
@[expose] public def Contract.replacement (contract : Contract) (before after : Ledger) : Prop :=
  ∃ operation scope worker obligation, before.1.records operation = none ∧ before.1.frontier scope = some obligation ∧
    after = ((before.1.perform contract.policy operation (.claim scope obligation.epoch worker)).2, before.2)

/-- Reuse the request and reply choreography and its local retry session at
the report receipt boundary. -/
public noncomputable abbrev Contract.network (contract : Contract) (submitted : Report) :=
  AuthorityCall.network contract.perform submitted contract.replacement

/-- A successfully delivered report receipt in the projected CSLib endpoints
carries the parent's result for the exact submitted citation. -/
public theorem exchange_trace (contract : Contract) (ledger : Ledger) (submitted : Report)
    (initial : AuthorityCall.Value Report Reply) :
    ∃ final, AuthorityCall.endpointLts.MTr
        (AuthorityCall.initial (fun q answer => (contract.perform ledger q).1 = answer) submitted initial)
        [.com .client .service (.request submitted : AuthorityCall.Value Report Reply),
         .com .service .client (.response submitted (contract.perform ledger submitted).1 : AuthorityCall.Value Report Reply)] final ∧
      final.store .client () = .response submitted (contract.perform ledger submitted).1 ∧ ∀ role, final.net role = .nil :=
  AuthorityCall.exchange_trace (perform := contract.perform) ledger submitted initial

/-- Hide the parent effects to recover the submitting role's well-typed
session. Every retry sends the exact original report. -/
public theorem project_trace {contract : Contract} {submitted : Report}
    {before after : AuthorityCall.World contract.perform submitted} {events}
    (trace : (contract.network submitted).MTr before events after) :
    (AuthorityCall.caller submitted (AuthorityCall.Supports contract.perform submitted)).MTr
      before.2.phase (events.filterMap id) after.2.phase := AuthorityCall.trace_projection trace

/-- The paired observations in the two sides of the cut. In both cases the
caller retries the fixed report and then observes the reported outcome. -/
public def Recovers (contract : Contract) (submitted : Report) (before after : Ledger) (result : ReportResult) : Prop :=
  ∃ events, events.filterMap id = [.call submitted, .cut submitted, .call submitted, .response submitted (observe result)] ∧
    (contract.network submitted).MTr (before, .ready) events (after, .answered (observe result))

/-- The controller can see the same submission and cut whether the report
committed or not. A replacement precedes the retry. If the first report had
committed, the retry recovers its historical citation. If it had not, the
retry cannot add a fresh predecessor receipt. The earlier journal check was
valid in both cases. Treating it as authority to write would instead accept
the stale report. -/
public theorem replacement_across_cut (contract : Contract) (ledger : Ledger) (submitted : Report)
    (operation worker : String) (freshClaim : ledger.1.records operation = none)
    (checked : ShardReportAuthority.Authorized ledger.1 contract.policy.denote contract.parent contract.boundInput (cite submitted))
    (fresh : ledger.2.receipts (cite submitted).address = none)
    (unknown : ledger.2.canonical (cite submitted).logicalKey = none) :
    let installed := (ledger.1.perform contract.policy operation (.claim submitted.shard submitted.assignment.epoch worker)).2
    let committed := (ledger.2.admit (cite submitted) true).2
    let replaced : Ledger := (installed, ledger.2); let recovered : Ledger := (installed, committed)
    contract.perform replaced submitted = (.unauthorized, replaced) ∧
      contract.perform recovered submitted = (observe (.replayed submitted), recovered) ∧
      (replaced.2.admit (cite submitted) true).1 = .accepted (cite submitted) ∧
      Recovers contract submitted ledger replaced .unauthorized ∧ Recovers contract submitted ledger recovered (.replayed submitted) := by
  dsimp only; obtain ⟨obligation, found, active⟩ := checked.2.2.1; have current : obligation.epoch = submitted.assignment.epoch := active.1
  have first := ledger.2.admit_first (cite submitted) fresh unknown
  let installed := (ledger.1.perform contract.policy operation (.claim submitted.shard submitted.assignment.epoch worker)).2
  let committed := (ledger.2.admit (cite submitted) true).2
  have recorded : contract.perform ledger submitted = (.accepted (cite submitted), (ledger.1, committed)) := by
    classical
    have eq : ledger.2.admit (cite submitted) true = (.accepted (cite submitted), committed) := Prod.ext first.1 rfl
    simp [Contract.perform, ShardReportAuthority.admit, checked.1, decide_eq_true checked, eq]
  have fenced : contract.perform (installed, ledger.2) submitted = (.unauthorized, (installed, ledger.2)) := by
    simp [Contract.perform, installed, ShardReportAuthority.claim_fences_reports ledger.1 contract.policy operation submitted.shard
      submitted.assignment.epoch worker freshClaim obligation found current contract.parent contract.boundInput ledger.2 (cite submitted) fresh rfl (Nat.le_refl _)]
  have replayed : contract.perform (installed, committed) submitted = (observe (.replayed submitted), (installed, committed)) := by
    simp [Contract.perform, observe, ShardReportAuthority.replay_receipt installed contract.policy.denote contract.parent contract.boundInput committed (cite submitted) (cite submitted) checked.1 first.2.2]
  have rep : ∀ h, contract.replacement (ledger.1, h) (installed, h) := fun _ => ⟨operation, submitted.shard, worker, obligation, freshClaim, found, by simp [installed, current]⟩
  open AuthorityCall.Step in
  exact ⟨fenced, replayed, first.1, ⟨[some (.call submitted), some (.cut submitted), none, some (.call submitted), none, some (.response submitted .unauthorized)], rfl,
    .stepL (send ledger) (.stepL (cutBefore ledger) (.stepL (disconnected (rep ledger.2)) (.stepL (retry _) (.stepL (apply fenced) (.stepL (deliver _ (.unauthorized : Reply) ⟨_, _, fenced⟩) .refl)))))⟩,
    AuthorityCall.recovered_reply_trace ledger (ledger.1, committed) (installed, committed) _ _ recorded (rep committed) replayed⟩

end Hydra.Controller.ShardAuthority.ReportRefinement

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
    (state : State Parent Name Producer Fact) (registry : Hydra.Realization.Registration.State Parent Name Selection (Report Parent Name Producer Fact))
    (upper : Nat) (report canonical : Report Parent Name Producer Fact) (selection : Selection) (key : Hydra.Completion.Key)
    (fresh : state.receipts report.address = none) (known : state.canonical report.logicalKey = some canonical)
    (agrees : canonical.fact = report.fact) (valid : state.Valid) (different : canonical ≠ report)
    (registered : registry.bindings (canonical.intent selection).origin = some ⟨canonical.ordinal, canonical, key⟩) :
    (state.admit report true).1 = .accepted canonical ∧
      registry.ensure upper (canonical.intent selection) = (.registered key, registry) ∧
      registry.ensure upper (report.intent selection) = (.conflict, registry) := by
  have same := Prod.mk.inj (valid.1 _ _ known).1
  exact ⟨(state.admit_compatible report canonical fresh known agrees).1,
    registry.ensure_replay upper (canonical.intent selection) key registered,
    registry.ensure_conflict upper (report.intent selection) ⟨canonical.ordinal, canonical, key⟩
      (by simpa [Report.intent, same.1, same.2] using registered) (fun eq => different eq.2)⟩

end Hydra.Evaluation.ShardReportIdentity

namespace Hydra.Controller.ShardAuthority.Delegation

open Hydra.Evaluation Hydra.Evaluation.ShardAuthority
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
public theorem checked_partition {Name : Type} [DecidableEq Name] (names : String → List Name) (key : List String → Name)
    {original : Ledger.Obligation} {covered : String} {children : Array Ledger.Obligation} {next : Successors String String}
    (meaning : ∀ scope path, path ∈ c.policy.denote scope ↔ key path ∈ names scope)
    (rows : ∀ i a, next i = some a ↔ (⟨i, a⟩ : Ledger.Obligation) ∈ children.toList)
    (checked : Ledger.partitionsNames names original covered children = true) :
    Partition c covered next ∧ c.policy.denote covered ∪ next.names c.policy.denote = c.policy.denote original.scope := by
  obtain ⟨distinct, same⟩ := of_decide_eq_true (by unfold Ledger.partitionsNames at checked; exact checked)
  obtain ⟨_, unique, separate⟩ := List.nodup_append.mp distinct
  refine ⟨fun i a found path mem => ⟨fun also => separate _ ((meaning covered path).mp also) _ (List.mem_flatMap.mpr ⟨_, (rows i a).mp found, (meaning a path).mp mem⟩) rfl,
    fun j b hit other => by_contra fun ne => (List.nodup_flatMap.mp unique).2.forall ((rows i a).mp found) ((rows j b).mp hit)
      (fun eq => ne (congrArg Ledger.Obligation.id eq)) ((meaning a path).mp mem) ((meaning b path).mp other)⟩, ?_⟩
  ext path; rw [meaning, ← same.mem_iff, List.mem_append, List.mem_flatMap, Set.mem_union, meaning]
  exact or_congr_right ⟨fun ⟨i, a, found, mem⟩ => ⟨_, (rows i a).mp found, (meaning a path).mp mem⟩,
    fun ⟨⟨i, a⟩, found, mem⟩ => ⟨i, a, (rows i a).mpr found, (meaning a path).mpr mem⟩⟩

/-- It suffices that successor scopes route by the configured Iets geometry
and that each named successor belongs to the uncertified remainder. -/
public theorem by_owner {covered : String} {next : Successors String String} (geometry : Geometry) (key : Fin geometry.count → String)
    (routes : ∀ i a, next i = some a → ∀ name ∈ c.policy.denote a, name ∉ c.policy.denote covered ∧ key (geometry.owner name) = i) :
    Partition c covered next := by
  intro i a left name inside; obtain ⟨outside, atLeft⟩ := routes i a left name inside
  exact ⟨outside, fun j b right mem => atLeft.symm.trans (routes j b right _ mem).2⟩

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
  unique : ∀ i r, f.frontier i = some r → ∀ j s, f.frontier j = some s → ∀ name ∈ c.policy.denote r.scope, name ∈ c.policy.denote s.scope → i = j

/-- At any later checkpoint an old identifier is retired or still denotes
the same obligation at an equal or higher epoch. -/
public structure Later (f g : Frontier) : Prop where
  /-- The later state remembers even retired identifiers. -/
  retained : f.used ⊆ g.used
  /-- An old identifier still live has the original scope and no earlier epoch. -/
  active : ∀ i ∈ f.used, ∀ r, g.frontier i = some r → ∃ old, f.frontier i = some old ∧ old.scope = r.scope ∧ old.epoch ≤ r.epoch

private theorem unchanged (v : Valid c f) : Valid c f ∧ Later f f :=
  ⟨v, fun _ h => h, fun _ _ r h => ⟨r, h, rfl, Nat.le_refl _⟩⟩

private theorem installed {i w : String} {r : Row} (v : Valid c f) (found : f.frontier i = some r) (ok : (i, w) ∈ c.roster) :
    Valid c (f.replacement i r w) ∧ Later f (f.replacement i r w) := by
  have row {j s} (h : (f.replacement i r w).frontier j = some s) :
      ∃ old, f.frontier j = some old ∧ old.scope = s.scope ∧ old.epoch ≤ s.epoch ∧ (s.worker = old.worker ∨ (j = i ∧ s.worker = some w)) := by
    by_cases eq : j = i
    · subst eq; simp only [State.replacement, Function.update_self, Option.some.injEq] at h; subst h; exact ⟨r, found, rfl, Nat.le_succ _, .inr ⟨rfl, rfl⟩⟩
    · simp only [State.replacement, Function.update_of_ne eq] at h; exact ⟨s, h, rfl, le_rfl, .inl rfl⟩
  refine ⟨⟨v.finite, fun j s h => (row h).elim fun old m => v.used j old m.1, fun j s h worker known => ?_, fun j s h k t hit name mem other => ?_⟩,
    fun _ h => h, fun j _ s h => let ⟨o, hi, sm, ep, _⟩ := row h; ⟨o, hi, sm, ep⟩⟩
  · rcases row h with ⟨old, hit, _, _, same | ⟨rfl, new⟩⟩ <;> [exact v.eligible j old hit worker (same.symm.trans known); (cases known.symm.trans new; exact ok)]
  · obtain ⟨a, la, sa, _⟩ := row h; obtain ⟨b, lb, sb, _⟩ := row hit; exact v.unique j a la k b lb name (sa.symm ▸ mem) (sb.symm ▸ other)

private theorem removed (v : Valid c f) (i : String) (r : Row) : Valid c (f.abandoned i r) ∧ Later f (f.abandoned i r) := by
  have prior {j s} (h : (f.abandoned i r).frontier j = some s) : f.frontier j = some s := by by_cases eq : j = i <;> simp_all [State.abandoned]
  exact ⟨⟨v.finite, fun j s h => v.used j s (prior h), fun j s h => v.eligible j s (prior h),
    fun j s h k t hit => v.unique j s (prior h) k t (prior hit)⟩, fun _ h => h, fun _ _ s h => ⟨s, prior h, rfl, le_rfl⟩⟩

private theorem delegated {i covered evidence : String} {r : Row} {a : Assignment String} {next : Successors String String}
    (v : Valid c f) (found : f.frontier i = some r) (part : Partition c covered next) (allowed : f.canDelegate c.policy i r a covered evidence next) :
    Valid c (f.delegated c.policy i covered next) ∧ Later f (f.delegated c.policy i covered next) := by
  obtain ⟨_, _, finite, fresh, union⟩ := allowed
  have row {j s} (h : (f.delegated c.policy i covered next).frontier j = some s) :
      (j ≠ i ∧ f.frontier j = some s) ∨ (next j = some s.scope ∧ s.worker = none) := by
    simp only [State.delegated, State.delegatingFrontier] at h; split at h; · cases h; exact .inr ⟨‹_›, rfl⟩
    · split at h <;> [cases h; exact .inl ⟨‹_›, h⟩]
  have inside {j scope name} (new : next j = some scope) (mem : name ∈ c.policy.denote scope) : name ∈ c.policy.denote r.scope := union ▸ .inr ⟨j, scope, new, mem⟩
  refine ⟨⟨v.finite.union finite, fun j s h => (row h).elim (fun ⟨_, hi⟩ => .inl (v.used j s hi)) (fun ⟨_, _⟩ => .inr ⟨_, ‹_›⟩),
    fun j s h w kw => (row h).elim (fun ⟨_, hi⟩ => v.eligible j s hi w kw) (fun ⟨_, wt⟩ => by cases wt.symm.trans kw), fun j s h k t hit name left right => ?_⟩,
    fun _ h => .inl h, fun j used s h => (row h).elim (fun ⟨_, hi⟩ => ⟨s, hi, rfl, le_rfl⟩) (fun ⟨nw, _⟩ => ((fresh j _ nw).2.2 used).elim)⟩
  rcases row h with ⟨old, prior⟩ | ⟨new, _⟩ <;> rcases row hit with ⟨old', prior'⟩ | ⟨new', _⟩
  · exact v.unique j s prior k t prior' name left right
  · exact (old (v.unique j s prior i r found name left (inside new' right))).elim
  · exact (old' (v.unique k t prior' i r found name right (inside new left))).elim
  · exact (part j _ new name left).2 k _ new' right

private theorem with_records (h : Valid c g ∧ Later f g) (records : String → Option (Record String String String String)) :
    Valid c { g with records } ∧ Later f { g with records } := ⟨⟨h.1.finite, h.1.used, h.1.eligible, h.1.unique⟩, h.2.retained, h.2.active⟩

private theorem valid_action {cmd : Action} (v : Valid c f) (op : String) (ok : Allowed c cmd) : let g := (f.perform c.policy op cmd).2; Valid c g ∧ Later f g := by
  classical
  unfold State.perform; split; · exact unchanged v
  apply with_records; cases cmd <;> simp only [State.attempt] <;> split <;> first
    | exact unchanged v | (split <;> first | exact unchanged v | exact installed v ‹_› ok | exact removed v _ _ | exact delegated v ‹_› ok ‹_›)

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

private theorem Progress.trans (h : Progress c s t) (k : Progress c t u) : Progress c s u :=
  ⟨k.valid, ⟨fun _ u => k.later.retained (h.later.retained u), fun i u r n =>
    let ⟨m, p, sc, st⟩ := k.later.active i (h.later.retained u) r n
    let ⟨f, hi, eq, bf⟩ := h.later.active i u m p
    ⟨f, hi, eq.trans sc, bf.trans st⟩⟩,
    k.accounted.trans h.accounted, fun op r hit => k.saved op r (h.saved op r hit), h.reports.trans k.reports⟩

private theorem one (v : Valid c s.1) (e : Event c) : Progress c s (applyEvent s e) := by
  cases e with
  | command op cmd ok =>
    obtain ⟨valid, later⟩ := valid_action v op ok
    exact ⟨valid, later, s.1.perform_accounted c.policy op cmd, fun o => s.1.perform_preserves_record c.policy op o cmd, .refl⟩
  | report r =>
    simp only [applyEvent, Contract.perform, ShardReportAuthority.admit]
    split <;> exact ⟨v, (unchanged v).2, rfl, fun _ _ h => h, by first | exact .single (.admit _ _ _) | exact .refl⟩

private theorem many (v : Valid c s.1) (events : List (Event c)) : Progress c s (events.foldl applyEvent s) := by
  induction events generalizing s with
  | nil => exact ⟨v, (unchanged v).2, rfl, fun _ _ h => h, .refl⟩
  | cons e _ ih => exact (one v e).trans (ih (one v e).valid)

private theorem start (c : Config) : Valid c (initial c).1 :=
  ⟨Set.finite_singleton _, by simp [initial, State.initial], by simp [initial, State.initial, Obligation.waiting],
    by simp only [initial, State.initial]; intro _ _ l _ _ r; split at l <;> split at r <;> grind⟩

/-- Replaying the suffix of a faithful joint checkpoint gives exactly the
uncut state. The suffix can include rejected and replayed commands and
reports. The recovered frontier still accounts for the entire root. -/
public theorem checkpoint (before suffix : List (Event c)) (saved : s = recover c before) :
    let restored := suffix.foldl applyEvent s
    restored = recover c (before ++ suffix) ∧ Progress c s restored ∧
      restored.1.accounted c.policy.denote = c.policy.denote c.parent.root.scope ∧ restored.2.Valid := by
  subst s; have pre := many (s := initial c) (start c) before
  have both := pre.trans (many (s := recover c before) pre.valid suffix)
  exact ⟨by rw [recover, recover, List.foldl_append], many (s := recover c before) pre.valid suffix,
    both.accounted.trans (State.initial_accounted _ _ _), ShardReportIdentity.State.valid_of_steps both.reports ShardReportIdentity.State.valid_empty⟩

/-- Both kinds of lost reply remain recoverable in the same later state.
Neither receipt licenses another effect. -/
public theorem Progress.retry (p : Progress c s t) (op : String)
    (cmd : Action) (reply : Receipt String) (submitted : Ledger.Report) (original : Citation)
    (saved : s.1.records op = some ⟨cmd, reply⟩) (parent : submitted.parent = c.parent)
    (reported : s.2.receipts (cite submitted).address = some ⟨cite submitted, original⟩) :
    t.1.perform c.policy op cmd = (.recorded reply, t.1) ∧ c.perform t submitted = (.accepted original, t) :=
  ⟨t.1.perform_replay c.policy op cmd reply (p.saved _ _ saved), by
    simp [Contract.perform, ShardReportAuthority.replay_receipt t.1 c.policy.denote c.parent c.boundInput t.2
      (cite submitted) original parent ((ShardReportIdentity.State.extends_of_steps p.reports).2 _ _ reported)]⟩

/-- Once replaced, an old generation never gains report or settlement
rights from later replay. A retired identifier also cannot be reused. -/
public theorem Progress.fenced (p : Progress c s t) (i : String) (a : Assignment String)
    (used : i ∈ s.1.used) (older : ∀ r, s.1.frontier i = some r → a.epoch < r.epoch) :
    ¬ t.1.authorized i a ∧
    (∀ op covered evidence next, t.1.records op = none →
      let result := t.1.perform c.policy op (.settle i a covered evidence next)
      result.1 = .recorded .refused ∧ result.2.frontier = t.1.frontier ∧ result.2.covered = t.1.covered ∧ result.2.failed = t.1.failed) ∧
    ∀ r : Ledger.Report, (cite r).producer = (i, a) → t.2.receipts (cite r).address = none → c.perform t r = (.unauthorized, t) := by
  have stale : ¬ t.1.authorized i a := fun ⟨r, current, same, _⟩ =>
    let ⟨old, prior, _, epoch⟩ := p.later.active i used r current; Nat.not_lt_of_le (epoch.trans same.le) (older old prior)
  refine ⟨stale, fun op cov ev nx fr => t.1.stale_settlement_refused c.policy op i a cov ev nx fr stale, fun r prod fr => by
    have denied := ShardReportAuthority.refuse_fenced t.1 c.policy.denote c.parent c.boundInput t.2 (cite r) fr (prod ▸ stale)
    simp [Contract.perform, denied]⟩

/-- A fresh accepted citation identifies an eligible producer. No other
obligation at this cut can authorize another report of the same name. -/
public theorem Valid.producer (v : Valid c s.1) (r : Ledger.Report) (original : Citation)
    (fresh : s.2.receipts (cite r).address = none) (ok : (c.perform s r).1 = .accepted original) :
    (r.shard, r.assignment.worker) ∈ c.roster ∧
      ∀ j other, s.1.frontier j = some other → r.name ∈ c.policy.denote other.scope → r.shard = j := by
  obtain ⟨_, _, ⟨row, found, _, worker⟩, _, same, mem⟩ :=
    ShardReportAuthority.fresh_accepted_authorized s.1 c.policy.denote c.parent c.boundInput s.2 (cite r) original fresh ok
  cases found.symm.trans same; exact ⟨v.eligible _ _ found _ worker, fun j other hit => v.unique _ _ found j other hit _ mem⟩

/-- A replacement reporting the original fact after recovery uses the
first citation and realization key. The realization registry must also
retain that binding. Replacing the citation in the intent conflicts. -/
public theorem Progress.reuse (p : Progress c s t) (valid : s.2.Valid)
    (registry : Hydra.Realization.Registration.State Ledger.Parent (List String) String Citation)
    (upper : Nat) (r : Ledger.Report) (original : Citation) (selection : String) (key : Hydra.Completion.Key)
    (known : s.2.canonical (cite r).logicalKey = some original) (fresh : t.2.receipts (cite r).address = none)
    (approved : ShardReportAuthority.Authorized t.1 c.policy.denote c.parent c.boundInput (cite r))
    (same : original.fact = (cite r).fact) (different : original ≠ cite r)
    (registered : registry.bindings (original.intent selection).origin = some ⟨original.ordinal, original, key⟩) :
    (c.perform t r).1 = .accepted original ∧ registry.ensure upper (original.intent selection) = (.registered key, registry) ∧
      registry.ensure upper ((cite r).intent selection) = (.conflict, registry) := by
  classical
  obtain ⟨accepted, rest⟩ := t.2.compatible_reuses_registration registry upper (cite r) original selection key
    fresh ((ShardReportIdentity.State.extends_of_steps p.reports).1 _ _ known) same
    (ShardReportIdentity.State.valid_of_steps p.reports valid) different registered
  exact ⟨by simpa only [Contract.perform, ShardReportAuthority.admit, ite_eq_left approved.1, decide_eq_true approved] using accepted, rest⟩

/-- Two distinct successors can satisfy the union equation with the same
name. A coverage-only checker would permit both to claim that path. -/
public theorem overlap (c : Config) (empty scope : String) (nothing : c.policy.denote empty = ∅) (nonempty : (c.policy.denote scope).Nonempty) :
    let next : Successors String String := fun i => if i = "left" ∨ i = "right" then some scope else none
    next.keys.Finite ∧ c.policy.denote empty ∪ next.names c.policy.denote = c.policy.denote scope ∧ ¬ Partition c empty next := by
  intro next
  refine ⟨(List.finite_toSet ["left", "right"]).subset fun i ⟨_, f⟩ => by simp only [next] at f; split at f <;> simp_all, ?_, fun part => ?_⟩
  · rw [nothing, Set.empty_union]; ext name
    exact ⟨fun ⟨_, _, f, m⟩ => by simp only [next] at f; split at f <;> cases f; exact m, fun m => ⟨"left", scope, by simp [next], m⟩⟩
  · obtain ⟨name, mem⟩ := nonempty
    exact (by decide : "left" ≠ "right") ((part _ _ (by simp [next]) name mem).2 _ _ (by simp [next]) mem)

end Hydra.Controller.ShardAuthority.Delegation

namespace Hydra.Controller.ShardAuthority.Delegation.Joint

open Hydra.Evaluation Hydra.Evaluation.ShardAuthority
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
  unfold children; constructor
  · intro f; obtain ⟨⟨id, v⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp f
    exact (by simpa using List.find?_some hit : id = i) ▸ List.mem_of_find?_eq_some hit
  · intro p; cases hit : rows.toList.find? (·.id == i) with
    | none => simpa using List.find?_eq_none.mp hit _ p
    | some row => exact (Ledger.eq_of_obligation_key distinct row _ (List.mem_of_find?_eq_some hit) p (by simpa using List.find?_some hit)) ▸ rfl

/-- A fixed partition starts with just its waiting peers. The manifest
root describes the request and contributes no additional obligation. -/
public def peerFrontier (scopes : Array Ledger.Obligation) : Frontier :=
  ⟨fun id => (children scopes id).map Obligation.waiting, (children scopes).keys, ∅, ∅, fun _ => none⟩

/-- Replay has the same starting frontier under a permutation of peers. -/
public theorem peer_permutation {left right : Array Ledger.Obligation}
    (distinct : (right.toList.map Ledger.Obligation.id).Nodup) (same : left.toList.Perm right.toList) :
    peerFrontier left = peerFrontier right := by
  have equal : children left = children right := funext fun id => Option.ext fun s => by
    rw [children_exact ((same.map Ledger.Obligation.id).nodup_iff.mpr distinct), children_exact distinct]; exact same.mem_iff
  simp [peerFrontier, equal]

/-- Each peer's denotation routes to its own identifier. This excludes
overlap, without any requirement that every requested name occurs. -/
public theorem peer_valid {scopes : Array Ledger.Obligation}
    (distinct : (scopes.toList.map Ledger.Obligation.id).Nodup) (owner : List String → String)
    (routes : ∀ peer ∈ scopes, ∀ name ∈ c.policy.denote peer.scope, owner name = peer.id) :
    Valid c (peerFrontier scopes) := by
  refine ⟨(scopes.toList.map Ledger.Obligation.id).finite_toSet.subset fun i ⟨sc, hit⟩ =>
      List.mem_map_of_mem (f := Ledger.Obligation.id) ((children_exact distinct i sc).mp hit),
    fun _ _ f => let ⟨sc, h, _⟩ := Option.map_eq_some_iff.mp f; ⟨sc, h⟩,
    fun _ _ f => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp f; simp [Obligation.waiting], fun i a f j b o name hx hy => ?_⟩
  obtain ⟨x, left, rfl⟩ := Option.map_eq_some_iff.mp f; obtain ⟨y, right, rfl⟩ := Option.map_eq_some_iff.mp o
  have rt {k z} (h : children scopes k = some z) (m : name ∈ c.policy.denote z) : owner name = k :=
    routes ⟨k, z⟩ (Array.mem_toList_iff.mp ((children_exact distinct k z).mp h)) name m
  exact (rt left hx).symm.trans (rt right hy)

/-- The conserved initial domain is the union of peer meanings. -/
public theorem peer_accounted (c : Config) (scopes : Array Ledger.Obligation) :
    (peerFrontier scopes).accounted c.policy.denote = (children scopes).names c.policy.denote := by
  ext name; simp [State.accounted, State.failedNames, State.pendingNames, peerFrontier, Successors.names, Option.map_eq_some_iff, Obligation.waiting]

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
  | .command op cmd reply => if reply = .refused then refused s op cmd else ((s.1.perform c.policy op (action cmd)).2, s.2)
  | .report report _ => (c.perform s report).2

/-- Replay from the supplied initial obligations with no published reports. -/
public noncomputable def restoreFrom (c : Config) (base : Frontier) (log : List Row) : Pair :=
  log.foldl (advance c) (base, ShardReportIdentity.State.empty)

/-- Specialize replay to the dynamic root. -/
public noncomputable def restore (c : Config) (log : List Row) : Pair := restoreFrom c (initial c).1 log

/-- Semantic conditions on a successful command in addition to a matching
model result. A finite scope provider can use checked_partition. -/
public def ScopeCheck (c : Config) : Ledger.Command → Prop
  | .settle _ _ covered _ next => (next.toList.map (·.id)).Nodup ∧ Partition c covered (children next)
  | _ => True

/-- Per-entry provider comparison. A refused command attests only a fresh
stable negative result and no frontier effect. A successful receipt uses
the immediately preceding joint state, even when the reply was lost. -/
public def Compared (pin : Ledger.Roster) (c : Config) (s : Pair) : Row → Prop
  | .command op cmd reply =>
    s.1.records op = none ∧ pin.admits cmd = true ∧
      (reply ≠ .refused → ScopeCheck c cmd ∧ (s.1.perform c.policy op (action cmd)).1 = .recorded (result reply))
  | .report submitted canonical =>
    s.2.receipts (cite submitted).address = none ∧ (c.perform s submitted).1 = .accepted (cite canonical)

/-- Compare every occurrence at its exact position in the same order. -/
public def Checked (pin : Ledger.Roster) (c : Config) (log : List Row) : Prop :=
  ∀ before event after, log = before ++ event :: after → Compared pin c (restore c before) event

variable {policy : String} {base : Frontier}

/-- Check the effect of one receipt. Only a successful command needs
permission. A refused claim can name a worker outside the permitted set. -/
public def Effect (c : Config) (s : Pair) : Row → Prop
  | .command op cmd reply =>
    s.1.records op = none ∧
      (reply ≠ .refused → Allowed c (action cmd) ∧ ScopeCheck c cmd ∧ (s.1.perform c.policy op (action cmd)).1 = .recorded (result reply))
  | .report submitted first =>
    s.2.receipts (cite submitted).address = none ∧ (c.perform s submitted).1 = .accepted (cite first)

/-- The comparison starts from the actual parent inventory. -/
public structure CheckedFrom (c : Config) (base : Frontier) (log : List Row) : Prop where
  /-- Live scopes start disjoint with eligible assignments. -/
  valid : Valid c base
  /-- Each comparison uses precisely the preceding receipts. -/
  atCut : ∀ before row after, log = before ++ row :: after → Effect c (restoreFrom c base before) row

private theorem Checked.fromRoot (checked : Checked pin c log) (bound : Bound policy pin c) :
    CheckedFrom c (initial c).1 log := by
  refine ⟨start c, fun before row after place => ?_⟩; have compared := checked _ _ _ place
  cases row with
  | report => exact compared
  | command op cmd reply =>
    obtain ⟨fresh, member, accepted⟩ := compared; refine ⟨fresh, fun positive => ⟨?_, accepted positive⟩⟩
    cases cmd with
    | claim => simpa [Ledger.Roster.admits, bound.workers, action, Allowed] using member
    | settle => exact (accepted positive).1.2
    | abandon => trivial

private theorem progress (valid : Valid c s.1) {event : Row} (ok : Effect c s event) : Progress c s (advance c s event) := by
  cases event with
  | report report _ => exact one valid (.report report)
  | command op cmd reply =>
    obtain ⟨fresh, accepted⟩ := ok; simp only [advance]; split
    · refine ⟨(with_records (unchanged valid) _).1, (with_records (unchanged valid) _).2, rfl, fun o _ f => ?_, .refl⟩
      have ne : o ≠ op := by rintro rfl; simp [fresh] at f
      simpa only [refused, Function.update_of_ne ne] using f
    · exact one valid (.command op _ (accepted ‹_›).1)

private theorem CheckedFrom.earlier (checked : CheckedFrom c base log) (part : prior <+: log) : CheckedFrom c base prior := by
  obtain ⟨tail, rfl⟩ := part; exact ⟨checked.valid, fun b e a s => checked.atCut b e (a ++ tail) (by simp [s])⟩

private theorem CheckedFrom.suffixProgress (checked : CheckedFrom c base (prior ++ tail))
    (pre : Progress c (base, ShardReportIdentity.State.empty) (restoreFrom c base prior)) :
    Progress c (restoreFrom c base prior) (restoreFrom c base (prior ++ tail)) := by
  induction tail using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact many (s := restoreFrom c base prior) pre.valid []
  | append_singleton rest event ih =>
    rw [← List.append_assoc] at checked ⊢
    have p := ih (checked.earlier (List.prefix_append _ _))
    simpa only [restoreFrom, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      p.trans (progress (pre.trans p).valid (checked.atCut _ event [] rfl))

private theorem CheckedFrom.full (checked : CheckedFrom c base log) :
    Progress c (base, ShardReportIdentity.State.empty) (restoreFrom c base log) :=
  checked.suffixProgress (prior := []) (many (s := (base, ShardReportIdentity.State.empty)) checked.valid [])

/-- At every cut, the suffix preserves prior receipts and accounts for
exactly the domains of the starting frontier. -/
public theorem CheckedFrom.recovery (checked : CheckedFrom c base log) (part : prior <+: log) :
    Progress c (restoreFrom c base prior) (restoreFrom c base log) ∧
    (restoreFrom c base log).1.accounted c.policy.denote = base.accounted c.policy.denote ∧
    (restoreFrom c base log).2.Valid := by
  have full := checked.full; obtain ⟨tail, rfl⟩ := part
  exact ⟨checked.suffixProgress (checked.earlier (List.prefix_append _ _)).full, full.accounted,
    ShardReportIdentity.State.valid_of_steps full.reports ShardReportIdentity.State.valid_empty⟩

/-- Any earlier cut recovers its entire typed prefix. The later state
preserves old operation receipts, physical and logical citations, fences
and scope ownership, and accounts for the original root. -/
public theorem Checked.recovery (checked : Checked pin c log) (bound : Bound policy pin c) (part : prior <+: log) :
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
    (restore c log).1.accounted c.policy.denote = c.policy.denote c.parent.root.scope ∧ (restore c log).2.Valid := by
  have kept := covered.trans (Hydra.AuthorityPromotion.State.served_prefix_of_steps steps served)
  exact ⟨kept, checked.recovery bound kept⟩

private theorem snoc_from (c : Config) (base : Frontier) (xs : List Row) (event : Row) :
    restoreFrom c base (xs ++ [event]) = advance c (restoreFrom c base xs) event := by simp [restoreFrom, List.foldl_append]

private theorem snoc (c : Config) (xs : List Row) (event : Row) :
    restore c (xs ++ [event]) = advance c (restore c xs) event := snoc_from c (initial c).1 xs event

/-- A successful command changes authority only on its own shard. A settlement
may introduce successors, but each such identifier must have been fresh. -/
public theorem command_authority {op id : String} {cmd : Ledger.Command} {reply : Ledger.Receipt}
    {a : Ledger.Assignment} (fresh : s.1.records op = none)
    (effect : reply ≠ .refused → (s.1.perform c.policy op (action cmd)).1 = .recorded (result reply))
    (held : match cmd, reply with
      | .claim i .., .assigned b => if i = id then b = a else s.1.authorized id ⟨a.epoch, a.worker⟩
      | .settle i .., .settled | .abandon i .., .abandoned => i ≠ id ∧ s.1.authorized id ⟨a.epoch, a.worker⟩
      | _, _ => s.1.authorized id ⟨a.epoch, a.worker⟩) :
    (advance c s (.command op cmd reply)).1.authorized id ⟨a.epoch, a.worker⟩ := by
  by_cases refused : reply = .refused
  · subst reply; cases cmd <;> exact held
  have matched := effect refused
  simp only [advance, ite_eq_right refused, State.perform, fresh, State.attempt] at matched ⊢
  cases cmd <;> (
    simp only [action] at matched ⊢
    split at matched <;> try (cases reply <;> simp_all [result]; done)
    split at matched <;> try (cases reply <;> simp_all [result]; done)
    rename_i h_acc; cases reply <;> simp [result] at matched)
  · simp only [h_acc, ↓reduceIte, State.replacement, State.authorized] at held ⊢
    split at held
    · subst_vars; simp [Obligation.holds, matched.1, matched.2]
    · rename_i ne; rwa [Function.update_of_ne (Ne.symm ne)]
  · obtain ⟨ne, old, live, current⟩ := held
    have absent : ∀ {i ob as cov ev next}, s.1.canDelegate c.policy i ob as cov ev (children next) → children next id = none := fun hdel => by
      cases h : children _ id with | none => rfl | some scope => exact absurd ((hdel.2.2.2.1 id scope h).2.1.symm.trans live) (by simp)
    exact ⟨old, by simp [h_acc, State.delegated, State.delegatingFrontier, absent h_acc, Ne.symm ne, live], current⟩
  · obtain ⟨ne, old, live, current⟩ := held; exact ⟨old, by simp [h_acc, State.abandoned, Ne.symm ne, live], current⟩

/-- The report comparison needs authenticated evidence, name membership and
the first citation in addition to a fresh address and current assignment. -/
public theorem report_effect {r first : Ledger.Report}
    (fresh : s.2.receipts (cite r).address = none)
    (current : s.1.authorized r.shard ⟨r.assignment.epoch, r.assignment.worker⟩)
    (parent : r.parent = c.parent) (input : c.boundInput (cite r))
    (member : ∃ ob, s.1.frontier r.shard = some ob ∧ r.name ∈ c.policy.denote ob.scope)
    (canonical : match s.2.canonical (cite r).logicalKey with
      | none => r = first | some known => known = cite first ∧ known.fact = r.fact) :
    (c.perform s r).1 = .accepted (cite first) := by
  classical
  have allowed : ShardReportAuthority.Authorized s.1 c.policy.denote c.parent c.boundInput (cite r) := ⟨parent, input, current, member⟩
  have same : (cite r).parent = c.parent := parent
  simp only [ReportRefinement.Contract.perform, ShardReportAuthority.admit, same, ↓reduceIte, decide_eq_true allowed]
  split at canonical
  · subst first; exact (s.2.admit_first (cite r) fresh ‹_›).1
  · obtain ⟨rfl, agrees⟩ := canonical; exact (s.2.admit_compatible (cite r) (cite first) fresh ‹_› agrees).1

/-- Restoring a prefix cannot install a record for a command ID that
does not occur there, even if another operation was refused. -/
public theorem command_unused_from (empty : ∀ id, base.records id = none) {op : String}
    (absent : ∀ cmd reply, Ledger.Committed.command op cmd reply ∉ log) :
    (restoreFrom c base log).1.records op = none := by
  induction log using List.reverseRecOn with
  | nil => exact empty op
  | append_singleton xs row ih =>
    have prior := ih (fun cmd reply mem => absent cmd reply (List.mem_append_left _ mem))
    rw [snoc_from]; cases row with
    | report => exact prior
    | command id cmd reply =>
      have ne : op ≠ id := fun eq => absent cmd reply (by simp [eq])
      simp only [advance]; split
      · simpa only [refused, Function.update_of_ne ne]
      · unfold State.perform; split <;> [exact prior; simp [Hydra.Semantics.WithReceipts.replayOrRun, ‹_›, Hydra.Semantics.WithReceipts.updateKey, ne, prior]]

/-- Restoring a prefix can only install receipts at the submitted
producer's address, independently of the returned canonical citation. -/
public theorem report_unused_from {r : Ledger.Report}
    (absent : ∀ submitted first, Ledger.Committed.report submitted first ∈ log → (cite r).address ≠ (cite submitted).address) :
    (restoreFrom c base log).2.receipts (cite r).address = none := by
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs row ih =>
    have prior := ih (fun submitted first mem => absent submitted first (List.mem_append_left _ mem))
    rw [snoc_from]; cases row with
    | command => simp only [advance]; split <;> exact prior
    | report submitted first =>
      have ne := absent submitted first (by simp)
      simp only [advance, ReportRefinement.Contract.perform, ShardReportAuthority.admit]; split
      · unfold ShardReportIdentity.State.admit; split <;> split <;> try exact prior
        split <;> [split; skip] <;> simp [ne, prior]
      · exact prior

/-- Restoring a prefix cannot install a record for a command ID that
does not occur there, even if another operation was refused. -/
public theorem command_unused {op : String} (absent : ∀ cmd reply, Ledger.Committed.command op cmd reply ∉ log) :
    (restore c log).1.records op = none :=
  command_unused_from (base := (initial c).1) (fun _ => rfl) absent

/-- Restoring a prefix can only install receipts at the submitted
producer's address, independently of the returned canonical citation. -/
public theorem report_unused {r : Ledger.Report}
    (absent : ∀ submitted first, Ledger.Committed.report submitted first ∈ log → (cite r).address ≠ (cite submitted).address) :
    (restore c log).2.receipts (cite r).address = none :=
  report_unused_from (base := (initial c).1) absent

/-- Every entry for an operation recovers its submitted response in the
later state. This includes failed partition checks. The concrete provider
also retains the normalized successor array for exact retry comparison. -/
public theorem CheckedFrom.command (checked : CheckedFrom c base log)
    {op : String} {cmd : Ledger.Command} {reply : Ledger.Receipt} (present : .command op cmd reply ∈ log) :
    (restoreFrom c base log).1.records op = some ⟨action cmd, result reply⟩ ∧
    (restoreFrom c base log).1.perform c.policy op (action cmd) = (.recorded (result reply), (restoreFrom c base log).1) := by
  obtain ⟨front, tail, place⟩ := List.append_of_mem present
  suffices (restoreFrom c base log).1.records op = some ⟨action cmd, result reply⟩ from ⟨this, State.perform_replay _ _ _ _ _ this⟩
  apply (checked.recovery (prior := front ++ [.command op cmd reply]) ⟨tail, by simp [place]⟩).1.saved; rw [snoc_from]
  obtain ⟨fresh, agrees⟩ := checked.atCut _ _ _ place; simp only [advance]; split
  · subst reply; simp [refused, result]
  · obtain ⟨_, got, kept⟩ := (restoreFrom c base front).1.perform_remembers c.policy op (action cmd) fresh
    cases got.symm.trans (agrees ‹_›).2.2; exact kept

/-- Dynamic root specialization of the command retry law. -/
public theorem Checked.command (checked : Checked pin c log) (bound : Bound policy pin c)
    {op : String} {cmd : Ledger.Command} {reply : Ledger.Receipt} (present : .command op cmd reply ∈ log) :
    (restore c log).1.records op = some ⟨action cmd, result reply⟩ ∧
    (restore c log).1.perform c.policy op (action cmd) = (.recorded (result reply), (restore c log).1) :=
  (checked.fromRoot bound).command present

/-- Each physical report was authorized at submission. Exact retries of
the submission and its first citation both recover the same answer, even
after the producer loses the assignment. -/
public theorem CheckedFrom.report (checked : CheckedFrom c base log)
    {submitted canonical : Ledger.Report} {tail : List Row} (place : log = prior ++ .report submitted canonical :: tail) :
    (submitted.shard, submitted.assignment.worker) ∈ c.roster ∧
    ShardReportAuthority.Authorized (restoreFrom c base prior).1 c.policy.denote c.parent c.boundInput (cite submitted) ∧
    (restoreFrom c base log).2.canonical (cite submitted).logicalKey = some (cite canonical) ∧
    (restoreFrom c base log).2.receipts (cite submitted).address = some ⟨cite submitted, cite canonical⟩ ∧
    (restoreFrom c base log).2.receipts (cite canonical).address = some ⟨cite canonical, cite canonical⟩ ∧
    c.perform (restoreFrom c base log) submitted = (.accepted (cite canonical), restoreFrom c base log) ∧
    c.perform (restoreFrom c base log) canonical = (.accepted (cite canonical), restoreFrom c base log) := by
  have earlier := (checked.earlier ⟨_, place.symm⟩).full; obtain ⟨fresh, accepted⟩ := checked.atCut _ _ _ place
  have member := (earlier.valid.producer (s := restoreFrom c base prior) submitted _ fresh accepted).1
  have authorized := ShardReportAuthority.fresh_accepted_authorized (restoreFrom c base prior).1 c.policy.denote c.parent c.boundInput (restoreFrom c base prior).2 (cite submitted) (cite canonical) fresh accepted
  have valid := ShardReportIdentity.State.valid_of_steps earlier.reports ShardReportIdentity.State.valid_empty
  have more := (checked.recovery (prior := prior ++ [.report submitted canonical]) ⟨tail, by simp [place]⟩).1.reports
  have parent := authorized.1; rw [snoc_from] at more
  simp only [advance, ReportRefinement.Contract.perform, ShardReportAuthority.admit, parent, ↓reduceIte] at more accepted
  obtain ⟨sameKey, _, known, physical, original⟩ := (restoreFrom c base prior).2.accepted_cites _ _ _ valid accepted
  have kept := ShardReportIdentity.State.extends_of_steps more; have receipt := kept.2 _ _ physical; have first := kept.2 _ _ original
  have replay := ShardReportAuthority.replay_receipt (restoreFrom c base log).1 c.policy.denote c.parent c.boundInput (restoreFrom c base log).2
  exact ⟨member, authorized, kept.1 _ _ known, receipt, first,
    by simp [ReportRefinement.Contract.perform, replay _ _ parent receipt],
    by simp [ReportRefinement.Contract.perform, replay _ _ ((congrArg Prod.fst sameKey).trans parent) first]⟩

/-- A committed physical publication came from the named roster and
passed the scope and input checks at the instant of its effect. A later
retry recovers the old citation without renewing the worker assignment. -/
public theorem Checked.report (checked : Checked pin c log) (bound : Bound policy pin c)
    {submitted canonical : Ledger.Report} {tail : List Row} (place : log = prior ++ .report submitted canonical :: tail) :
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
public theorem Checked.settled (checked : Checked pin c log) {op i covered evidence : String} {a : Ledger.Assignment}
    {rows : Array Ledger.Obligation} {tail : List Row} (place : log = prior ++ .command op (.settle i a covered evidence rows) .settled :: tail) :
    let before := (restore c prior).1; let after := (restore c (prior ++ [.command op (.settle i a covered evidence rows) .settled])).1
    (∃ old, before.frontier i = some old ∧ old.holds ⟨a.epoch, a.worker⟩ ∧ c.policy.certifies i ⟨a.epoch, a.worker⟩ old.scope covered evidence ∧
      c.policy.denote covered ∪ (children rows).names c.policy.denote = c.policy.denote old.scope) ∧
    Partition c covered (children rows) ∧ after.frontier i = none ∧ ∀ child ∈ rows, after.frontier child.id = some (.waiting child.scope) := by
  obtain ⟨fresh, _, confirm⟩ := checked _ _ _ place; obtain ⟨⟨distinct, separate⟩, ok⟩ := confirm (by decide)
  have installed := State.settle_installs (restore c prior).1 c.policy op i ⟨a.epoch, a.worker⟩ covered evidence (children rows) fresh ok
  obtain ⟨old, found, holds, cert, _, union⟩ := State.settle_justified (restore c prior).1 c.policy op i ⟨a.epoch, a.worker⟩ covered evidence (children rows) fresh ok
  rw [snoc]; refine ⟨⟨old, found, holds, cert, union⟩, separate, installed.2.1, fun child member => ?_⟩
  have hit := (children_exact distinct child.id child.scope).mpr (Array.mem_toList_iff.mpr member)
  have update := installed.2.2.2 child.id (State.settled_successor_was_fresh (restore c prior).1 c.policy op i ⟨a.epoch, a.worker⟩ covered evidence (children rows) fresh ok child.id child.scope hit).1
  rwa [hit] at update

/-- Across restarts, lost replies, and authority promotions, a protected
joint SQLite log bound to `pin` and `c`:
1. preserves the prior prefix, conserves `c.policy.denote c.parent.root.scope`,
   and recovers a valid `ShardReportIdentity.State`;
2. is ready to seal `c.policy.denote c.parent.root.scope` iff every frontier
   obligation has retired with no recorded failure;
3. binds every committed report to an eligible roster member, its exact
   `ShardReportAuthority.Authorized` cut, and idempotent replay;
4. reuses the first realization registration key for any compatible
   replacement citation while rejecting the replacement's own intent. -/
public theorem runtime_discovery_refinement
    {before after : Hydra.AuthorityPromotion.State Row} {epoch : Nat}
    (bound : Bound policy pin c) (covered : prior <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch log) (checked : Checked pin c log) :
    let recovered := restore c log
    (prior <+: log ∧ Progress c (restore c prior) recovered ∧
      recovered.1.accounted c.policy.denote = c.policy.denote c.parent.root.scope ∧
      recovered.2.Valid) ∧
    (recovered.1.readyToSeal (c.policy.denote c.parent.root.scope) ↔
      (∀ id, recovered.1.frontier id = none) ∧ recovered.1.failed = ∅) ∧
    (∀ pre submitted canonical tail,
      log = pre ++ .report submitted canonical :: tail →
      (submitted.shard, submitted.assignment.worker) ∈ pin.members ∧
      ShardReportAuthority.Authorized (restore c pre).1 c.policy.denote c.parent c.boundInput (ReportRefinement.cite submitted) ∧
      recovered.2.canonical (ReportRefinement.cite submitted).logicalKey = some (ReportRefinement.cite canonical) ∧
      c.perform recovered submitted = (.accepted (ReportRefinement.cite canonical), recovered)) ∧
    (∀ (registry : Hydra.Realization.Registration.State Ledger.Parent (List String) String Citation)
      (upper : Nat) (report canonical : Citation) (selection : String) (key : Hydra.Completion.Key),
      recovered.2.receipts report.address = none →
      recovered.2.canonical report.logicalKey = some canonical →
      canonical.fact = report.fact →
      canonical ≠ report →
      registry.bindings (canonical.intent selection).origin = some ⟨canonical.ordinal, canonical, key⟩ →
      (recovered.2.admit report true).1 = .accepted canonical ∧
        registry.ensure upper (canonical.intent selection) = (.registered key, registry) ∧
        registry.ensure upper (report.intent selection) = (.conflict, registry)) := by
  intro recovered
  obtain ⟨hpre, hprog, hacc, hvalid⟩ := protected_recovery bound covered steps served checked
  refine ⟨⟨hpre, hprog, hacc, hvalid⟩,
    State.readyToSeal_iff recovered.1 c.policy.denote (c.policy.denote c.parent.root.scope) hacc, ?_, ?_⟩
  · intro pre submitted canonical tail place
    obtain ⟨hmem, hauth, hcanon, _, _, hrep⟩ := checked.report bound place
    exact ⟨hmem, hauth, hcanon, hrep⟩
  · intro registry upper report canonical selection key hfresh hknown hfact hne hreg
    exact recovered.2.compatible_reuses_registration registry upper report canonical selection key
      hfresh hknown hfact hvalid hne hreg

end Hydra.Controller.ShardAuthority.Delegation.Joint
