module

public import HydraCompletionApi.Store
public import HydraAuthorityLaws.Execution.BackendSubstitution
public import HydraCompletionLaws.Execution.Persistence
import all HydraAuthorityLaws.Execution.BackendSubstitution
import all HydraAuthorityLaws.Execution.InvocationHistory
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraCompletionLaws.Execution.Persistence
import all HydraCompletionApi.Completion
import HydraFoundationProof.WP

/-! Substituting evolving completion histories, including interrupted calls.

The basic completion store exposes operations on request generations.
Grant and assignment receipts lie outside its interface. Compare serial interpretations
and then allow overlapping operations. Each finite prefix has to admit an
explanation. The witness need not extend the witness for an earlier prefix.
-/

namespace Hydra.BackendSubstitution.CompletionContext

open Completion ConcurrentGrants Persistence Cslib

/-- The request generation named by this operation. -/
@[expose] public def key : Call → Key
  | .reserve k | .resolve k _ | .read k => k

/-- An interpretation of one serial operation on a provider's state. -/
public structure Adapter (State : Type*) where
  /-- Current observation by request and generation. -/
  view : State → History
  /-- Sequential effect including its exact receipt. -/
  apply : State → Call → Reply × State

variable {A B : Type*} {a : Adapter A} {b : Adapter B} {scope : Set Key}

/-- A local check on one operation. Only the specified keys are inspected.
Provider state outside this scope is unrestricted. -/
@[expose] public def Correct (a : Adapter A) (scope : Set Key) : Prop :=
  ∀ s c, key c ∈ scope →
    (a.apply s c).1 = (step (a.view s) c).1 ∧
    Set.EqOn (a.view (a.apply s c).2) (step (a.view s) c).2 scope

private theorem locality {x y : History} {c : Call} (same : Set.EqOn x y scope)
    (owned : key c ∈ scope) :
    (step x c).1 = (step y c).1 ∧ Set.EqOn (step x c).2 (step y c).2 scope := by
  have atKey : x.read (key c) = y.read (key c) := same owned
  cases c with
  | read => exact ⟨congrArg Reply.observed atKey, same⟩
  | reserve k =>
    refine ⟨rfl, ?_⟩
    intro q hq
    change (x.reserve k).read q = (y.reserve k).read q
    by_cases eq : q = k
    · subst q
      rw [History.read_reserve, History.read_reserve, show x.read k = y.read k from atKey]
    · rw [History.read_reserve_of_ne _ eq, History.read_reserve_of_ne _ eq]
      exact same hq
  | resolve k d =>
    change x.read k = y.read k at atKey
    constructor
    · cases h : y.read k <;> simp [step, History.resolve, atKey, h]
    · intro q hq
      change (x.resolve k d).2.read q = (y.resolve k d).2.read q
      by_cases eq : q = k
      · subst q
        rw [History.read_resolve, History.read_resolve, atKey]
      · rw [History.read_resolve_of_ne _ eq, History.read_resolve_of_ne _ eq]
        exact same hq

local notation "Entry" => Invocation Call Reply

private theorem transfer {x : A} {y : B} (left : Correct a scope) (right : Correct b scope)
    (same : Set.EqOn (a.view x) (b.view y) scope)
    {order : List Entry} (owned : ∀ i ∈ order, key i.call ∈ scope)
    (ok : Agrees a.apply x order) : Agrees b.apply y order := by
  induction order generalizing x y with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨first, rest⟩ := ok
    have member := owned i List.mem_cons_self
    obtain ⟨ansA, afterA⟩ := left x i.call member
    obtain ⟨ansB, afterB⟩ := right y i.call member
    obtain ⟨answers, after⟩ := locality same member
    refine ⟨fun r hr => ansB.trans (answers.symm.trans (ansA.symm.trans (first r hr))), ?_⟩
    exact ih (afterA.trans (after.trans afterB.symm))
      (fun j mem => owned j (List.mem_cons_of_mem _ mem)) rest

/-- Run the same explaining log in both representations. This includes
every selected pending call, regardless of its lack of a reply. -/
public theorem outcomes {x : A} {y : B} (left : Correct a scope) (right : Correct b scope)
    (same : Set.EqOn (a.view x) (b.view y) scope)
    (cs : List Call) (owned : ∀ c ∈ cs, key c ∈ scope) :
    Set.EqOn (a.view (cs.foldl (fun z c => (a.apply z c).2) x))
      (b.view (cs.foldl (fun z c => (b.apply z c).2) y)) scope := by
  induction cs generalizing x y with
  | nil => exact same
  | cons c cs ih =>
    have h := owned c (by simp)
    have agreed := locality same h
    exact ih ((left _ _ h).2.trans (agreed.2.trans (right _ _ h).2.symm))
      (fun c m => owned c (List.mem_cons_of_mem _ m))

/-- All original explanations, including the exact log accounting for
unanswered invocations, transfer to the other representation. -/
public theorem explains {x : A} {y : B} (left : Correct a scope) (right : Correct b scope)
    (same : Set.EqOn (a.view x) (b.view y) scope)
    {calls : List Entry} (owned : ∀ i ∈ calls, key i.call ∈ scope) {log : List Call}
    (ok : InvocationHistory.Explains a.apply x calls log) :
    InvocationHistory.Explains b.apply y calls log := by
  obtain ⟨order, valid, observed, mapped⟩ := ok
  exact ⟨order, valid, transfer left right same
    (fun i hi => owned i (valid.occurrences.1 hi)) observed, mapped⟩

/-- One invocation or its definitive answer. The natural number names the
start position, so an exact retry is still a separate invocation. -/
public inductive Event where
  /-- Submit a new operation at the next position. -/
  | start (call : Call)
  /-- Answer a still-open occurrence. -/
  | answer (position : Nat) (result : Reply)

/-- Position and invocation history at the client boundary. -/
public abbrev Prefix := Nat × List Entry

/-- Advance the clock for each start and reply. Missing replies remain
open, including across retries. With unique starts a reply cannot be rewritten. -/
@[expose] public def record (p : Prefix) : Event → Option Prefix
  | .start c => some (p.1 + 1, p.2 ++ [⟨p.1, c, none⟩])
  | .answer n r =>
    if p.2.any (fun i => i.start == n && i.reply.isNone) then
      some (p.1 + 1, p.2.map (fun i => if i.start = n then { i with reply := some (p.1, r) } else i))
    else none

/-- A prefix admits a full explanation. Under the ordinary policy an
unanswered occurrence can take effect. The stronger no-effect policy
models an alternative that requires answers for all retained effects. -/
@[expose] public def Legal (a : Adapter A) (x : A) (scope : Set Key) (allowPending : Bool)
    (calls : List Entry) : Prop :=
  (∀ i ∈ calls, key i.call ∈ scope) ∧
  ∃ order, Schedule calls order ∧ Agrees a.apply x order ∧
    (allowPending = true ∨ ∀ i ∈ order, i.reply.isSome = true)

/-- The ordinary policy gives exactly the scoped persistence contract
at each prefix, with no fixed serialization across prefixes. -/
public theorem legal_iff {x : A} {calls : List Entry} :
    Legal a x scope true calls ↔
      (∀ i ∈ calls, key i.call ∈ scope) ∧
      ∃ log, InvocationHistory.Explains a.apply x calls log := by
  constructor
  · rintro ⟨owned, order, sch, ok, _⟩
    exact ⟨owned, _, order, sch, ok, rfl⟩
  · rintro ⟨owned, _, order, sch, ok, _⟩
    exact ⟨owned, order, sch, ok, .inl rfl⟩

private theorem legal_transfer {x : A} {y : B} (left : Correct a scope) (right : Correct b scope)
    (same : Set.EqOn (a.view x) (b.view y) scope)
    {calls : List Entry} {allow : Bool} (ok : Legal a x scope allow calls) :
    Legal b y scope allow calls := by
  obtain ⟨owned, order, valid, observed, pending⟩ := ok
  exact ⟨owned, order, valid, transfer left right same
    (fun i hi => owned i (valid.occurrences.1 hi)) observed, pending⟩

/-- All prefixes permitted by the contract, not a claim that a physical
adapter realizes every allowed response or provides progress. -/
@[expose] public def protocol (a : Adapter A) (x : A) (scope : Set Key) (allow : Bool) :
    LTS Prefix (Option Event) where
  Tr p e q := match e with
    | none => False
    | some label => record p label = some q ∧ Legal a x scope allow q.2

/-- A shared policy and initial scoped agreement suffice for equality of
all finite client traces, despite different state types and histories. -/
public theorem contextual {Client Local : Type*} {x : A} {y : B} (left : Correct a scope)
    (right : Correct b scope) (same : Set.EqOn (a.view x) (b.view y) scope)
    (allow : Bool) (client : LTS Client (Option (Event ⊕ Local))) (c : Client) :
    observations (connect client (protocol a x scope allow)) (c, 0, []) =
      observations (connect client (protocol b y scope allow)) (c, 0, []) := by
  suffices eq : protocol a x scope allow = protocol b y scope allow by rw [eq]
  apply LTS.ext
  funext p e q
  cases e with
  | none => rfl
  | some e =>
    exact propext (and_congr Iff.rfl
      ⟨legal_transfer left right same, legal_transfer right left same.symm⟩)

/-- The usual direct history. -/
@[expose] public def direct : Adapter History := ⟨id, step⟩

public theorem direct_correct (scope : Set Key) : Correct direct scope :=
  fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩

/-- In a newest-first list of writes a key may occur more than once. -/
@[expose] public def latest (rows : List (Key × Observation)) : History :=
  fun k => ((rows.find? fun row => decide (row.1 = k)).map Prod.snd).getD .unknown

/-- An append-only alternative. Read the first matching generation.
Record only a new reservation or a terminal change. -/
@[expose] public def writes : Adapter (List (Key × Observation)) where
  view := latest
  apply rows c := match c with
    | .read k => (.observed (latest rows k), rows)
    | .reserve k =>
      match latest rows k with
      | .unknown => (.reserved, (k, .pending) :: rows)
      | _ => (.reserved, rows)
    | .resolve k d =>
      match latest rows k with
      | .unknown => (.resolved .unknown, rows)
      | .pending => (.resolved .committed, (k, .terminal d) :: rows)
      | .terminal old => (.resolved (if d = old then .alreadyCommitted else .conflict), rows)

private theorem latest_cons (rows : List (Key × Observation)) (k : Key) (o : Observation) :
    latest ((k,o) :: rows) = Function.update (latest rows) k o := by
  funext q
  by_cases eq : q = k
  · subst q
    simp [latest]
  · simp [latest, Ne.symm eq, eq]

public theorem writes_correct (scope : Set Key) : Correct writes scope := by
  intro rows c _
  suffices eq : ((writes.apply rows c).1, writes.view (writes.apply rows c).2) =
      step (writes.view rows) c from
    ⟨congrArg Prod.fst eq, fun q _ => congrFun (congrArg Prod.snd eq) q⟩
  cases c with
  | read => rfl
  | reserve k | resolve k _ =>
    cases h : latest rows k <;>
      simp [step, writes, History.reserve, History.resolve, History.read, h, latest_cons]

/-- The histories can disagree outside scope, including on other
generations of the same request. -/
public theorem writes_substitution {Client Local : Type*}
    (rows : List (Key × Observation)) (current : History)
    (same : Set.EqOn (latest rows) current scope)
    (client : LTS Client (Option (Event ⊕ Local))) (c : Client) :
    observations (connect client (protocol writes rows scope true)) (c, 0, []) =
      observations (connect client (protocol direct current scope true)) (c, 0, []) :=
  contextual (x := rows) (y := current) (writes_correct scope) (direct_correct scope) same true client c

/-- The final legality checks coincide if every invocation has a reply.
Earlier prefixes can still distinguish the policies. -/
public theorem answered_only {x : A} {calls : List Entry}
    (complete : ∀ i ∈ calls, i.reply.isSome = true) :
    Legal a x scope true calls ↔ Legal a x scope false calls := by
  constructor
  · rintro ⟨owned, order, valid, observed, _⟩
    exact ⟨owned, order, valid, observed, .inr (fun i hi => complete i (valid.occurrences.1 hi))⟩
  · rintro ⟨owned, order, valid, observed, _⟩
    exact ⟨owned, order, valid, observed, .inl rfl⟩

private def k : Key := ⟨9, 1⟩
private def current := History.empty.reserve k
private def action := Call.resolve k .succeeded
private def lost : Entry := ⟨0, action, none⟩
private def retry : Entry := ⟨1, action, some (2, .resolved .alreadyCommitted)⟩

private theorem lost_retry :
    Legal direct current Set.univ true [lost,retry] ∧
    ¬Legal direct current Set.univ false [lost,retry] := by
  constructor
  · refine ⟨by simp, [lost,retry], ⟨by simp [lost,retry], by simp [lost,retry],
      ⟨fun _ => true, by simp⟩, by simp [lost,retry]⟩, ?_, .inl rfl⟩
    simp [Agrees, direct, step, lost, retry, action, History.resolve, current, History.reserve,
      History.read, History.empty]
  · rintro ⟨_, order, sch, ok, policy⟩
    have confirmed := policy.resolve_left (by decide)
    obtain ⟨_, _, ⟨keep, perm⟩, _⟩ := sch
    have skip : keep 0 = false := by
      by_contra! kept
      have impossible := confirmed lost (perm.mem_iff.mpr (by simp [lost, kept]))
      cases impossible
    have eq : order = [retry] := List.perm_singleton.mp (by simpa [lost, retry, skip] using perm)
    subst order
    simp [Agrees, direct, step, retry, action, current, History.resolve, History.reserve,
      History.read, History.empty] at ok

private theorem quiet_eq {p q : Prefix} {allow : Bool}
    (tr : (protocol direct current Set.univ allow).τSTr p q) : p = q := by
  induction tr with
  | refl => rfl
  | tail _ h _ => cases h

private theorem next_event {q : Prefix} {e : Event} {events : List Event}
    {before after : Prefix} {allow : Bool}
    (tr : Observes (protocol direct current Set.univ allow) before (e :: events) after)
    (next : record before e = some q) :
    Legal direct current Set.univ allow q.2 ∧
    Observes (protocol direct current Set.univ allow) q events after := by
  obtain ⟨u, one, more⟩ := (observes_cons _ _ _ _ _).mp tr
  obtain ⟨v, w, left, ⟨eq, ok⟩, right⟩ := (visible_step_iff _ _ _ _).mp one
  cases quiet_eq left
  cases quiet_eq right
  cases Option.some.inj (next.symm.trans eq)
  exact ⟨ok, more⟩

/-- With a pending reservation, a retry can report already committed
while the first proposal still lacks a reply. Requiring an answer for
every effect excludes this trace despite agreement on final checks for complete histories. -/
public theorem retry_distinguishes :
    let k : Key := ⟨9, 1⟩
    let initial := History.empty.reserve k
    let send := Event.start (.resolve k .succeeded)
    let events := [send, send, .answer 1 (.resolved .alreadyCommitted)]
    events ∈ observations (protocol direct initial Set.univ true) (0, []) ∧
      events ∉ observations (protocol direct initial Set.univ false) (0, []) := by
  let one : Prefix := (1, [lost])
  let two : Prefix := (2, [lost, ⟨1, action, none⟩])
  let three : Prefix := (3, [lost, retry])
  have a : Legal direct current Set.univ true one.2 := by
    exact ⟨by simp, [], ⟨by simp [one], by simp [one,lost],
      ⟨fun _ => false, by simp [one,lost]⟩, by simp⟩, trivial, .inl rfl⟩
  have b : Legal direct current Set.univ true two.2 := by
    exact ⟨by simp, [], ⟨by simp [two,lost], by simp [two,lost],
      ⟨fun _ => false, by simp [two,lost]⟩, by simp⟩, trivial, .inl rfl⟩
  constructor
  · exact ⟨three, .stepL (s2 := one) (.single ⟨rfl,a⟩)
      (.stepL (s2 := two) (.single ⟨rfl,b⟩)
        (.stepL (s2 := three) (.single ⟨rfl,lost_retry.1⟩) (.refl _ _)))⟩
  · rintro ⟨_, tr⟩
    have second := (next_event (q := one) tr rfl).2
    have third := (next_event (q := two) second rfl).2
    exact lost_retry.2 (next_event (q := three) third rfl).1

/-- Give a provider's covered transition system a clock and an invocation
history. A private step may change its fault record or underlying state,
while preserving the caller history. Account for every new visible prefix,
including the ones whose most recent invocation has no reply. -/
@[expose] public def Recorded {P Fault : Type*} (provider : LTS P (Option Event))
    (observed : P → Prefix) (faults : P → List (Nat × Fault)) (scope : Set Key)
    (covered : Set (List (Nat × Fault)))
    (runs : Set (Persistence.Trace Call Reply Fault)) : Prop :=
  ∀ p e q, provider.Tr p e q →
    match e with
    | none => observed p = observed q
    | some label => record (observed p) label = some (observed q) ∧
      (∀ i ∈ (observed q).2, key i.call ∈ scope) ∧
      faults q ∈ covered ∧ ⟨(observed q).2, faults q⟩ ∈ runs

/-- A concrete provider may realize fewer choices than the alternative
contract. Private events disappear before synchronization, and public
projection takes place only after matching every start and reply. -/
public theorem projected {Client Local Public P Fault : Type*} {x : A} {y : B}
    (left : Correct a scope) (right : Correct b scope)
    (same : Set.EqOn (a.view x) (b.view y) scope)
    {provider : LTS P (Option Event)} {observed : P → Prefix} {faults : P → List (Nat × Fault)} {p : P}
    {covered : Set (List (Nat × Fault))} {runs : Set (Persistence.Trace Call Reply Fault)}
    (linear : Linearizable a.apply x covered runs)
    (capture : Recorded provider observed faults scope covered runs) (start : observed p = (0, []))
    (client : LTS Client (Option (Event ⊕ Local))) (c : Client)
    (publish : Event ⊕ Local → Option Public) :
    (List.filterMap publish) '' observations (connect client provider) (c, p) ⊆
    (List.filterMap publish) '' observations (connect client (protocol b y scope true)) (c, 0, []) := by
  apply projected_observations_connect_mono
  rintro events ⟨finish, trace⟩
  obtain ⟨labels, rfl, raw⟩ := (observes_iff_erases _ _ _ _).mp trace
  refine ⟨observed finish, ?_⟩
  rw [← start]
  clear start trace
  induction raw with
  | refl => exact .refl _ _
  | @stepL s e t rest u tr _ ih =>
    have seen := capture s e t tr
    cases e with
    | none =>
      change observed s = observed t at seen
      rw [seen]
      exact ih
    | some label =>
      obtain ⟨next, owned, coveredNow, possible⟩ := seen
      obtain ⟨log, explanation⟩ := linear _ possible coveredNow
      have allowed := legal_iff.mpr ⟨owned, log, explains left right same owned explanation⟩
      exact .stepL (.single ⟨next, allowed⟩) ih

/-- Route by the full generation key. Each shard has its own state.
The same owner function selects the authoritative read and receives the write. -/
@[expose] public def routed {Shard : Type*} [DecidableEq Shard] (owner : Key → Shard)
    (a : Adapter A) : Adapter (Shard → A) where
  view states q := a.view (states (owner q)) q
  apply states c :=
    let i := owner (key c)
    let result := a.apply (states i) c
    (result.1, Function.update states i result.2)

/-- A shard may change any local copies it does not own. The product
still implements the single history because the routed view ignores those copies. -/
public theorem routed_correct {Shard : Type*} [DecidableEq Shard] (owner : Key → Shard)
    (localCorrect : ∀ i, Correct a {q | q ∈ scope ∧ owner q = i}) :
    Correct (routed owner a) scope := by
  intro states c owned
  let i := owner (key c)
  have localKey : key c ∈ {q | q ∈ scope ∧ owner q = i} := ⟨owned, rfl⟩
  have agree : Set.EqOn (a.view (states i)) ((routed owner a).view states)
      {q | q ∈ scope ∧ owner q = i} := by
    intro q h
    simp only [routed, h.2]
  obtain ⟨reply, next⟩ := localCorrect i (states i) c localKey
  obtain ⟨answer, after⟩ := locality agree localKey
  refine ⟨reply.trans answer, ?_⟩
  intro q hq
  by_cases atOwner : owner q = i
  · have eq := (next.trans after) (show q ∈ {q | q ∈ scope ∧ owner q = i} from ⟨hq, atOwner⟩)
    simpa only [routed, ← show owner (key c) = i from rfl, atOwner, Function.update_self] using eq
  · have ne : q ≠ key c := fun h => atOwner (congrArg owner h)
    change a.view (Function.update states i (a.apply (states i) c).2 (owner q)) q = _
    rw [Function.update_of_ne atOwner]
    symm
    cases c with
    | read => rfl
    | reserve => exact History.read_reserve_of_ne _ ne
    | resolve => exact History.read_resolve_of_ne _ ne _

/-- A serial attempt exposes its exact request and either its reply or
the absence of one. Loss before execution is always possible. Loss after
execution is an independent policy choice. Only private maintenance may
stutter without exposing an attempt. -/
@[expose] public def attempts (a : Adapter A) (scope : Set Key) (loseAfter : Bool) :
    LTS A (Option (Call × Option Reply)) where
  Tr x e y := match e with
    | none => Set.EqOn (a.view x) (a.view y) scope
    | some (c, result) => key c ∈ scope ∧
      ((result = none ∧ y = x) ∨
       ((result = some (a.apply x c).1 ∨ (loseAfter = true ∧ result = none)) ∧
        y = (a.apply x c).2))

/-- A private change needs no matching operation. A lost answer after
execution still requires matching the changed state at the next call. -/
public theorem attempts_refine {x : A} {y : B} {loss allowed : Bool}
    (left : Correct a scope) (right : Correct b scope)
    (same : Set.EqOn (a.view x) (b.view y) scope) (coverage : loss → allowed) :
    observations (attempts a scope loss) x ⊆ observations (attempts b scope allowed) y := by
  refine observations_subset_of_simulation
    (relates := fun p q => Set.EqOn (a.view p) (b.view q) scope) ?_ same
  apply LTS.IsSimulation.isSimulation_saturate_left
  intro p q eq label t transition
  cases label with
  | none =>
    change Set.EqOn (a.view p) (a.view t) scope at transition
    exact ⟨q, .refl, transition.symm.trans eq⟩
  | some event =>
    obtain ⟨call, result⟩ := event
    obtain ⟨owned, effect⟩ := transition
    rcases effect with ⟨lostAnswer, rfl⟩ | ⟨sent, rfl⟩
    · exact ⟨q, .single ⟨owned, .inl ⟨lostAnswer, rfl⟩⟩, eq⟩
    obtain ⟨ra, sa⟩ := left p call owned
    obtain ⟨rb, sb⟩ := right q call owned
    obtain ⟨r, s⟩ := locality eq owned
    refine ⟨(b.apply q call).2, .single ⟨owned, .inr ⟨?_, rfl⟩⟩, sa.trans (s.trans sb.symm)⟩
    exact sent.imp (fun e => e.trans (congrArg some (ra.trans (r.trans rb.symm))))
      (fun h => ⟨coverage h.1, h.2⟩)

/-- Each generation is read from its fixed owner. Other shards may
contain stale rows. The client matches the whole attempt before projection. -/
public theorem routed_writes_substitution {Shard Client Local Public : Type*} [DecidableEq Shard]
    (owner : Key → Shard) (rows : Shard → List (Key × Observation)) (history : History)
    (same : ∀ q ∈ scope, latest (rows (owner q)) q = history q)
    (client : LTS Client (Option ((Call × Option Reply) ⊕ Local))) (c : Client)
    (publish : (Call × Option Reply) ⊕ Local → Option Public) :
    (List.filterMap publish) '' observations
      (connect client (attempts (routed owner writes) scope true)) (c, rows) =
    (List.filterMap publish) '' observations
      (connect client (attempts direct scope true)) (c, history) := by
  have correct : Correct (routed owner writes) scope :=
    routed_correct owner (fun _ => writes_correct _)
  have agreement : Set.EqOn ((routed owner writes).view rows) (direct.view history) scope :=
    fun {q} h => same q h
  apply Set.Subset.antisymm <;> apply projected_observations_connect_mono
  · exact attempts_refine correct (direct_correct _) agreement id
  · exact attempts_refine (direct_correct _) correct agreement.symm id

private theorem direct_quiet {x y : History} {loss : Bool}
    (tr : (attempts direct Set.univ loss).τSTr x y) : x = y := by
  induction tr with
  | refl => rfl
  | tail _ h ih =>
    change Set.EqOn _ _ Set.univ at h
    exact ih.trans (funext fun q => h (Set.mem_univ q))

/-- Allowing only loss before execution rules out a later terminal read,
even with arbitrary private steps before and between the two attempts. -/
public theorem lost_resolution_read (history : History) (q : Key) (d : Outcome)
    (pending : history.read q = .pending) :
    let events : List (Call × Option Reply) :=
      [(.resolve q d, none), (.read q, some (.observed (.terminal d)))]
    events ∈ observations (attempts direct Set.univ true) history ∧
      events ∉ observations (attempts direct Set.univ false) history := by
  let updated := (history.resolve q d).2
  have terminal : updated.read q = .terminal d := by
    simp only [updated, History.read_resolve, pending]
  constructor
  · refine ⟨updated, .stepL (s2 := updated)
      (.single ⟨Set.mem_univ _, .inr ⟨.inr ⟨rfl, rfl⟩, rfl⟩⟩)
      (.stepL (s2 := updated) (.single ⟨Set.mem_univ _, .inr ⟨.inl ?_, rfl⟩⟩) (.refl _ _))⟩
    exact congrArg (fun o => some (Reply.observed o)) terminal.symm
  · rintro ⟨finish, tr⟩
    obtain ⟨mid, first, rest⟩ := (observes_cons _ _ _ _ _).mp tr
    obtain ⟨x, y, before, ⟨_, effect⟩, after⟩ := (visible_step_iff _ _ _ _).mp first
    have unchanged : y = x := by
      rcases effect with ⟨_, eq⟩ | ⟨h | ⟨h, _⟩, _⟩
      · exact eq
      · cases h
      · cases h
    obtain ⟨_, second, _⟩ := (observes_cons _ _ _ _ _).mp rest
    obtain ⟨z, _, quiet, ⟨_, result⟩, _⟩ := (visible_step_iff _ _ _ _).mp second
    have eq : history = z :=
      (direct_quiet before).trans (unchanged.symm.trans
        ((direct_quiet after).trans (direct_quiet quiet)))
    rcases result with ⟨h, _⟩ | ⟨h | ⟨h, _⟩, _⟩
    · cases h
    · change some (Reply.observed (.terminal d)) = some (.observed (z.read q)) at h
      rw [← eq, pending] at h
      cases h
    · cases h

/-- Interrupt the caller immediately before issuing a resolution or after
receiving its first-commit reply. Use the same error at either boundary. -/
public def interrupt (store : Store) (k : Key) (d : Outcome) (applied : Bool)
    (cause : IO.Error) : IO ResolveResult := do
  if applied then
    let reply ← store.resolve k d
    if reply != .committed then return reply
  throw cause

/-- Read before retrying, then check a changed proposal and read again. -/
public def retryAfterRestart (store : Store) (k : Key) (d other : Outcome) :
    IO (Observation × ResolveResult × ResolveResult × Observation) := do
  let before ← store.read k
  let exactReply ← store.resolve k d
  let changed ← store.resolve k other
  return (before, exactReply, changed, ← store.read k)

local notation "World" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

open Hydra.WP Std.WP

private theorem runProbe {store : Store} {k : Key} {d other : Outcome}
    {u a b c v : World} {seen last : Observation} {r next : ResolveResult}
    (initialRead : store.read k u = .ok seen a) (repeated : store.resolve k d a = .ok r b)
    (changed : store.resolve k other b = .ok next c) (terminalRead : store.read k c = .ok last v) :
    retryAfterRestart store k d other u = .ok (seen, r, next, last) v := by
  unfold retryAfterRestart
  rw [EIO.bind_of_ok _ initialRead, EIO.bind_of_ok _ repeated,
    EIO.bind_of_ok _ changed, EIO.bind_of_ok _ terminalRead]
  apply Triple.ok_of
  vcgen

end

/-- The four consecutive callbacks on the reopened handle, starting at
the retained history of this provider. -/
public def Reopened (engine : Persistence.Sql.Engine) (reopened : Store)
    (retained : History) (k : Key) (d other : Outcome) (u v : World) : Prop :=
  let act := Persistence.Sql.basic engine
  let again := act retained (.resolve k d)
  let changed := act again.2 (.resolve k other)
  ∃ a b c r otherReply,
    reopened.read k u = .ok (retained.read k) a ∧
    again.1 = .resolved r ∧ reopened.resolve k d a = .ok r b ∧
    changed.1 = .resolved otherReply ∧ reopened.resolve k other b = .ok otherReply c ∧
    reopened.read k c = .ok (changed.2.read k) v

/-- Interpret consecutive callbacks in one retained history. The caller
may reopen a different handle. There is no intervening write to this key.
Each transaction's answer belongs to its own read or comparison. -/
public def Restart (engine : Persistence.Sql.Engine) (original reopened : Store)
    (initial : History) (k : Key) (d other : Outcome) (applied : Bool)
    (s u v : World) : Prop :=
  let act := Persistence.Sql.basic engine
  let first := act initial (.resolve k d)
  let retained := if applied then first.2 else initial
  (applied = true → ∃ t result, first.1 = .resolved result ∧
    original.resolve k d s = .ok result t) ∧
  Reopened engine reopened retained k d other u v

/-- Either engine gives the same error and the same four observations
for a given interruption point. Only the post-commit case needs a policy
that allows an unanswered effect in the observed resolution/read prefix. -/
public theorem Restart.observed {engine : Persistence.Sql.Engine} {original reopened : Store}
    {initial : History} {k : Key} {d other : Outcome} {applied : Bool} {s u v : World}
    (calls : Restart engine original reopened initial k d other applied s u v)
    (pending : initial.read k = .pending) (different : other ≠ d) (cause : IO.Error) :
    let seen := if applied then Observation.terminal d else .pending
    let receipt := if applied then ResolveResult.alreadyCommitted else .committed
    (∃ t, interrupt original k d applied cause s = .error cause t) ∧
    retryAfterRestart reopened k d other u = .ok (seen, receipt, .conflict, .terminal d) v ∧
    (∀ loss, [(.resolve k d, none), (.read k, some (.observed seen))] ∈
      observations (attempts direct Set.univ loss) initial ↔ (applied → loss)) := by
  intro seen receipt
  unfold Restart Reopened at calls
  rw [Persistence.Sql.basic_step] at calls
  obtain ⟨first, a, b, c, r, otherReply, read, exactReply, repeated, comparison, changed, final⟩ := calls
  have committed : initial.resolve k d = (.committed, Function.update initial k (.terminal d)) := by
    simp [History.resolve, pending]
  have recorded : History.read (Function.update initial k (.terminal d)) k = .terminal d := by
    exact Function.update_self ..
  have classification : r = receipt ∧ otherReply = .conflict ∧
      reopened.read k u = .ok seen a ∧ reopened.read k c = .ok (.terminal d) v := by
    cases applied <;>
      simp [step, Prod.map, History.resolve, recorded, pending, different, receipt, seen]
        at exactReply comparison read final ⊢ <;>
      exact ⟨exactReply.symm, comparison.symm, read, final⟩
  obtain ⟨rfl, rfl, initialRead, terminalRead⟩ := classification
  refine ⟨?_, ?_, ?_⟩
  · cases applied with
    | false =>
      refine ⟨s, ?_⟩
      open Hydra.WP Std.WP in
      have : interrupt original k d false cause s = .error cause s := by
        set_option experimental.vcgen true in
        apply Triple.error_of
        unfold interrupt
        vcgen
      exact this
    | true =>
      obtain ⟨t, result, eq, call⟩ := first rfl
      simp [step, committed] at eq
      subst result
      refine ⟨t, ?_⟩
      unfold interrupt
      simp only [↓reduceIte]
      rw [Hydra.WP.EIO.bind_of_ok _ call]
      open Hydra.WP Std.WP in
      have : (if ResolveResult.committed != ResolveResult.committed then pure ResolveResult.committed else throw cause : IO ResolveResult) t = .error cause t := by
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        set_option experimental.vcgen true in
        apply Triple.error_of
        vcgen
      exact this
  · exact runProbe initialRead repeated changed terminalRead
  · intro loss
    cases applied with
    | true =>
      obtain ⟨allowed, excluded⟩ := lost_resolution_read initial k d pending
      cases loss
      · exact ⟨fun h => (excluded h).elim, fun h => by cases h rfl⟩
      · exact ⟨fun _ _ => rfl, fun _ => allowed⟩
    | false =>
      refine ⟨fun _ h => (by cases h), fun _ => ⟨initial, ?_⟩⟩
      refine .stepL (s2 := initial) (.single ⟨Set.mem_univ _, .inl ⟨rfl, rfl⟩⟩)
        (.stepL (s2 := initial) (.single ⟨Set.mem_univ _, .inr ⟨.inl ?_, rfl⟩⟩) (.refl _ _))
      exact congrArg (fun o => some (Reply.observed o)) pending.symm

/-- The two providers need only agree on pending status for this key.
With consecutive effects, the four cold observations agree exactly when
the interruption falls on the same side of the first commit. -/
public theorem Restart.paired {x y x' y' : Store} {h h' : History} {k : Key}
    {d other : Outcome} {left right : Bool} {s u v s' u' v' : World}
    (one : Restart .sqlite x y h k d other left s u v)
    (two : Restart .postgres x' y' h' k d other right s' u' v')
    (pending : h.read k = .pending) (pending' : h'.read k = .pending)
    (different : other ≠ d) (cause : IO.Error) :
    (∃ t, interrupt x k d left cause s = .error cause t) ∧
    (∃ t, interrupt x' k d right cause s' = .error cause t) ∧
    ((∃ result, retryAfterRestart y k d other u = .ok result v ∧
      retryAfterRestart y' k d other u' = .ok result v') ↔ left = right) := by
  obtain ⟨lost, a, _⟩ := one.observed pending different cause
  obtain ⟨lost', b, _⟩ := two.observed pending' different cause
  refine ⟨lost, lost', ?_⟩
  rw [a, b]
  cases left <;> cases right <;> simp

/-- The original attempt and an optional peer use two handles to the same
generation in one authority. The second comparison follows the interruption
and precedes the reopen. No other effects intervene on this generation. -/
public def PeerRestart (engine : Persistence.Sql.Engine) (original peer reopened : Store)
    (initial : History) (k : Key) (d other : Outcome) (applied : Bool) (proposal : Option Outcome)
    (s t w u v : World) : Prop :=
  let act := Persistence.Sql.basic engine
  let first := act initial (.resolve k d)
  let prior := if applied then first.2 else initial
  let retained := match proposal with
    | none => prior
    | some p => (act prior (.resolve k p)).2
  (if applied then ∃ r, first.1 = .resolved r ∧ original.resolve k d s = .ok r t else s = t) ∧
  (match proposal with
   | none => t = w
   | some p => ∃ r, (act prior (.resolve k p)).1 = .resolved r ∧ peer.resolve k p t = .ok r w) ∧
  Reopened engine reopened retained k d other u v

namespace PeerRestart

/-- A committed original survives a later comparison. Without it the peer
can decide the generation. Without either effect the generation is pending. -/
public def retained (d : Outcome) (applied : Bool) (proposal : Option Outcome) : Option Outcome :=
  if applied then some d else proposal

private def observeDecision : Option Outcome → Observation
  | none => .pending
  | some d => .terminal d

/-- The first read, both comparison receipts and the final read. -/
public def answers (d other : Outcome) (decision : Option Outcome) :
    Observation × ResolveResult × ResolveResult × Observation :=
  let final := decision.getD d
  (observeDecision decision,
    if decision.isNone then .committed else if d = final then .alreadyCommitted else .conflict,
    if other = final then .alreadyCommitted else .conflict, .terminal final)

private theorem probe {engine : Persistence.Sql.Engine} {store : Store} {h : History} {k : Key}
    {d other : Outcome} {u v : World} {decision : Option Outcome}
    (calls : Reopened engine store h k d other u v)
    (seen : h.read k = observeDecision decision) :
    retryAfterRestart store k d other u = .ok (answers d other decision) v := by
  unfold Reopened at calls
  rw [Persistence.Sql.basic_step] at calls
  obtain ⟨a, b, c, r, next, read, one, exactCall, two, changedCall, last⟩ := calls
  have recorded : History.read (Function.update h k (.terminal d)) k = .terminal d :=
    Function.update_self ..
  rw [runProbe read exactCall changedCall last]
  cases decision <;>
    simp [observeDecision, step, History.resolve, seen, recorded, answers] at one two seen ⊢ <;>
    exact ⟨one.symm, two.symm⟩

/-- The peer's own receipt can distinguish who committed, even when
the four observations of the recovering caller cannot. -/
public theorem observed {engine : Persistence.Sql.Engine} {x peer y : Store} {h : History} {k : Key}
    {d other : Outcome} {applied : Bool} {proposal : Option Outcome} {s t w u v : World}
    (calls : PeerRestart engine x peer y h k d other applied proposal s t w u v)
    (pending : h.read k = .pending) (cause : IO.Error) :
    interrupt x k d applied cause s = .error cause t ∧
    (∀ p ∈ proposal, peer.resolve k p t = .ok
      (if applied then if p = d then .alreadyCommitted else .conflict else .committed) w) ∧
    retryAfterRestart y k d other u = .ok (answers d other (retained d applied proposal)) v := by
  unfold PeerRestart at calls
  rw [Persistence.Sql.basic_step] at calls
  obtain ⟨first, second, rest⟩ := calls
  have recorded : History.read (Function.update h k (.terminal d)) k = .terminal d :=
    Function.update_self ..
  refine ⟨?_, ?_, probe rest ?_⟩
  · cases applied with
    | false =>
      simp at first; subst t
      open Hydra.WP Std.WP in
      have : interrupt x k d false cause s = .error cause s := by
        set_option experimental.vcgen true in
        apply Triple.error_of
        unfold interrupt
        vcgen
      exact this
    | true =>
      simp [step, History.resolve, pending] at first
      unfold interrupt
      simp only [↓reduceIte]
      rw [Hydra.WP.EIO.bind_of_ok _ first]
      open Hydra.WP Std.WP in
      have : (if ResolveResult.committed != ResolveResult.committed then pure ResolveResult.committed else throw cause : IO ResolveResult) t = .error cause t := by
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        set_option experimental.vcgen true in
        apply Triple.error_of
        vcgen
      exact this
  · rintro p rfl
    cases applied <;> simpa [step, History.resolve, pending, recorded] using second
  · cases applied <;> cases proposal <;>
      simp [step, History.resolve, pending, recorded, retained, observeDecision]
    exact Function.update_self ..

/-- Compare only the recovering caller. The two services keep independent
histories and need agree initially only on this pending key. Identical cold
answers characterize the retained decision, even with different peer calls. -/
public theorem paired {x peer y x' peer' y' : Store} {h h' : History} {k : Key}
    {d other : Outcome} {left right : Bool} {p q : Option Outcome}
    {s t w u v s' t' w' u' v' : World}
    (one : PeerRestart .sqlite x peer y h k d other left p s t w u v)
    (two : PeerRestart .postgres x' peer' y' h' k d other right q s' t' w' u' v')
    (pending : h.read k = .pending) (pending' : h'.read k = .pending) (cause : IO.Error) :
    interrupt x k d left cause s = .error cause t ∧
    interrupt x' k d right cause s' = .error cause t' ∧
    ((∃ result, retryAfterRestart y k d other u = .ok result v ∧
      retryAfterRestart y' k d other u' = .ok result v') ↔
        retained d left p = retained d right q) := by
  obtain ⟨lost, _, a⟩ := one.observed pending cause
  obtain ⟨lost', _, b⟩ := two.observed pending' cause
  refine ⟨lost, lost', ?_⟩
  rw [a, b]
  constructor
  · rintro ⟨_, first, second⟩
    have same := congrArg Prod.fst ((EST.Out.ok.inj first).1.trans (EST.Out.ok.inj second).1.symm)
    change observeDecision (retained d left p) = observeDecision (retained d right q) at same
    have injective : Function.Injective observeDecision := by
      rintro (_ | p) (_ | q) eq <;> cases eq <;> rfl
    exact injective same
  · intro same
    rw [same]
    exact ⟨_, rfl, rfl⟩

end PeerRestart

end Hydra.BackendSubstitution.CompletionContext
