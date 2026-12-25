module

public import HydraCompletionApi.AuthorizedCompletion
public import HydraCompletionApi.GrantRecovery
public import HydraAuthority.CompletionJournal
public import HydraAuthority.GrantProposal
public import HydraSemantics.FencedCell
public import HydraSemantics.WithReceipts
public import HydraSemantics.TwoStageLedger
public import Mathlib.Logic.Relation
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.Completion
import all HydraAuthority.CompletionJournal

/-!
# Recoverable grant and authorized completion laws

Authority replacement, replay, step-transition, recovery, journal failover, and
superseded-attempt laws for authorized completion and recoverable grants.
-/

namespace Hydra.Completion.Authorized.State

/-- The first terminal commit requires precisely the pending assignment's authority. -/
public theorem resolve_commits_iff (state : State) (key : Key) (assignment : Assignment)
    (outcome : Outcome) :
    (state.resolve key assignment outcome).1 = .committed ↔
      state key = .pending (some assignment) := by
  cases atKey : state key with
  | unknown => simp [StateOf.resolve, atKey]
  | pending current =>
    by_cases eq : some assignment = current <;> simp [StateOf.resolve, atKey, eq, Ne.symm]
  | terminal assigned recorded =>
    by_cases eq : assignment = assigned <;> by_cases same : outcome = recorded <;>
      simp [StateOf.resolve, atKey, eq, same]

/-- A recorded decision recognizes exact replay and detects changed outcomes. -/
public theorem resolve_recorded (state : State) (key : Key) (assignment : Assignment)
    (recorded outcome : Outcome) (terminal : state key = .terminal assignment recorded) :
    state.resolve key assignment outcome =
      (if outcome = recorded then .alreadyCommitted else .conflict, state) := by
  simp [StateOf.resolve, terminal]

/-- After a replacement, the previous assignment cannot commit a first outcome. -/
public theorem stale_after_replacement (state : State) (key : Key) (assignment : Assignment)
    (current : state key = .pending (some assignment)) (outcome : Outcome) :
    let replacement := (state.assign key (some assignment)).2
    replacement.resolve key assignment outcome = (.stale, replacement) := by
  simp [StateOf.resolve, (assign_successor state key assignment current).2]

open Hydra.Semantics

/-- Reservation, assignment, and resolution are the transitions of this state. -/
public inductive Step : State → State → Prop where
  | reserve (state : State) (key : Key) : Step state (state.reserve key)
  | assign (state : State) (key : Key) (expected : Option Assignment) :
    Step state (state.assign key expected).2
  | resolve (state : State) (key : Key) (assignment : Assignment) (outcome : Outcome) :
    Step state (state.resolve key assignment outcome).2

public theorem Step.assignmentCount_le {before after : State} (step : Step before after)
    (key : Key) : assignmentCount before key ≤ assignmentCount after key := by
  cases step with
  | reserve target =>
    cases atKey : before target <;> by_cases same : key = target <;>
      simp [StateOf.reserve, atKey, same, StateOf.assignmentCount, EntryOf.assignment, Function.update_of_ne]
  | assign target expected =>
    unfold State.assign StateOf.assign; split
    · rename_i current _; split
      · by_cases same : key = target
        · subst target; cases current <;> simp [StateOf.assignmentCount, ‹_›, EntryOf.assignment]
        · simp [StateOf.assignmentCount, Function.update_of_ne same]
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  | resolve target assignment outcome =>
    cases atKey : before target <;> simp [StateOf.resolve, atKey]
    · split
      · rename_i cur h; subst cur
        by_cases same : key = target <;>
          simp [StateOf.assignmentCount, atKey, same, Function.update_of_ne, EntryOf.assignment]
      · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _

/-- Assignment authority for one generation embeds into `FencedHom` via `assignmentCount`. -/
@[expose] public def assignmentHom (key : Key) : FencedCell.FencedHom State where
  epoch s := assignmentCount s key
  step := Step
  mono step := step.assignmentCount_le key

/-- Every finite authority history preserves or advances the assignment count of each generation. -/
public theorem assignmentCount_le_of_steps {before after : State}
    (steps : Relation.ReflTransGen Step before after) (key : Key) :
    assignmentCount before key ≤ assignmentCount after key :=
  (assignmentHom key).epoch_le_of_steps steps

/-- A superseded assignment stays stale through every later finite history for
the same generation, including when the later assignment has committed. -/
public theorem stale_through_steps {before after : State}
    (steps : Relation.ReflTransGen Step before after) (key : Key) {previous current : Assignment}
    (assigned : (before key).assignment = some current) (superseded : previous < current)
    (outcome : Outcome) : after.resolve key previous outcome = (.stale, after) := by
  have bound := (assignmentHom key).lt_of_handoff
    (show previous.succ < assignmentCount before key by simp [StateOf.assignmentCount, assigned, Nat.succ_lt_succ superseded]) steps
  cases recorded : (after key).assignment with
  | none => simp [assignmentHom, State.assignmentCount, StateOf.assignmentCount, recorded] at bound
  | some latest =>
    simp only [assignmentHom, State.assignmentCount, StateOf.assignmentCount, recorded] at bound
    exact resolve_stale after key previous outcome (fun unk => by simp [unk, EntryOf.assignment] at recorded)
      (by simpa [recorded] using Nat.ne_of_lt (Nat.lt_of_succ_lt_succ bound))

/-- Every finite authority history preserves all caller-observable terminal decisions. -/
public theorem decisions_subset_steps {before after : State}
    (steps : Relation.ReflTransGen Step before after) :
    before.history.decisions ⊆ after.history.decisions := by
  induction steps with
  | refl => exact Set.Subset.rfl
  | @tail b _ prev step ih =>
    refine ih.trans ?_
    cases step with
    | reserve key => rw [history_reserve]; exact HistoryOf.decisions_subset_reserve _ key
    | assign => rw [history_assign]
    | resolve key assignment outcome =>
      have h := congrArg Prod.snd (resolve_history b key assignment outcome)
      dsimp only at h; split at h <;> rw [h]
      exact HistoryOf.decisions_subset_resolve _ key outcome

/-- Project terminal decisions to a `WithReceipts.Map`. -/
@[expose] public def receipts (state : State) : WithReceipts.Map Key Assignment Outcome :=
  fun key => match state key with
    | .terminal assignment outcome => some ⟨assignment, outcome⟩
    | _ => none

private theorem receipts_update {s : State} {key : Key} (target : Key) {rec entry}
    (h : receipts s key = some rec) (nt : ∀ a o, s target ≠ .terminal a o) :
    receipts (Function.update s target entry) key = some rec := by
  have diff : key ≠ target := by
    rintro rfl
    cases atK : s key <;> simp [receipts, atK] at h
    exact nt _ _ atK
  simpa [receipts, Function.update_of_ne diff] using h

/-- The authorized completion state machine preserves every recorded terminal receipt. -/
@[expose] public def receiptsHom : WithReceipts.Hom State Key Assignment Outcome where
  records := receipts
  step := Step
  preserves {before after} step key rec h := by
    cases step with
    | reserve target =>
      cases atTarget : before target <;> simp [StateOf.reserve, atTarget] at h ⊢ <;>
        first | exact h | exact receipts_update target h (by simp [atTarget])
    | assign target expected =>
      cases atTarget : before target <;> simp [StateOf.assign, atTarget] at h ⊢ <;>
        first | exact h | (split <;> first | exact h | exact receipts_update target h (by simp [atTarget]))
    | resolve target assignment outcome =>
      cases atTarget : before target <;> simp [StateOf.resolve, atTarget] at h ⊢ <;>
        first | exact h |
          (split <;> (try split) <;> first | exact h | exact receipts_update target h (by simp [atTarget]))

/-- A recorded terminal assignment and outcome survive any finite sequence of steps. -/
public theorem terminal_survives_steps {before after : State}
    (steps : Relation.ReflTransGen Step before after) {key : Key}
    {assignment : Assignment} {outcome : Outcome}
    (recorded : before key = .terminal assignment outcome) :
    after key = .terminal assignment outcome := by
  have h' := receiptsHom.record_survives_steps steps (show before.receipts key = some ⟨assignment, outcome⟩ by simp [receipts, recorded])
  change after.receipts key = some ⟨assignment, outcome⟩ at h'
  cases atKey : after key <;> simp [receipts, atKey] at h'
  obtain ⟨rfl, rfl⟩ := h'; rfl

end Hydra.Completion.Authorized.State

namespace Hydra.Completion.GrantRecovery.State

open Authorized (Assignment)
open Hydra.Semantics

variable {OperationId Claimant Descriptor : Type*}

/-- Committed delivery occurrences are identified by generation and grant operation. -/
@[expose] public def occurrences (state : State OperationId Claimant Descriptor) :
    Set (Key × OperationId) :=
  { id | ∃ request assignment, state.records id = some ⟨request, .granted assignment⟩ }

/-- Authority selects the identities eligible for dispatch. A journal can
restrict these candidates to occurrences still awaiting acknowledgement. -/
@[expose] public def eligibleDispatches (state : State OperationId Claimant Descriptor) :
    Set (Key × OperationId) :=
  { id | ∃ dispatch, state.pendingDispatch id.1 = some dispatch ∧ dispatch.operation = id.2 }

/-- Polling a successful current grant produces a durable occurrence identity. -/
private theorem pending_dispatch_occurred (state : State OperationId Claimant Descriptor) (key : Key)
    (dispatch : Dispatch OperationId Claimant Descriptor)
    (pending : state.pendingDispatch key = some dispatch) :
    (key, dispatch.operation) ∈ state.occurrences := by
  unfold State.pendingDispatch StateOf.pendingDispatch StateOf.currentRecord at pending
  rcases hauth : state.authority key with _ | cur | _ <;> simp [hauth] at pending
  cases cur with
  | none => simp at pending
  | some assignment =>
    rcases hlatest : state.latest key with _ | op <;> simp [hlatest] at pending
    rcases hrec : state.records (key, op) with _ | ⟨req, rec⟩ <;> simp [hrec] at pending
    cases rec <;> simp at pending
    obtain ⟨_, rfl⟩ := pending; exact ⟨req, _, hrec⟩

/-- A currently eligible dispatch is a candidate exactly while its occurrence
awaits acknowledgement. Authority is checked again at the effect. -/
public theorem pending_dispatch_candidate_iff (state : State OperationId Claimant Descriptor)
    (journal : TwoStageLedger.Journal (Key × OperationId)) (known : journal.occurred = state.occurrences)
    (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
    (pending : state.pendingDispatch key = some dispatch) :
    (key, dispatch.operation) ∈ journal.candidates state.eligibleDispatches ↔
      (key, dispatch.operation) ∉ journal.acknowledged := by
  have occurred := pending_dispatch_occurred state key dispatch pending
  have eligible : (key, dispatch.operation) ∈ state.eligibleDispatches := ⟨dispatch, pending, rfl⟩
  simp [TwoStageLedger.Journal.candidates, TwoStageLedger.Journal.pending, eligible, known, occurred]

section Steps

variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

/-- Reservation, grant, and resolution are the durable transitions. -/
public inductive Step : State OperationId Claimant Descriptor → State OperationId Claimant Descriptor → Prop
  /-- Create or retain a reservation. -/
  | reserve (state : State OperationId Claimant Descriptor) (key : Key) : Step state (state.reserve key)
  /-- Request a grant or recover its original receipt. -/
  | grant (state : State OperationId Claimant Descriptor) (key : Key)
      (operation : OperationId) (request : Request Claimant Descriptor) :
    Step state (state.grant key operation request).2
  /-- Propose or replay a terminal decision. -/
  | resolve (state : State OperationId Claimant Descriptor) (key : Key)
      (claimant : Claimant) (assignment : Assignment) (outcome : Outcome) :
    Step state (state.resolve key claimant assignment outcome).2

/-- A finite history projects to a finite authority history, omitting steps
whose effect is only to read or reject a recorded operation. -/
public theorem authority_steps {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) :
    Relation.ReflTransGen Authorized.State.Step before.authority after.authority := by
  induction steps with
  | refl => exact .refl
  | tail _ step ih =>
    refine ih.trans ?_
    cases step with
    | reserve key => exact .single (.reserve _ key)
    | grant key _ request =>
      unfold State.grant StateOf.grant; split
      · exact .single (.assign _ key request.expected)
      · exact .refl
    | resolve key _ assignment outcome =>
      unfold State.resolve StateOf.resolve; split
      · exact .refl
      · split
        · exact .single (.resolve _ key assignment outcome)
        · exact .refl

/-- Finite-step receipt preservation witness for recoverable grant states. -/
@[expose] public def receiptsHom :
    WithReceipts.Hom (State OperationId Claimant Descriptor) (Key × OperationId)
      (Request Claimant Descriptor) Receipt where
  records := StateOf.records
  step := Step
  preserves {before after} step op record recorded := by
    cases step with
    | reserve => exact recorded
    | grant key operation request =>
      unfold State.grant StateOf.grant; split
      · rename_i fresh
        simpa [StateOf.remember, WithReceipts.updateKey, show op ≠ (key, operation) from
          fun same => by rw [same, fresh] at recorded; contradiction] using recorded
      · exact recorded
    | resolve =>
      unfold State.resolve StateOf.resolve; split
      · exact recorded
      · split <;> exact recorded

/-- A receipt and its immutable request survive every subsequent finite history. -/
public theorem records_survive_steps {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) {op : Key × OperationId}
    {record : Record Claimant Descriptor} (recorded : before.records op = some record) :
    after.records op = some record :=
  receiptsHom.record_survives_steps steps recorded

/-- A successful observation of an operation's classification survives every
subsequent finite history. -/
public theorem lookupGrantReceipt_survives_steps {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) (key : Key) (operation : OperationId)
    (request : Request Claimant Descriptor) {result : Result}
    (observed : before.lookupGrantReceipt key operation request = some result) :
    after.lookupGrantReceipt key operation request = some result := by
  cases stored : before.records (key, operation) with
  | none => simp [StateOf.lookupGrantReceipt, stored] at observed
  | some _ => simpa [StateOf.lookupGrantReceipt, records_survive_steps steps stored, stored] using observed

public theorem authority_resolve_assignment (authority : Authorized.State) (key other : Key)
    (assignment : Assignment) (outcome : Outcome) :
    ((authority.resolve key assignment outcome).2 other).assignment = (authority other).assignment := by
  cases atKey : authority key with
  | unknown => simp [Authorized.StateOf.resolve, atKey]
  | pending current =>
    by_cases authorized : some assignment = current
    · subst authorized; by_cases same : other = key <;>
        simp [Authorized.StateOf.resolve, atKey, same, Function.update_of_ne, Authorized.EntryOf.assignment]
    · simp [Authorized.StateOf.resolve, atKey, authorized]
  | terminal assigned _ =>
    by_cases same : assignment = assigned <;> simp [Authorized.StateOf.resolve, atKey, same]

public theorem authority_reserve_assignment (authority : Authorized.State) (key other : Key) :
    ((authority.reserve key) other).assignment = (authority other).assignment := by
  cases atKey : authority key <;> by_cases same : other = key <;>
    simp [Authorized.StateOf.reserve, atKey, same, Function.update_of_ne, Authorized.EntryOf.assignment]

/-- Every assigned generation has a recoverable operation record for that assignment,
including after the generation becomes terminal. -/
@[expose] public def Recoverable (state : State OperationId Claimant Descriptor) : Prop :=
  ∀ key assignment, (state.authority key).assignment = some assignment →
    ∃ operation request,
      state.latest key = some operation ∧
        state.records (key, operation) = some ⟨request, .granted assignment⟩

private def Linked (state : State OperationId Claimant Descriptor) : Prop :=
  ∀ key assignment, (state.authority key).assignment = some assignment ↔
    ∃ operation request,
      state.latest key = some operation ∧
        state.records (key, operation) = some ⟨request, .granted assignment⟩

private theorem Step.linked {before after : State OperationId Claimant Descriptor}
    (step : Step before after) (h : before.Linked) : after.Linked := by
  cases step with
  | reserve => exact fun k a => by simpa [StateOf.reserve, authority_reserve_assignment] using h k a
  | resolve =>
    intro k a; unfold State.resolve StateOf.resolve; split
    · exact h k a
    · split
      · simpa [authority_resolve_assignment] using h k a
      · exact h k a
  | grant target fresh request =>
    cases existing : before.records (target, fresh) with
    | some _ => simpa [StateOf.grant, existing] using h
    | none =>
      intro other assignment
      have keep := receiptsHom.preserves (Step.grant before target fresh request)
      have entry := authority_assign_entry before.authority target other request.expected
      cases decision : (before.authority.assign target request.expected).1 with
      | none =>
        simp only [StateOf.grant, existing, StateOf.remember, Prod.map, id_eq, entry, decision,
          Option.elim_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ite_self]
        refine ⟨fun assigned => ?_, fun ⟨op, req, latest, rec⟩ => ?_⟩
        · obtain ⟨op, req, latest, rec⟩ := (h other assignment).mp assigned
          exact ⟨op, req, latest, by simpa [receiptsHom, StateOf.grant, existing, StateOf.remember, decision] using keep _ _ rec⟩
        · by_cases eq : (other, op) = (target, fresh)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq; simp [WithReceipts.updateKey] at rec
          · simp [WithReceipts.updateKey, eq] at rec
            exact (h other assignment).mpr ⟨op, req, latest, rec⟩
      | some granted =>
        by_cases same : other = target
        · subst other
          simp only [StateOf.grant, existing, StateOf.remember, Prod.map, id_eq, entry, decision,
            Authorized.EntryOf.assignment, ↓reduceIte, Option.isSome_some]
          refine ⟨fun assigned => ?_, fun ⟨op, req, latest, rec⟩ => ?_⟩
          · have : granted = assignment := by simpa using assigned
            subst assignment
            exact ⟨fresh, request, by simp, by simp [WithReceipts.updateKey]⟩
          · simp at latest; subst op; simp [WithReceipts.updateKey] at rec; exact congrArg some rec.2
        · simp only [StateOf.grant, existing, StateOf.remember, Prod.map, id_eq, entry, decision, same,
            ↓reduceIte, Option.isSome_some]
          refine ⟨fun assigned => ?_, fun ⟨op, req, latest, rec⟩ => ?_⟩
          · obtain ⟨op, req, latest, rec⟩ := (h other assignment).mp assigned
            exact ⟨op, req, by simp [latest],
              by simpa [receiptsHom, StateOf.grant, existing, StateOf.remember, decision] using keep _ _ rec⟩
          · simp [WithReceipts.updateKey, same] at rec
            exact (h other assignment).mpr ⟨op, req, latest, rec⟩

private theorem linked_of_steps {state : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step empty state) : state.Linked := by
  induction steps with
  | refl => intro _ _; simp [StateOf.empty, Authorized.StateOf.empty, Authorized.EntryOf.assignment]
  | tail _ step ih => exact step.linked ih

public theorem recoverable_of_steps {state : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step empty state) : state.Recoverable :=
  fun key assignment => (linked_of_steps steps key assignment).mp

/-- The latest grant recovers precisely the current assignment, including
after resolution. An earlier grant by the same claimant need not agree. -/
public theorem assigned_iff {Op Worker Work : Type*}
    [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]
    {s : State Op Worker Work}
    (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) (a : Assignment) :
    (s.authority k).assignment = some a ↔ ∃ op req,
      s.latest k = some op ∧ s.records (k, op) = some ⟨req, .granted a⟩ :=
  linked_of_steps steps k a

/-- After any finite history from empty, a current pending assignment has a
dispatch derived from its original operation receipt. -/
public theorem pending_dispatch_of_steps {state : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step empty state) (key : Key) (assignment : Assignment)
    (pending : state.authority key = .pending (some assignment)) :
    ∃ operation request,
      state.records (key, operation) = some ⟨request, .granted assignment⟩ ∧
      state.pendingDispatch key = some ⟨operation, request.claimant, assignment, request.descriptor⟩ := by
  obtain ⟨operation, request, latest, recorded⟩ := recoverable_of_steps steps key assignment (by
    simp [pending, Authorized.EntryOf.assignment])
  exact ⟨operation, request, recorded, by simp [StateOf.pendingDispatch, pending, StateOf.currentRecord, latest, recorded]⟩

/-- A superseded worker can recover its original successful receipt without
regaining the ability to commit a terminal decision. -/
public theorem replay_superseded {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) (key : Key) (operation : OperationId)
    (request : Request Claimant Descriptor) (outcome : Outcome) {old newer : Assignment}
    (recorded : before.records (key, operation) = some ⟨request, .granted old⟩)
    (assigned : (before.authority key).assignment = some newer) (superseded : old < newer) :
    after.grant key operation request = (.recorded (.granted old), after) ∧
    after.resolve key request.claimant old outcome = (.stale, after) := by
  refine ⟨replay after key operation request (.granted old) (records_survive_steps steps recorded), ?_⟩
  have stale := Authorized.State.stale_through_steps (authority_steps steps) key assigned superseded outcome
  cases entry : after.authority key with
  | unknown => have h := congrArg Prod.fst stale; simp [Authorized.StateOf.resolve, entry] at h
  | pending _ | terminal _ _ => simp only [StateOf.resolve, entry]; split <;> simp [stale]

end Steps

end Hydra.Completion.GrantRecovery.State

namespace Hydra.Completion.Journal

open Authorized (Assignment)
open GrantRecovery (Receipt Request State)

variable {OperationId Claimant Descriptor : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

public theorem Command.step (state : State OperationId Claimant Descriptor)
    (command : Command OperationId Claimant Descriptor) : State.Step state (command.run state).2 := by
  cases command <;> constructor

public theorem steps_of_replay (state : State OperationId Claimant Descriptor)
    (commands : List (Command OperationId Claimant Descriptor)) :
    Relation.ReflTransGen State.Step state (replayFrom state commands) := by
  induction commands generalizing state with
  | nil => exact .refl
  | cons head _ ih => exact .head (head.step state) (ih _)

/-- The suffix extends the history recovered from the prefix by legal steps. -/
public theorem steps_of_append (earlier later : Journal OperationId Claimant Descriptor) :
    Relation.ReflTransGen State.Step earlier.recover (recover (earlier ++ later)) := by
  simpa only [recover, replayFrom, JournalOf.recover, JournalOf.replayFrom_append] using
    steps_of_replay earlier.recover later

/-- Recovery yields the original descriptor for every current pending assignment. -/
public theorem pending_dispatch_of_recover (journal : Journal OperationId Claimant Descriptor)
    (key : Key) (assignment : Assignment)
    (pending : journal.recover.authority key = .pending (some assignment)) :
    ∃ (operation : OperationId) (request : Request Claimant Descriptor),
      journal.recover.records (key, operation) = some ⟨request, .granted assignment⟩ ∧
      journal.recover.pendingDispatch key =
        some ⟨operation, request.claimant, assignment, request.descriptor⟩ :=
  State.pending_dispatch_of_steps (steps_of_replay .empty journal) key assignment pending

end Hydra.Completion.Journal

namespace Hydra.GrantProposal.Recorded

open Hydra.Completion

variable {OperationId Claimant Descriptor Outcome : Type*}

/-- The completed comparison in a protected `GrantRecovery.StateOf` history.
No response at the grant caller is required. -/
public structure Issued (row : Recorded OperationId Claimant Descriptor)
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (before after : GrantRecovery.StateOf OperationId Claimant Descriptor Outcome) : Prop where
  /-- No earlier comparison used this key and operation. -/
  fresh : before.records (row.call.key, row.call.operation) = none
  /-- The authoritative comparison installed this assignment. -/
  compared : before.grant row.call.key row.call.operation row.call.request =
    (.recorded (.granted row.assignment), after)

/-- Backend-neutral transition relation on `GrantRecovery.StateOf` parameterized
over an arbitrary decidable outcome type. -/
public inductive Step [DecidableEq OperationId] [DecidableEq Claimant]
    [DecidableEq Descriptor] [DecidableEq Outcome] :
    GrantRecovery.StateOf OperationId Claimant Descriptor Outcome →
    GrantRecovery.StateOf OperationId Claimant Descriptor Outcome → Prop where
  /-- Create or retain a reservation. -/
  | reserve (state : GrantRecovery.StateOf OperationId Claimant Descriptor Outcome) (key : Key) :
    Step state (state.reserve key)
  /-- Request a grant or recover its original receipt. -/
  | grant (state : GrantRecovery.StateOf OperationId Claimant Descriptor Outcome) (key : Key)
      (operation : OperationId) (request : GrantRecovery.Request Claimant Descriptor) :
    Step state (state.grant key operation request).2
  /-- Propose or replay a terminal decision. -/
  | resolve (state : GrantRecovery.StateOf OperationId Claimant Descriptor Outcome) (key : Key)
      (claimant : Claimant) (assignment : Authorized.Assignment) (outcome : Outcome) :
    Step state (state.resolve key claimant assignment outcome).2

/-- Every `GrantRecovery.State.Step` embeds into the polymorphic `Step`. -/
public theorem Step.ofStateStep [DecidableEq OperationId] [DecidableEq Claimant]
    [DecidableEq Descriptor]
    {before after : GrantRecovery.State OperationId Claimant Descriptor}
    (step : GrantRecovery.State.Step before after) : Step before after := by
  cases step with
  | reserve k => exact .reserve before k
  | grant k op req => exact .grant before k op req
  | resolve k c a o => exact .resolve before k c a o

/-- Finite-step receipt preservation witness for `GrantRecovery.StateOf`. -/
@[expose] public def receiptsHom [DecidableEq OperationId] [DecidableEq Claimant]
    [DecidableEq Descriptor] [DecidableEq Outcome] :
    Hydra.Semantics.WithReceipts.Hom
      (GrantRecovery.StateOf OperationId Claimant Descriptor Outcome)
      (Key × OperationId)
      (GrantRecovery.Request Claimant Descriptor)
      GrantRecovery.Receipt where
  records := GrantRecovery.StateOf.records
  step := Step
  preserves {before after} step op record recorded := by
    cases step with
    | reserve => exact recorded
    | grant key operation request =>
      unfold GrantRecovery.StateOf.grant; split
      · rename_i fresh
        simpa [GrantRecovery.StateOf.remember, Hydra.Semantics.WithReceipts.updateKey,
          show op ≠ (key, operation) from
            fun same => by rw [same, fresh] at recorded; contradiction] using recorded
      · exact recorded
    | resolve =>
      unfold GrantRecovery.StateOf.resolve; split
      · exact recorded
      · split <;> exact recorded

/-- The dispatch already exists at the commit point. Across any finite
step-monotonic extension, the original record and exact replay survive. -/
public theorem Issued.recover [DecidableEq OperationId] [DecidableEq Claimant]
    [DecidableEq Descriptor] [DecidableEq Outcome]
    {row : Recorded OperationId Claimant Descriptor}
    {before after : GrantRecovery.StateOf OperationId Claimant Descriptor Outcome}
    (won : Issued row before after) :
    after.pendingDispatch row.call.key =
      some ⟨row.call.operation, row.call.request.claimant,
        row.assignment, row.call.request.descriptor⟩ ∧
    ∀ last, Relation.ReflTransGen Step after last →
      last.records (row.call.key, row.call.operation) =
        some ⟨row.call.request, .granted row.assignment⟩ ∧
      last.grant row.call.key row.call.operation row.call.request =
        (.recorded (.granted row.assignment), last) := by
  have record := before.fresh_grant_record _ _ row.call.request won.fresh
  have result := congrArg Prod.fst (before.fresh_grant_refines _ _ row.call.request won.fresh)
  rw [won.compared] at record result
  cases granted : (before.authority.assign row.call.key row.call.request.expected).1 with
  | none => simp [granted] at result
  | some a =>
    simp [granted] at result; subst a
    have dispatch := before.fresh_grant_dispatch _ _ _ _ won.fresh granted
    rw [won.compared] at dispatch
    exact ⟨dispatch, fun last path =>
      let kept := (receiptsHom (OperationId := OperationId) (Claimant := Claimant)
        (Descriptor := Descriptor) (Outcome := Outcome)).record_survives_steps path
        (by simpa [receiptsHom, granted] using record)
      ⟨kept, last.replay _ _ _ _ kept⟩⟩

end Hydra.GrantProposal.Recorded
