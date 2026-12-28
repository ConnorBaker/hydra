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

open Hydra.Semantics

variable {Outcome : Type*} [DecidableEq Outcome]

/-- The first terminal commit requires precisely the pending assignment's authority. -/
public theorem resolve_commits_iff (state : State Outcome) (key : Key) (assignment : Assignment)
    (outcome : Outcome) :
    (state.resolve key assignment outcome).1 = .committed ↔
      state key = .pending (some assignment) := by
  cases atKey : state key with
  | unknown => simp [State.resolve, atKey]
  | pending current =>
    by_cases eq : some assignment = current <;> simp [State.resolve, atKey, eq, Ne.symm]
  | terminal assigned recorded =>
    by_cases eq : assignment = assigned <;> by_cases same : outcome = recorded <;>
      simp [State.resolve, atKey, eq, same]

/-- A recorded decision recognizes exact replay and detects changed outcomes. -/
public theorem resolve_recorded (state : State Outcome) (key : Key) (assignment : Assignment)
    (recorded outcome : Outcome) (terminal : state key = .terminal assignment recorded) :
    state.resolve key assignment outcome =
      (if outcome = recorded then .alreadyCommitted else .conflict, state) := by
  simp [State.resolve, terminal]

/-- After a replacement, the previous assignment cannot commit a first outcome. -/
public theorem stale_after_replacement (state : State Outcome) (key : Key) (assignment : Assignment)
    (current : state key = .pending (some assignment)) (outcome : Outcome) :
    let replacement := (state.assign key (some assignment)).2
    replacement.resolve key assignment outcome = (.stale, replacement) := by
  simp [State.resolve, (assign_successor state key assignment current).2]

public theorem Step.assignmentCount_le {before after : State Outcome} (step : Step before after)
    (key : Key) : assignmentCount before key ≤ assignmentCount after key := by
  cases step with
  | reserve target =>
    cases atKey : before target <;> by_cases same : key = target <;>
      simp [State.reserve, atKey, same, State.assignmentCount, Entry.assignment, Function.update_of_ne]
  | assign target expected =>
    unfold State.assign; split
    · rename_i current _; split
      · by_cases same : key = target
        · subst target; cases current <;> simp [State.assignmentCount, ‹_›, Entry.assignment]
        · simp [State.assignmentCount, Function.update_of_ne same]
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  | resolve target assignment outcome =>
    cases atKey : before target <;> simp [State.resolve, atKey]
    · split
      · rename_i cur h; subst cur
        by_cases same : key = target <;>
          simp [State.assignmentCount, atKey, same, Function.update_of_ne, Entry.assignment]
      · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _

/-- Assignment authority for one generation embeds into `FencedHom` via `assignmentCount`. -/
@[expose] public def assignmentHom (key : Key) : FencedCell.FencedHom (State Outcome) where
  epoch s := assignmentCount s key
  step := Step
  mono step := step.assignmentCount_le key

/-- Every finite authority history preserves or advances the assignment count of each generation. -/
public theorem assignmentCount_le_of_steps {before after : State Outcome}
    (steps : Relation.ReflTransGen Step before after) (key : Key) :
    assignmentCount before key ≤ assignmentCount after key :=
  (assignmentHom (Outcome := Outcome) key).epoch_le_of_steps steps

/-- A superseded assignment stays stale through every later finite history for
the same generation, including when the later assignment has committed. -/
public theorem stale_through_steps {before after : State Outcome}
    (steps : Relation.ReflTransGen Step before after) (key : Key) {previous current : Assignment}
    (assigned : (before key).assignment = some current) (superseded : previous < current)
    (outcome : Outcome) : after.resolve key previous outcome = (.stale, after) := by
  have bound := (assignmentHom (Outcome := Outcome) key).lt_of_handoff
    (show previous.succ < assignmentCount before key by simp [State.assignmentCount, assigned, Nat.succ_lt_succ superseded]) steps
  cases recorded : (after key).assignment with
  | none => simp [assignmentHom, State.assignmentCount, recorded] at bound
  | some latest =>
    simp only [assignmentHom, State.assignmentCount, recorded] at bound
    exact resolve_stale after key previous outcome (fun unk => by simp [unk, Entry.assignment] at recorded)
      (by simpa [recorded] using Nat.ne_of_lt (Nat.lt_of_succ_lt_succ bound))

/-- Project terminal decisions to a `WithReceipts.Map`. -/
@[expose] public def receipts (state : State Outcome) : WithReceipts.Map Key Assignment Outcome :=
  fun key => match state key with
    | .terminal assignment outcome => some ⟨assignment, outcome⟩
    | _ => none

omit [DecidableEq Outcome] in
private theorem receipts_update {s : State Outcome} {key : Key} (target : Key) {rec entry}
    (h : receipts s key = some rec) (nt : ∀ a o, s target ≠ .terminal a o) :
    receipts (Function.update s target entry) key = some rec := by
  have diff : key ≠ target := by
    rintro rfl
    cases atK : s key <;> simp [receipts, atK] at h
    exact nt _ _ atK
  simpa [receipts, Function.update_of_ne diff] using h

/-- The authorized completion state machine preserves every recorded terminal receipt. -/
@[expose] public def receiptsHom : WithReceipts.Hom (State Outcome) Key Assignment Outcome where
  records := receipts
  step := Step
  preserves {before after} step key rec h := by
    cases step with
    | reserve target =>
      cases atTarget : before target <;> simp [State.reserve, atTarget] at h ⊢ <;>
        first | exact h | exact receipts_update target h (by simp [atTarget])
    | assign target expected =>
      cases atTarget : before target <;> simp [State.assign, atTarget] at h ⊢ <;>
        first | exact h | (split <;> first | exact h | exact receipts_update target h (by simp [atTarget]))
    | resolve target assignment outcome =>
      cases atTarget : before target <;> simp [State.resolve, atTarget] at h ⊢ <;>
        first | exact h | (split <;> (try split) <;> first | exact h | exact receipts_update target h (by simp [atTarget]))

/-- A recorded terminal assignment and outcome survive any finite sequence of steps. -/
public theorem terminal_survives_steps {before after : State Outcome}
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

variable {OperationId Claimant Descriptor Outcome : Type*}
  [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] [DecidableEq Outcome]

/-- Finite-step receipt preservation witness for `GrantRecovery.State`. -/
@[expose] public def receiptsHom :
    WithReceipts.Hom (State OperationId Claimant Descriptor Outcome) (Key × OperationId)
      (Request Claimant Descriptor) Receipt where
  records := State.records
  step := Step
  preserves {before after} step op record recorded := by
    cases step with
    | reserve => exact recorded
    | grant key operation request =>
      unfold State.grant; split <;> [skip; exact recorded]
      rename_i fresh
      simpa [State.remember, WithReceipts.updateKey, show op ≠ (key, operation) from
        fun same => by rw [same, fresh] at recorded; contradiction] using recorded
    | resolve => unfold State.resolve; repeat (split <;> try exact recorded)

/-- A receipt and its immutable request survive every subsequent finite history. -/
public theorem records_survive_steps {before after : State OperationId Claimant Descriptor Outcome}
    (steps : Relation.ReflTransGen Step before after) {op : Key × OperationId}
    {record : Record Claimant Descriptor} (recorded : before.records op = some record) :
    after.records op = some record :=
  receiptsHom.record_survives_steps steps recorded

/-- A successful observation of an operation's classification survives every
subsequent finite history. -/
public theorem lookupGrantReceipt_survives_steps {before after : State OperationId Claimant Descriptor Outcome}
    (steps : Relation.ReflTransGen Step before after) (key : Key) (operation : OperationId)
    (request : Request Claimant Descriptor) {result : Result}
    (observed : before.lookupGrantReceipt key operation request = some result) :
    after.lookupGrantReceipt key operation request = some result := by
  cases stored : before.records (key, operation) with
  | none => simp [State.lookupGrantReceipt, stored] at observed
  | some _ => simpa [State.lookupGrantReceipt, records_survive_steps steps stored, stored] using observed

open Authorized.State (assignmentCount assignmentCount_le_of_steps)

/-- A history that does not advance the assignment count preserves its latest operation. -/
public theorem same_latest {k : Key} {p q : State OperationId Claimant Descriptor Outcome}
    (steps : Relation.ReflTransGen Step p q)
    (same : assignmentCount p.authority k = assignmentCount q.authority k) :
    q.latest k = p.latest k := by
  induction steps with
  | refl => rfl
  | @tail before after prior step ih =>
    have eq := Nat.le_antisymm
      (assignmentCount_le_of_steps (authority_steps prior) k)
      ((assignmentCount_le_of_steps (authority_steps (.single step)) k).trans_eq same.symm)
    rw [← ih eq]
    have equal := eq.symm.trans same
    cases step with
    | reserve => rfl
    | resolve => unfold GrantRecovery.State.resolve; split <;> (try split) <;> rfl
    | grant target op req =>
      unfold GrantRecovery.State.grant at equal ⊢; split <;> try rfl
      rename_i fresh; simp only [fresh, Prod.map, id_eq, GrantRecovery.State.remember] at equal ⊢
      split <;> try rfl
      rename_i accepted; by_cases key : k = target <;> [subst target; exact ite_eq_right key]
      cases entry : before.authority k <;> simp [Authorized.State.assign, entry] at accepted
      rename_i current; split at accepted <;> [skip; contradiction]
      rename_i expected
      cases current <;> simp [Authorized.State.assignmentCount, Authorized.State.assign,
        entry, expected, Authorized.Entry.assignment] at equal

/-- Both the terminal entry and the identity of the operation that granted it
survive every finite extension. The initial state need not be reachable. -/
public theorem terminal_and_latest {s t : State OperationId Claimant Descriptor Outcome}
    {key : Key} {assignment : Assignment} {outcome : Outcome}
    (terminal : s.authority key = .terminal assignment outcome)
    (steps : Relation.ReflTransGen Step s t) :
    t.authority key = .terminal assignment outcome ∧ t.latest key = s.latest key := by
  have kept := Authorized.State.terminal_survives_steps (authority_steps steps) terminal
  exact ⟨kept, same_latest steps (by simp [assignmentCount, terminal, kept])⟩

public theorem authority_resolve_assignment (authority : Authorized.State Outcome) (key other : Key)
    (assignment : Assignment) (outcome : Outcome) :
    ((authority.resolve key assignment outcome).2 other).assignment = (authority other).assignment := by
  cases atKey : authority key with
  | unknown => simp [Authorized.State.resolve, atKey]
  | pending current =>
    by_cases authorized : some assignment = current
    · subst authorized; by_cases same : other = key <;>
        simp [Authorized.State.resolve, atKey, same, Function.update_of_ne, Authorized.Entry.assignment]
    · simp [Authorized.State.resolve, atKey, authorized]
  | terminal assigned _ =>
    by_cases same : assignment = assigned <;> simp [Authorized.State.resolve, atKey, same]

omit [DecidableEq Outcome] in
public theorem authority_reserve_assignment (authority : Authorized.State Outcome) (key other : Key) :
    ((authority.reserve key) other).assignment = (authority other).assignment := by
  cases atKey : authority key <;> by_cases same : other = key <;>
    simp [Authorized.State.reserve, atKey, same, Function.update_of_ne, Authorized.Entry.assignment]

/-- Every assigned generation has a recoverable operation record for that assignment,
including after the generation becomes terminal. -/
@[expose] public def Recoverable (state : State OperationId Claimant Descriptor Outcome) : Prop :=
  ∀ key assignment, (state.authority key).assignment = some assignment →
    ∃ operation request,
      state.latest key = some operation ∧
        state.records (key, operation) = some ⟨request, .granted assignment⟩

private def Linked (state : State OperationId Claimant Descriptor Outcome) : Prop :=
  ∀ key assignment, (state.authority key).assignment = some assignment ↔
    ∃ operation request,
      state.latest key = some operation ∧
        state.records (key, operation) = some ⟨request, .granted assignment⟩

private theorem Step.linked {before after : State OperationId Claimant Descriptor Outcome}
    (step : Step before after) (h : before.Linked) : after.Linked := by
  cases step with
  | reserve => exact fun k a => by simpa [State.reserve, authority_reserve_assignment] using h k a
  | resolve =>
    intro k a; unfold State.resolve
    split <;> [exact h k a; (split <;> [simpa [authority_resolve_assignment] using h k a; exact h k a])]
  | grant target fresh request =>
    cases existing : before.records (target, fresh) with
    | some _ => simpa [State.grant, existing] using h
    | none =>
      intro other assignment
      have keep := receiptsHom.preserves (State.Step.grant before target fresh request)
      have entry := authority_assign_entry before.authority target other request.expected
      cases decision : (before.authority.assign target request.expected).1 with
      | none =>
        simp only [State.grant, existing, State.remember, Prod.map, id_eq, entry, decision,
          Option.elim_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ite_self]
        refine ⟨fun assigned => ?_, fun ⟨op, req, latest, rec⟩ => ?_⟩
        · obtain ⟨op, req, latest, rec⟩ := (h other assignment).mp assigned
          exact ⟨op, req, latest, by simpa [receiptsHom, State.grant, existing, State.remember, decision] using keep _ _ rec⟩
        · by_cases eq : (other, op) = (target, fresh)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq; simp [WithReceipts.updateKey] at rec
          · simp [WithReceipts.updateKey, eq] at rec; exact (h other assignment).mpr ⟨op, req, latest, rec⟩
      | some granted =>
        by_cases same : other = target
        · subst other
          simp only [State.grant, existing, State.remember, Prod.map, id_eq, entry, decision,
            Authorized.Entry.assignment, ↓reduceIte, Option.isSome_some]
          refine ⟨fun assigned => ?_, fun ⟨op, req, latest, rec⟩ => ?_⟩
          · have : granted = assignment := by simpa using assigned
            subst assignment; exact ⟨fresh, request, by simp, by simp [WithReceipts.updateKey]⟩
          · simp at latest; subst op; simp [WithReceipts.updateKey] at rec; exact congrArg some rec.2
        · simp only [State.grant, existing, State.remember, Prod.map, id_eq, entry, decision, same,
            ↓reduceIte, Option.isSome_some]
          refine ⟨fun assigned => ?_, fun ⟨op, req, latest, rec⟩ => ?_⟩
          · obtain ⟨op, req, latest, rec⟩ := (h other assignment).mp assigned
            exact ⟨op, req, by simp [latest], by simpa [receiptsHom, State.grant, existing, State.remember, decision] using keep _ _ rec⟩
          · simp [WithReceipts.updateKey, same] at rec; exact (h other assignment).mpr ⟨op, req, latest, rec⟩

private theorem linked_of_steps {state : State OperationId Claimant Descriptor Outcome}
    (steps : Relation.ReflTransGen Step empty state) : state.Linked := by
  induction steps with
  | refl => intro _ _; simp [State.empty, Authorized.State.empty, Authorized.Entry.assignment]
  | tail _ step ih => exact step.linked ih

public theorem recoverable_of_steps {state : State OperationId Claimant Descriptor Outcome}
    (steps : Relation.ReflTransGen Step empty state) : state.Recoverable :=
  fun key assignment => (linked_of_steps steps key assignment).mp

/-- The latest grant recovers precisely the current assignment, including
after resolution. An earlier grant by the same claimant need not agree. -/
public theorem assigned_iff {s : State OperationId Claimant Descriptor Outcome}
    (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) (a : Assignment) :
    (s.authority k).assignment = some a ↔ ∃ op req,
      s.latest k = some op ∧ s.records (k, op) = some ⟨req, .granted a⟩ :=
  linked_of_steps steps k a

/-- After any finite history from empty, a current pending assignment has a
dispatch derived from its original operation receipt. -/
public theorem pending_dispatch_of_steps {state : State OperationId Claimant Descriptor Outcome}
    (steps : Relation.ReflTransGen Step empty state) (key : Key) (assignment : Assignment)
    (pending : state.authority key = .pending (some assignment)) :
    ∃ operation request,
      state.records (key, operation) = some ⟨request, .granted assignment⟩ ∧
      state.pendingDispatch key = some ⟨operation, request.claimant, assignment, request.descriptor⟩ := by
  obtain ⟨operation, request, latest, recorded⟩ := recoverable_of_steps steps key assignment (by
    simp [pending, Authorized.Entry.assignment])
  exact ⟨operation, request, recorded, by simp [State.pendingDispatch, pending, State.currentRecord, latest, recorded]⟩

/-- A superseded worker can recover its original successful receipt without
regaining the ability to commit a terminal decision. -/
public theorem replay_superseded {before after : State OperationId Claimant Descriptor Outcome}
    (steps : Relation.ReflTransGen Step before after) (key : Key) (operation : OperationId)
    (request : Request Claimant Descriptor) (outcome : Outcome) {old newer : Assignment}
    (recorded : before.records (key, operation) = some ⟨request, .granted old⟩)
    (assigned : (before.authority key).assignment = some newer) (superseded : old < newer) :
    after.grant key operation request = (.recorded (.granted old), after) ∧
    after.resolve key request.claimant old outcome = (.stale, after) := by
  refine ⟨replay after key operation request (.granted old) (records_survive_steps steps recorded), ?_⟩
  have stale := Authorized.State.stale_through_steps (authority_steps steps) key assigned superseded outcome
  cases entry : after.authority key with
  | unknown => have h := congrArg Prod.fst stale; simp [Authorized.State.resolve, entry] at h
  | pending _ | terminal _ _ => simp only [State.resolve, entry]; split <;> simp [stale]

end Hydra.Completion.GrantRecovery.State

namespace Hydra.Completion.Journal

open Authorized (Assignment)
open GrantRecovery (Receipt Request State)

variable {OperationId Claimant Descriptor Outcome : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] [DecidableEq Outcome]

public theorem Command.step (state : State OperationId Claimant Descriptor Outcome)
    (command : Command OperationId Claimant Descriptor Outcome) : State.Step state (command.run state).2 := by
  cases command <;> constructor

public theorem steps_of_replay (state : State OperationId Claimant Descriptor Outcome)
    (commands : List (Command OperationId Claimant Descriptor Outcome)) :
    Relation.ReflTransGen State.Step state (replayFrom state commands) := by
  induction commands generalizing state with
  | nil => exact .refl
  | cons head _ ih => exact .head (head.step state) (ih _)

/-- The suffix extends the history recovered from the prefix by legal steps. -/
public theorem steps_of_append (earlier later : Journal OperationId Claimant Descriptor Outcome) :
    Relation.ReflTransGen State.Step earlier.recover (recover (earlier ++ later)) := by
  change Relation.ReflTransGen State.Step (Journal.machine.replay earlier)
    (Journal.machine.replay (earlier ++ later))
  rw [Journal.machine.replay_append]
  exact steps_of_replay earlier.recover later

/-- Recovery yields the original descriptor for every current pending assignment. -/
public theorem pending_dispatch_of_recover (journal : Journal OperationId Claimant Descriptor Outcome)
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

/-- The completed comparison in a protected `GrantRecovery.State` history.
No response at the grant caller is required. -/
public structure Issued (row : Recorded OperationId Claimant Descriptor)
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (before after : GrantRecovery.State OperationId Claimant Descriptor Outcome) : Prop where
  /-- No earlier comparison used this key and operation. -/
  fresh : before.records (row.call.key, row.call.operation) = none
  /-- The authoritative comparison installed this assignment. -/
  compared : before.grant row.call.key row.call.operation row.call.request =
    (.recorded (.granted row.assignment), after)

/-- The dispatch already exists at the commit point. Across any finite
step-monotonic extension, the original record and exact replay survive. -/
public theorem Issued.recover [DecidableEq OperationId] [DecidableEq Claimant]
    [DecidableEq Descriptor] [DecidableEq Outcome]
    {row : Recorded OperationId Claimant Descriptor}
    {before after : GrantRecovery.State OperationId Claimant Descriptor Outcome}
    (won : Issued row before after) :
    after.pendingDispatch row.call.key =
      some ⟨row.call.operation, row.call.request.claimant,
        row.assignment, row.call.request.descriptor⟩ ∧
    ∀ last, Relation.ReflTransGen GrantRecovery.State.Step after last →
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
    have dispatch := before.fresh_grant_dispatch _ _ _ _ won.fresh granted; rw [won.compared] at dispatch
    exact ⟨dispatch, fun last path =>
      let kept := GrantRecovery.State.records_survive_steps path (by simpa [granted] using record)
      ⟨kept, last.replay _ _ _ _ kept⟩⟩

end Hydra.GrantProposal.Recorded
