module

/-! What can a grouped installer do at one step of the original ordered plan?
The adapter must authenticate the plan, actor and observations together,
serialize writers, keep the checked facts valid through use, and durably publish
a create-only intent before dispatch. Losing a response must not erase that
intent. The proofs assume those guarantees and independent fencing evidence;
they do not establish them. No action here authorizes worker dispatch. -/

namespace Hydra.GroupedInstallation

/-- Resumption advances the same installation; replacement changes only the actor. -/
public inductive Mode where
  /-- Begin a fresh installation as the original actor. -/
  | initialize
  /-- Continue the original plan without repeating a step whose intent was recorded. -/
  | resume
  /-- Check the sealed installation on its original actor without issuing a writer. -/
  | restart
  /-- Check the seal for a different actor after independent fencing of the original. -/
  | replace
  /-- Inspect the verified prefix without issuing a writer or publishing a receipt. -/
  | recover
  deriving DecidableEq, Repr

/-- Only `issue` permits a new installation writer. -/
public inductive Action where
  /-- Publish the intent exclusively; dispatch once only if publication succeeds. -/
  | issue
  /-- Use the verified original response, without repeating the step. -/
  | read
  /-- Restore the sealed installation to the replacement, without running setup. -/
  | restore
  /-- Stop for independent investigation; neither retry nor infer success. -/
  | reconcile
  /-- Reject the requested action; this says nothing about earlier effects. -/
  | refuse
  deriving DecidableEq, Repr

/-- What is known about the *same* step of the ordered plan. A live
observation alone establishes neither a receipt nor a fresh prefix. -/
public inductive Step where
  /-- Verified unused prefix, before intent publication. -/
  | unused
  /-- Original intent published; no authenticated reply. -/
  | intent
  /-- Original reply authenticated against the retained intent. -/
  | received
  /-- As above, with the entire roster sealed. -/
  | complete
  /-- Unknown prefix, orphan receipt, seal without reply or freshness after intent. -/
  | invalid
  deriving DecidableEq, Repr

/-- Independent checks; a different actor must be known, not inferred from silence. -/
public structure Evidence where
  /-- The original installation, ordered histories, routing and step all match. -/
  sameIdentity : Bool
  /-- The actor is the original installer. -/
  original : Bool
  /-- Independent evidence fences the prior actor. -/
  quiescent : Bool
  /-- An independent live observation agrees with the prefix or final state. -/
  current : Bool
  /-- Publication evidence, independent of the live observation. -/
  step : Step
  deriving Repr

/-- Reading one step does not establish freshness for the next. -/
@[expose] public def decide (mode : Mode) (e : Evidence) : Action :=
  let installing := e.original && (mode == .initialize || mode == .resume)
  let inspecting := installing || mode == .recover
  if !e.sameIdentity || (e.original && e.quiescent) then .refuse else
  match e.step with
  | .invalid => .refuse
  | .unused => if installing && e.current then .issue else .refuse
  | .intent => if inspecting then .reconcile else .refuse
  | .received => if inspecting && e.current then .read else .refuse
  | .complete =>
    if !e.current then .refuse
    else if inspecting || (mode == .restart && e.original) then .read
    else if mode == .replace && e.quiescent then .restore else .refuse

variable (mode : Mode) (e : Evidence)

/-- Exactly the next unused step, on the original unfenced installer. -/
public theorem issue_iff : decide mode e = .issue ↔
    (mode = .initialize ∨ mode = .resume) ∧ e.sameIdentity ∧ e.original ∧ ¬e.quiescent ∧
    e.current ∧ e.step = .unused := by
  unfold decide; grind only

/-- A verified prefix suffices to read a step. Restart needs the whole roster.
A recovery reader need not be the original installer. -/
public theorem read_iff : decide mode e = .read ↔
    e.sameIdentity ∧ e.current ∧ ¬(e.original ∧ e.quiescent) ∧
    (e.step = .received ∨ e.step = .complete) ∧ (mode = .recover ∨ (e.original ∧
      (mode = .initialize ∨ mode = .resume ∨ (mode = .restart ∧ e.step = .complete)))) := by
  unfold decide; grind only

/-- Replacement requires a different actor, a fence, and a verified sealed installation. -/
public theorem restore_iff : decide mode e = .restore ↔
    mode = .replace ∧ e.sameIdentity ∧ ¬e.original ∧ e.quiescent ∧
    e.current ∧ e.step = .complete := by
  unfold decide; grind only

/-- A live observation alone cannot resolve a missing response. -/
public theorem reconcile_iff : decide mode e = .reconcile ↔
    e.sameIdentity ∧ e.step = .intent ∧ ¬(e.original ∧ e.quiescent) ∧
    (mode = .recover ∨ (e.original ∧ (mode = .initialize ∨ mode = .resume))) := by
  unfold decide; grind only

/-- Resume grants no extra permission after interruption. -/
public theorem resume_eq_initialize : decide .resume e = decide .initialize e := rfl

/-- After exclusive intent publication for an authorized step, a lost response
stops resumption regardless of the live state. With both the original response
and independent confirmation, resumption reads it without issuing again. -/
public theorem resume_after_publication (authorized : decide mode e = .issue) (live : Bool) :
    decide .resume { e with step := .intent, current := live } = .reconcile ∧
    decide .resume { e with step := .received, current := live } =
      (if live then .read else .refuse) := by
  rw [issue_iff] at authorized
  unfold decide; grind only

/-- Once intent is durable, no later observation retaining it can issue the step. -/
public theorem no_replay (notUnused : e.step ≠ .unused) : decide mode e ≠ .issue := by
  grind only [issue_iff]

/-- Changing the operation is not a way to reuse a receipt, even in recovery. -/
public theorem no_substitution (changed : ¬e.sameIdentity) : decide mode e = .refuse := by
  simp only [decide, Bool.or_eq_true, Bool.not_eq_true', changed, true_or, ite_true]

/-- Reject contradictory evidence, including a receipt without intent or a
sealed installation presented as fresh. -/
public theorem refuse_contradiction
    (bad : (e.original ∧ e.quiescent) ∨ e.step = .invalid ∨
      (e.step = .unused ∧ ¬e.current)) :
    decide mode e = .refuse := by
  cases h : decide mode e <;> grind only [issue_iff, read_iff, restore_iff, reconcile_iff]

/-- Never repeat a possible write or assume success on a lost response. -/
public theorem ambiguous (lost : e.step = .intent ∨ e.step = .invalid) :
    decide mode e = .reconcile ∨ decide mode e = .refuse := by
  cases h : decide mode e <;> grind only [issue_iff, read_iff, restore_iff]

/-- Restart can only reuse a verified seal on the original actor. -/
public theorem restart_only_reads (accepted : decide .restart e ≠ .refuse) :
    decide .restart e = .read ∧ e.original ∧ e.step = .complete := by
  cases h : decide .restart e <;> grind only [issue_iff, read_iff, restore_iff, reconcile_iff]

/-- Even a successful replacement is not permission to reinitialize. -/
public theorem replacement_fenced (accepted : decide .replace e ≠ .refuse) :
    decide .replace e = .restore ∧ ¬e.original ∧ e.quiescent := by
  cases h : decide .replace e <;> grind only [issue_iff, read_iff, restore_iff, reconcile_iff]

/-- Recovery is read-only, regardless of actor or fencing evidence. -/
public theorem recover_read_only :
    decide .recover e = .read ∨ decide .recover e = .reconcile ∨ decide .recover e = .refuse := by
  cases h : decide .recover e <;> grind only [issue_iff, restore_iff]

end Hydra.GroupedInstallation
