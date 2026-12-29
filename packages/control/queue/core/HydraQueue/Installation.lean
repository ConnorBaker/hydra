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

/-- Facts about the *same* step, not operator-selected permissions. Unknown actor,
identity or history must not be encoded as a verified replacement or a fresh step. -/
public structure Evidence where
  /-- The original installation, ordered histories, routing and step all match. -/
  sameIdentity : Bool
  /-- The actor is the original installer, not a different host. -/
  original : Bool
  /-- The original pre-dispatch intent has been published. -/
  started : Bool
  /-- The original response is authenticated against that intent. -/
  receipt : Bool
  /-- An independent live observation agrees with the prefix or final state. -/
  current : Bool
  /-- Independent evidence fences the prior actor. -/
  quiescent : Bool
  /-- The entire roster is sealed, not just this step. -/
  complete : Bool
  /-- The prefix is verified unused for this next writer, before its intent. -/
  fresh : Bool
  deriving Repr

/-- Decide once for this step. Reading a receipt does not establish freshness
for the following step; that requires a new observation and decision. -/
@[expose] public def decide (mode : Mode) (e : Evidence) : Action :=
  let installing := e.original && (mode == .initialize || mode == .resume)
  let inspecting := installing || mode == .recover
  if !e.sameIdentity || (e.original && e.quiescent) then .refuse
  else if !e.started then
    if installing && e.current && e.fresh && !e.receipt && !e.complete then .issue else .refuse
  else if e.fresh then .refuse
  else if !e.receipt then
    if inspecting && !e.complete then .reconcile else .refuse
  else if !e.current then .refuse
  else if inspecting || (mode == .restart && e.original && e.complete) then .read
  else if mode == .replace && !e.original && e.quiescent && e.complete then .restore
  else .refuse

/-- Exactly the next unused step, on the original unfenced installer. -/
public theorem issue_iff (mode : Mode) (e : Evidence) :
    decide mode e = .issue ↔
      (mode = .initialize ∨ mode = .resume) ∧ e.sameIdentity ∧ e.original ∧ ¬e.quiescent ∧
      e.current ∧ e.fresh ∧ ¬e.started ∧ ¬e.receipt ∧ ¬e.complete := by
  unfold decide; grind only

/-- A verified prefix suffices to read a step. Restart needs the whole roster.
A recovery reader need not be the original installer. -/
public theorem read_iff (mode : Mode) (e : Evidence) :
    decide mode e = .read ↔
      e.sameIdentity ∧ e.started ∧ e.receipt ∧ e.current ∧ ¬e.fresh ∧ ¬(e.original ∧ e.quiescent) ∧
      (mode = .recover ∨ (e.original ∧
        (mode = .initialize ∨ mode = .resume ∨ (mode = .restart ∧ e.complete)))) := by
  unfold decide; grind only

/-- Replacement requires a different actor, a fence, and a verified sealed installation. -/
public theorem restore_iff (mode : Mode) (e : Evidence) :
    decide mode e = .restore ↔
      mode = .replace ∧ e.sameIdentity ∧ ¬e.original ∧ e.quiescent ∧
      e.started ∧ e.receipt ∧ e.current ∧ e.complete ∧ ¬e.fresh := by
  unfold decide; grind only

/-- A live observation alone cannot resolve a missing response. -/
public theorem reconcile_iff (mode : Mode) (e : Evidence) :
    decide mode e = .reconcile ↔
      e.sameIdentity ∧ e.started ∧ ¬e.receipt ∧ ¬e.complete ∧ ¬e.fresh ∧ ¬(e.original ∧ e.quiescent) ∧
      (mode = .recover ∨ (e.original ∧ (mode = .initialize ∨ mode = .resume))) := by
  unfold decide; grind only

/-- Resume grants no extra permission after interruption. -/
public theorem resume_eq_initialize (e : Evidence) :
    decide .resume e = decide .initialize e := by
  rfl

/-- After exclusive intent publication for an authorized step, a lost response
stops resumption regardless of the live state. With both the original response
and independent confirmation, resumption reads it without issuing again. -/
public theorem resume_after_publication (mode : Mode) (e : Evidence)
    (authorized : decide mode e = .issue) (live : Bool) :
    decide .resume { e with started := true, fresh := false, current := live } = .reconcile ∧
    decide .resume { e with started := true, fresh := false, receipt := true, current := live } =
      (if live then .read else .refuse) := by
  rw [issue_iff] at authorized
  cases live <;> simp [decide] <;> grind only

/-- Once intent is durable, no later observation retaining it can issue the step. -/
public theorem no_replay (mode : Mode) (e : Evidence) (started : e.started) :
    decide mode e ≠ .issue := by
  simp [issue_iff, started]

/-- Changing the operation is not a way to reuse a receipt, even in recovery. -/
public theorem no_substitution (mode : Mode) (e : Evidence) (changed : ¬e.sameIdentity) :
    decide mode e = .refuse := by
  simp [decide, changed]

/-- Reject contradictory evidence, including a receipt without intent or a
sealed installation presented as fresh. -/
public theorem refuse_contradiction (mode : Mode) (e : Evidence)
    (bad : (e.original ∧ e.quiescent) ∨ (e.receipt ∧ ¬e.started) ∨
      (e.complete ∧ ¬e.receipt) ∨ (e.fresh ∧ (e.started ∨ e.complete ∨ ¬e.current))) :
    decide mode e = .refuse := by
  cases h : decide mode e <;> grind only [issue_iff, read_iff, restore_iff, reconcile_iff]

/-- Never repeat a possible write or assume success on a lost response. -/
public theorem ambiguous (mode : Mode) (e : Evidence) (started : e.started) (missing : ¬e.receipt) :
    decide mode e = .reconcile ∨ decide mode e = .refuse := by
  cases h : decide mode e <;> grind only [issue_iff, read_iff, restore_iff]

/-- Restart can only reuse a verified seal on the original actor. -/
public theorem restart_only_reads (e : Evidence) (accepted : decide .restart e ≠ .refuse) :
    decide .restart e = .read ∧ e.original ∧ e.complete := by
  cases h : decide .restart e <;> grind only [issue_iff, read_iff, restore_iff, reconcile_iff]

/-- Even a successful replacement is not permission to reinitialize. -/
public theorem replacement_fenced (e : Evidence) (accepted : decide .replace e ≠ .refuse) :
    decide .replace e = .restore ∧ ¬e.original ∧ e.quiescent := by
  cases h : decide .replace e <;> grind only [issue_iff, read_iff, restore_iff, reconcile_iff]

/-- Recovery is read-only, regardless of actor or fencing evidence. -/
public theorem recover_read_only (e : Evidence) :
    decide .recover e = .read ∨ decide .recover e = .reconcile ∨ decide .recover e = .refuse := by
  cases h : decide .recover e <;> grind only [issue_iff, restore_iff]

end Hydra.GroupedInstallation
