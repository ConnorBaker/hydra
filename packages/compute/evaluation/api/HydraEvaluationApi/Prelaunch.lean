module

public import HydraEvaluationApi.Profiles.Binding
public import HydraEvaluationApi.Terminal

/-! Prevent admission of one exact attributed evaluation. The deployment
selects the journal authority and authorizes the caller and profile. The
journal arbitrates this operation against the producer's ordinary begin. -/

namespace Hydra.Evaluator.Prelaunch

open Lean Journal

/-- The original Start identity, including its immutable profile and token. -/
public structure Request where
  /-- The invocation and attempt selected by the original registration. -/
  attempt : Attempt
  /-- The configured profile key. -/
  profile : String
  /-- The exact profile bytes expected at Start. -/
  profileBinding : ByteArray
  /-- The operation token used to attribute the producer's journal. -/
  operation : ByteArray
  deriving DecidableEq, BEq

/-- The same attributed source that a successful Start would bind. -/
public def Request.source (request : Request) : ByteArray :=
  Profiles.journalBinding request.profileBinding (some request.operation)

private def key? (profileBinding : ByteArray) : Option String := do
  let text ← String.fromUTF8? profileBinding
  let binding ← (Json.parse text).toOption
  (binding.getObjValAs? String "profile").toOption

/-- Validate the operation and profile key before touching the journal.
The serving authority separately checks the full provisioned binding. -/
public def Request.validate (request : Request) : Except String Unit :=
  if Profiles.validKey request.profile && Profiles.validOperation request.operation &&
      key? request.profileBinding == some request.profile then .ok ()
  else .error "invalid profile binding or operation for prelaunch"

private theorem validated_fields {r : Request} (h : r.validate = .ok ()) :
    Profiles.validOperation r.operation ∧ key? r.profileBinding = some r.profile := by
  unfold Request.validate at h
  split at h
  · rename_i good
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    exact ⟨good.1.2, good.2⟩
  · contradiction

/-- For validated requests at one authority the attempt and attributed
journal source identify every request field, including the profile key. -/
public theorem Request.eq_of_source {left right : Request}
    (one : left.validate = .ok ()) (two : right.validate = .ok ())
    (attempt : left.attempt = right.attempt) (source : left.source = right.source) : left = right := by
  obtain ⟨l, keyL⟩ := validated_fields one
  obtain ⟨r, keyR⟩ := validated_fields two
  obtain ⟨binding, operation⟩ := Profiles.journalBinding_attributed_eq l r source
  have key := Option.some.inj (keyL.symm.trans ((congrArg key? binding).trans keyR))
  cases left
  cases right
  simp_all

/-- A fixed producer observation for an unused attempt. An ordinary
preparation failure could yield the same observation. Only the journal
operation's own receipt identifies how this seal was installed. -/
@[expose] public def outcome : IetsJournal.TerminalOutcome :=
  .prelaunchRejected "Evaluation cancelled before journal admission"

/-- The exact bytes supplied to the journal on every prelaunch request. -/
public def encodedOutcome : ByteArray := IetsJournal.encodeTerminal outcome

/-- Issue one atomic operation after the deployment checks the designated
caller, journal authority and full provisioned profile binding. The worker
relies on that caller for the operation token of a previously unused attempt.
Never infer the result from a read, even if a zero-report marker agrees
byte for byte. Uncertain writes propagate to the caller for an exact retry
at the same logical authority. -/
@[expose] public def apply (prelaunch : Journal.Prelaunch ByteArray ByteArray) (request : Request) :
    IO PrelaunchResult := do
  IO.ofExcept request.validate
  prelaunch request.attempt request.source encodedOutcome

end Hydra.Evaluator.Prelaunch
