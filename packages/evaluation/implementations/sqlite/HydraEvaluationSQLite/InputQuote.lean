module

public import HydraEvaluation.Profiles
public import HydraEvaluationSQLite.JournalAuthority
import Std.Time

/-! Read a protected evaluator's staging estimate without opening an attempt. -/

namespace Hydra.Evaluator

open Lean

/-- An operator can attach this observation to a named evaluation offer.
Keep it private like the profile binding. It does not identify a physical store. -/
public structure InputQuote where
  /-- Provisioned logical journal checked around measurement. -/
  authority : String
  /-- Configured profile key. -/
  profile : String
  /-- Exact UTF-8 launch binding including the configured provider and artifact. -/
  profileBinding : String
  /-- UTC milliseconds before the first journal check. -/
  startedMs : Nat
  /-- UTC milliseconds after the second journal check. -/
  finishedMs : Nat
  /-- Sum of missing input NAR lengths. -/
  transferBytes : Nat
  deriving FromJson, ToJson

private def clockMs : IO Nat := do
  let .ofNat ms := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val
    | throw (IO.userError "clock precedes the Unix epoch")
  return ms

/-- Sample one unambiguous configured profile and route in the staging
environment. Fail without a quote on missing observations or a reversed clock. -/
public def InputQuote.measure (sqlite journal : System.FilePath) (id : JournalAuthority.Id)
    (profiles : Array Profiles.Profile) (routes : Array InputStaging.Route)
    (executable key : String) : IO InputQuote := do
  let #[profile] := profiles.filter (·.key == key)
    | throw (IO.userError "expected one evaluation profile")
  let #[route] := routes.filter (·.profile == key)
    | throw (IO.userError "expected one input staging route")
  let (_, binding) ← IO.ofExcept (profile.launchBinding executable)
  let some text := String.fromUTF8? binding | throw (IO.userError "invalid profile binding")
  let verify := JournalAuthority.SQLite.openDatabase sqlite journal (some id) (readOnly := true)
  let started ← clockMs
  verify
  let some bytes ← profile.estimateInput executable binding route
    | throw (IO.userError "evaluation input estimate unavailable")
  verify
  let finished ← clockMs
  unless started ≤ finished do throw (IO.userError "evaluation input clock reversed")
  return ⟨id.val, key, text, started, finished, bytes⟩

end Hydra.Evaluator
