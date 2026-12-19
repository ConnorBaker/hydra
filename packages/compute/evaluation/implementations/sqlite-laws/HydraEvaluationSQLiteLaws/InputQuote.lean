module

public import HydraEvaluationSQLite.InputQuote
public import HydraEvaluation.ReportRanges.Reader
import all HydraEvaluationSQLite.InputQuote
import all HydraEvaluation.ReportRanges.Reader
public import HydraEvaluationLaws.ReportRanges.Reader
import HydraEvaluationNixCacheLaws.Profiles

/-! The protected input measurement and the staging action for its profile. -/

namespace Hydra.Evaluator.InputQuote

open ReportRanges

/-- Observe the command's Unix clock at one end of the measurement. -/
public def Clock (before : World) (ms : Nat) (after : World) : Prop :=
  Returns clockMs before ms after

/-- A successful local measurement checks one journal twice around the
estimate for the exact configured staging action. Even zero bytes leaves
that action to be run. Matching a service to this configuration and keeping
the same stores available through staging are deployment obligations. -/
public theorem measure_trace {sqlite journal : System.FilePath} {id : JournalAuthority.Id}
    {profiles : Array Profiles.Profile} {routes : Array InputStaging.Route}
    {executable key : String} {s t : World} {q : InputQuote}
    (ok : Returns (measure sqlite journal id profiles routes executable key) s q t) :
    ∃ profile route alternate binding artifact a b c d,
      profiles.filter (·.key == key) = #[profile] ∧
      routes.filter (·.profile == key) = #[route] ∧
      q.authority = id.val ∧ q.profile = key ∧
      profile.launchBinding executable = .ok (alternate, binding) ∧
      String.fromUTF8? binding = some q.profileBinding ∧
      profile.inputArtifact? = .ok (some artifact) ∧
      profile.prepareInput (some route) = .ok (route.stage profile.source artifact) ∧
      q.startedMs ≤ q.finishedMs ∧
      Clock s q.startedMs a ∧
      Returns (JournalAuthority.SQLite.openDatabase sqlite journal (some id) true) a () b ∧
      Returns (route.estimate profile.source artifact) b (some q.transferBytes) c ∧
      Returns (JournalAuthority.SQLite.openDatabase sqlite journal (some id) true) c () d ∧
      Clock d q.finishedMs t := by
  unfold measure at ok
  generalize hp : profiles.filter (·.key == key) = ps at ok
  rcases ps with ⟨_ | ⟨profile, _ | ⟨p, ps⟩⟩⟩
  · exact absurd ok returns_throw
  case cons.cons => exact absurd ok returns_throw
  generalize hr : routes.filter (·.profile == key) = rs at ok
  rcases rs with ⟨_ | ⟨route, _ | ⟨r, rs⟩⟩⟩
  · exact absurd ok returns_throw
  case cons.cons => exact absurd ok returns_throw
  obtain ⟨⟨alt, binding⟩, _, launched, ok⟩ := returns_bind ok
  change Returns (IO.ofExcept (profile.launchBinding executable)) _ _ _ at launched
  obtain ⟨launch, rfl⟩ := returns_ofExcept launched
  dsimp only at ok
  split at ok
  case h_2 => exact absurd ok returns_throw
  rename_i text utf
  obtain ⟨started, a, start, ok⟩ := returns_bind ok
  obtain ⟨⟨⟩, b, first, ok⟩ := returns_bind ok
  obtain ⟨value, c, estimated, ok⟩ := returns_bind ok
  obtain _ | bytes := value
  · exact absurd ok returns_throw
  obtain ⟨⟨⟩, d, second, ok⟩ := returns_bind ok
  obtain ⟨finished, _, finish, ok⟩ := returns_bind ok
  split at ok
  · rename_i ordered
    obtain ⟨rfl, rfl⟩ := returns_pure ok
    change Returns (profile.estimateInput executable binding route) _ _ _ at estimated
    obtain ⟨_, artifact, launch', input, stage, measured⟩ :=
      Profiles.Profile.estimateInput_binding estimated
    exact ⟨profile, route, _, binding, artifact, a, b, c, d, rfl, rfl, rfl, rfl, launch',
      utf, input, stage, ordered, start, first, measured, second, finish⟩
  · obtain ⟨_, _, thrown, _⟩ := returns_bind ok
    exact absurd thrown returns_throw

end Hydra.Evaluator.InputQuote
