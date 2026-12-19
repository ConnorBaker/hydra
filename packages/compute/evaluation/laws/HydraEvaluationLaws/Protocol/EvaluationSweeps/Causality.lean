module

public import HydraEvaluationSession.Protocol.EvaluationSweeps
public import HydraEvaluationLaws.Prelaunch
import all HydraEvaluationLaws.Prelaunch
import all HydraEvaluationSession.Protocol.EvaluationStart
import all HydraEvaluationSession.Protocol.EvaluationPages

/-! A page and a Start can be observed by different callers. Relate their
authority cuts, keeping response delivery independent of that order. -/

namespace Hydra.Protocol.EvaluationSweeps.Causality

open Hydra.Evaluator.Journal Hydra.Evaluation.Prelaunch
open EvaluationPages
open AsyncEvaluationStart (Envelope transport)

variable {Profile Binding Report Outcome : Type} [DecidableEq Binding] [DecidableEq Outcome]

/-- The protected order of proposals for first use of attempts. Reports
and ordinary seals do not modify these winners. -/
public abbrev Log (Binding Outcome : Type) := List (Attempt × Winner Binding Outcome)

/-- The source exposed to Start omits the origin of the first use. -/
@[expose] public def source : Winner Binding Outcome → Binding
  | .producer b | .stopped b _ => b

/-- Authority evidence about the binding and marker of one page. In
particular a stopped attempt exposes a zero-count terminal. Authenticity
of report contents and coverage of the actual journal are adapter duties. -/
@[expose] public def AtCut (page : Page Binding Report Outcome) (log : Log Binding Outcome) : Prop :=
  ∃ winner ordinary, replay page.attempt log = some winner ∧
    source winner = page.source ∧ terminal winner ordinary = page.terminal

/-- Interpret each physical call at its own authority cuts. The transport
supplies correlation. Failed calls need not supply any observation. -/
@[expose] public def observations (plan : Plan Profile Binding)
    (before after : Nat → Log Binding Outcome) : AsyncEvaluationStart.Observation Profile Binding :=
  fun call => EvaluationStart.observesWith plan.journalBinding plan.profiles
    (fun a => (replay a (before call)).map source)
    (fun a => (replay a (after call)).map source)

variable {plan : Plan Profile Binding} {s t : State Binding Outcome}
  {page : Page Binding Report Outcome} {limit : Nat} {log : Log Binding Outcome}

/-- A nonempty accepted page identifies an ordinary producer, even before
the consumer sees a terminal or the Start caller learns its result. -/
public theorem producer (aligned : plan.Aligned s)
    (read : (sweeps plan).Tr s (.page limit page) t)
    (positive : 0 < page.reports.size) (seen : AtCut page log) :
    replay plan.request.attempt log = some (.producer plan.source) := by
  cases read with
  | page _ _ _ _ accepted =>
    obtain ⟨winner, ordinary, recorded, binding, marker⟩ := seen
    cases winner with
    | producer b =>
      rw [accepted.sameAttempt, aligned.1] at recorded
      exact (binding.trans (accepted.sameSource.trans aligned.2)) ▸ recorded
    | stopped b outcome =>
      change some ⟨0, outcome⟩ = page.terminal at marker
      have prior : ∀ x, s.cursor.terminal = some x → (⟨0, outcome⟩ : Terminal Outcome) = x :=
        fun x known => accepted.sameTerminal x _ known marker.symm
      have bound := accepted.withinTerminal ⟨0, outcome⟩ (by
        cases h : s.cursor.terminal with
        | none => simp [Cursor.advance, h, marker]
        | some x => simp [Cursor.advance, h, prior x h])
      change s.cursor.ordinal + page.reports.size ≤ 0 at bound
      omega

/-- A confirmed call whose begin input covers the page's authority cut
can only be a replay. Earlier attempts, lost replies, transport cuts and
discarded envelopes do not require an ordering of the two observers. -/
public theorem later_confirmation {before after : Nat → Log Binding Outcome}
    {start stop events} {reply : Envelope Profile}
    (aligned : plan.Aligned s) (read : (sweeps plan).Tr s (.page limit page) t)
    (positive : 0 < page.reports.size) (seen : AtCut page log)
    (trace : (transport plan.request (observations plan before after)).MTr start events stop)
    (heard : .confirm reply ∈ events) (covered : log <+: before reply.call) :
    reply.admission = .existing ∧
      replay plan.request.attempt (before reply.call) = some (.producer plan.source) := by
  have prior := replay_extends plan.request.attempt covered _ (producer aligned read positive seen)
  refine ⟨?_, prior⟩
  have valid := (AsyncEvaluationStart.trace_confirmation_matches trace heard).2
  unfold observations at valid
  cases h : reply.admission with
  | existing => rfl
  | admitted =>
    rw [h] at valid
    obtain ⟨_, _, _, absent, _⟩ := valid
    simp [prior] at absent

/-- With one open report the original admission can arrive after the page.
If that response is lost instead, retrying against the very same journal
confirms an existing binding. Only the latter begin covers the page. -/
public theorem early (plan : Plan Profile Binding) (report : Report) (Seal : Type)
    [DecidableEq Seal] :
    let start : State Binding Seal := ⟨0, false, .initial plan.request.attempt plan.source⟩
    let value : Page Binding Report Seal :=
      ⟨plan.request.attempt, plan.source, 0, #[⟨0, report⟩], none⟩
    let log : Log Binding Seal := [(plan.request.attempt, .producer plan.source)]
    let before := fun call : Nat => if call = 0 then [] else log
    let replies := observations plan before (fun _ => log)
    let wire := transport plan.request replies
    let answer := fun n a => AsyncEvaluationStart.TransportEvent.confirm
      (Envelope.forStart plan.request n a)
    start.confirmed = false ∧ plan.Aligned start ∧ AtCut value log ∧
    (sweeps plan).MTr start [.page 1 value, .start 0 plan.request .admitted]
      ⟨1, true, start.cursor.advance value⟩ ∧
    wire.Tr .ready (.submit 0) (.pending 0) ∧
    wire.Tr (.pending 0) (answer 0 .admitted) (.complete 0 .admitted) ∧
    wire.MTr (.pending 0) [.cut 0, .submit 1, answer 1 .existing] (.complete 1 .existing) ∧
    ¬ log <+: before 0 ∧ log <+: before 1 := by
  intro start value log before replies wire answer
  have recorded : replay plan.request.attempt log = some (.producer plan.source) := by
    simp [log, replay, applyCommand, begin]
  have permitted : plan.request.permits plan.binding := by
    intro expected same
    exact Option.some.inj (plan.expected.symm.trans same)
  have fresh : replies 0 plan.request (.accepted .admitted) :=
    ⟨plan.binding, plan.configured, permitted, rfl, by simp [recorded, source, Plan.source]⟩
  have retry : replies 1 plan.request (.accepted .existing) := by
    have stored : (replay plan.request.attempt log).map source = some plan.source := by
      rw [recorded]; rfl
    exact ⟨plan.binding, plan.configured, permitted, stored, stored⟩
  refine ⟨rfl, ⟨rfl,rfl⟩, ⟨_, none, recorded, rfl, rfl⟩, ?_, .submit,
    .confirm ⟨rfl,rfl,rfl,rfl,rfl⟩ fresh, .stepL (.cut 0) (.stepL (.retry 0)
      (.stepL (.confirm ⟨rfl,rfl,rfl,rfl,rfl⟩ retry) .refl)), by simp [before,log], by simp [before]⟩
  have pageOk : Accepts start.cursor 1 value := by
    refine ⟨rfl,rfl,rfl,by simp [value],?_,?_,?_,?_⟩
    · intro i
      rcases i with ⟨_ | _, isLt⟩
      · rfl
      · simp [value] at isLt
    all_goals simp [start, value, Cursor.initial, Cursor.advance]
  exact .stepL (.page 1 value (by decide) (by simp [start, Cursor.initial, Cursor.Drained]) pageOk)
    (.stepL (.start .admitted (fun a => (replay a (before 0)).map source)
      (fun a => (replay a log).map source) (by simp [start]) fresh) .refl)

end Hydra.Protocol.EvaluationSweeps.Causality
