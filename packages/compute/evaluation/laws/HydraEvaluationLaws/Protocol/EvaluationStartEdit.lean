module

public import HydraAuthorityLaws.ExecutionAdmission
public import HydraEvaluationSession.Protocol.EvaluationStart
public import HydraEvaluationSession.Protocol.EvaluationSweeps
public import HydraEvaluationLaws.Prelaunch
import all HydraEvaluationSession.Protocol.EvaluationStart
import all HydraEvaluationLaws.Prelaunch
import all HydraEvaluationSession.Protocol.EvaluationPages

/-! Compare a retained Start across two immutable profile inventories.
The journal transition and request stay fixed, including the operation. -/

namespace Hydra.Protocol.EvaluationStart

open Hydra.Evaluator.Journal (Attempt)
open Hydra.Configuration (Edit)

variable {Profile Binding : Type} (attributeBinding : Binding → Option ByteArray → Binding)
  (old current : Profile → Option Binding) (before after : Attempt → Option Binding)
  (r : Request Profile Binding) {expected : Binding}

/-- Move an inventory replacement across one accepted transition, including
replay of an existing entry. The writes affect different components. The
transition remains defined exactly when the requested profile still matches. -/
public theorem change_commutes_iff (fixed : r.expectedBinding = some expected)
    (answer : Admission)
    (accepted : observesWith attributeBinding old before after r (.accepted answer)) :
    let replace : Edit ((Profile → Option Binding) × (Attempt → Option Binding)) :=
      ⟨fun _ => True, fun x => (current, x.2)⟩
    let confirm : Edit ((Profile → Option Binding) × (Attempt → Option Binding)) :=
      ⟨fun x => observesWith attributeBinding x.1 x.2 after r (.accepted answer),
        fun x => (x.1, after)⟩
    Configuration.apply [replace, confirm] (old, before) =
      Configuration.apply [confirm, replace] (old, before) ↔
        current r.profile = some expected := by
  intro replace confirm
  rw [Configuration.swap_iff replace confirm (old, before) rfl]
  change (True ∧ observesWith attributeBinding current before after r (.accepted answer) ↔
      observesWith attributeBinding old before after r (.accepted answer) ∧ True) ↔ _
  simp only [true_and, and_true, accepted, iff_true]
  cases answer <;> constructor
  all_goals first
    | rintro ⟨_, configured, permits, _⟩; exact configured.trans (congrArg some (permits expected fixed))
    | intro still; obtain ⟨binding, _, permits, prior, recorded⟩ := accepted
      rw [← permits expected fixed] at still; exact ⟨binding, still, permits, prior, recorded⟩

/-- A changed entry can refuse even when the old attempt is already
recorded. An unavailable reply still gives no journal evidence. -/
public theorem changed_profile_replies {replacement : Binding}
    (fixed : r.expectedBinding = some expected)
    (selected : current r.profile = some replacement) (changed : replacement ≠ expected)
    (reply : Reply) :
    observesWith attributeBinding current before after r reply ↔
      reply = .unavailable ∨
        reply = .refused .bindingMismatch ∧ after r.attempt = before r.attempt := by
  have denied : ¬r.permits replacement := fun h => changed (h expected fixed)
  rcases reply with ⟨_ | _⟩ | ⟨_ | _ | _⟩ | _ <;> simp [observesWith, selected, denied]

end Hydra.Protocol.EvaluationStart

/-! A page and a Start can be observed by different callers. Relate their
authority cuts, keeping response delivery independent of that order. -/

namespace Hydra.Protocol.EvaluationSweeps.Causality

open Hydra.Evaluator.Journal Hydra.Evaluation.Prelaunch EvaluationPages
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
      have bound := accepted.withinTerminal ⟨0, outcome⟩ (by
        cases h : s.cursor.terminal with
        | none => simp [Cursor.advance, h, marker]
        | some x => simp [Cursor.advance, h, accepted.sameTerminal x _ h marker.symm])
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
  | admitted => rw [h] at valid; obtain ⟨_, _, _, absent, _⟩ := valid; simp [prior] at absent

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
  have recorded : replay plan.request.attempt log = some (.producer plan.source) := by simp [log, replay, applyCommand, begin]
  have permitted : plan.request.permits plan.binding := fun _ same => Option.some.inj (plan.expected.symm.trans same)
  have fresh : replies 0 plan.request (.accepted .admitted) :=
    ⟨plan.binding, plan.configured, permitted, rfl, by simp [recorded, source, Plan.source]⟩
  have stored : (replay plan.request.attempt log).map source = some plan.source := by rw [recorded]; rfl
  have retry : replies 1 plan.request (.accepted .existing) := ⟨plan.binding, plan.configured, permitted, stored, stored⟩
  have pageOk : Accepts start.cursor 1 value := by
    refine ⟨rfl, rfl, rfl, by simp [value], ?_, ?_, ?_, ?_⟩
    · rintro ⟨_ | _, isLt⟩
      · rfl
      · simp [value] at isLt
    all_goals simp [start, value, Cursor.initial, Cursor.advance]
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨_, none, recorded, rfl, rfl⟩,
    .stepL (.page 1 value (by decide) (by simp [start, Cursor.initial, Cursor.Drained]) pageOk)
      (.stepL (.start .admitted (fun a => (replay a (before 0)).map source)
        (fun a => (replay a log).map source) (by simp [start]) fresh) .refl),
    .submit, .confirm ⟨rfl, rfl, rfl, rfl, rfl⟩ fresh,
    .stepL (.cut 0) (.stepL (.retry 0) (.stepL (.confirm ⟨rfl, rfl, rfl, rfl, rfl⟩ retry) .refl)),
    by simp [before, log], by simp [before]⟩

end Hydra.Protocol.EvaluationSweeps.Causality
