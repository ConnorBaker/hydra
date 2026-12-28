module

public import HydraEvaluationSession.Protocol.EvaluationStart
public import Mathlib.Data.Set.Basic
public import HydraSessions.Transcript

/-!
One assigned evaluation shard reuses the exact begin and bounded page exchanges.
The shard adds a parent and an assigned scope to the immutable input binding.
A consumer can use scoped reports while paging. Publishing coverage from the
child journal requires a successful, fully consumed journal and separate
evidence for the covered names. Joining claims across shards is a parent policy.
-/

namespace Hydra.Protocol.EvaluationShard

open Cslib Cslib.StatefulProcesses
open Hydra.Evaluator.Journal (Attempt Terminal)
open Hydra.Protocol.EvaluationPages (Cursor)

/-- The portion of a parent evaluation assigned to one child attempt. -/
public structure Binding (Name Source : Type) where
  /-- The parent evaluation attempt owning this shard. -/
  parent : Attempt
  /-- The subset of names delegated to this shard. -/
  scope : Set Name
  /-- The immutable evaluation source for this shard. -/
  source : Source

/-- The exact child attempt and profile selected for a scoped binding. -/
public structure Assignment (Profile Name Source : Type) where
  /-- The exact producer attempt for this shard. -/
  child : Attempt
  /-- The evaluator profile selected for the child. -/
  profile : Profile
  /-- The parent, source, and declared scope retained for the child. -/
  binding : Binding Name Source

variable {Profile Name Source Report Outcome Evidence : Type}

/-- Use the existing exact-start precondition for the entire scoped binding. -/
public def Assignment.request (assignment : Assignment Profile Name Source) :
    EvaluationStart.Request Profile (Binding Name Source) :=
  { attempt := assignment.child, profile := assignment.profile, expectedBinding := some assignment.binding }

/-- A new consumer starts at the first position of the bound child stream. -/
public def Assignment.cursor (assignment : Assignment Profile Name Source) :
    Cursor (Binding Name Source) Outcome :=
  .initial assignment.child assignment.binding

/-- A first or replayed admission records the entire original binding, including
the parent attempt and scope. Reusing the same source permits no scope drift. -/
public theorem Assignment.confirmed_binding (assignment : Assignment Profile Name Source)
    (profiles : Profile → Option (Binding Name Source)) (before after : Attempt → Option (Binding Name Source))
    (admission : EvaluationStart.Admission)
    (heard : EvaluationStart.observes profiles before after assignment.request (.accepted admission)) :
    after assignment.child = some assignment.binding :=
  EvaluationStart.expected_binding_recorded profiles before after assignment.request admission rfl heard

/-- Scope submitted to the parent together with the cited child terminal and
domain evidence. The terminal count alone only describes the report stream. -/
public structure Claim (Name Outcome Evidence : Type) where
  /-- The names covered by this shard claim. -/
  covered : Set Name
  /-- The terminal marker observed on the child journal. -/
  terminal : Terminal Outcome
  /-- Domain evidence backing the coverage claim. -/
  evidence : Evidence

/-- Application policies used by the shard consumer. A coverage check must
interpret evidence at the exact assignment and its sealed journal. -/
public structure Policy (assignment : Assignment Profile Name Source)
    (Report Outcome Evidence : Type) where
  /-- Validated begin responses permitted for this shard assignment. -/
  observedBegin : EvaluationStart.Request Profile (Binding Name Source) → EvaluationStart.Reply → Prop
  /-- Names attributed to each reported item. -/
  reportNames : Report → Set Name
  /-- Predicate selecting successful child outcomes. -/
  successful : Outcome → Prop
  /-- Domain authorization predicate on shard claims. -/
  certifies : Claim Name Outcome Evidence → Prop

/-- The supplied claim matches the retained terminal and passes the scoped
coverage policy. The page session separately establishes that it was drained. -/
public structure Claim.Authorized {assignment : Assignment Profile Name Source}
    (policy : Policy assignment Report Outcome Evidence) (cursor : Cursor (Binding Name Source) Outcome)
    (claim : Claim Name Outcome Evidence) : Prop where
  /-- The retained cursor terminal matches the claimed terminal. -/
  sameTerminal : cursor.terminal = some claim.terminal
  /-- The terminal outcome is successful under the policy. -/
  success : policy.successful claim.terminal.outcome
  /-- The claimed names stay within the assigned shard scope. -/
  subset : claim.covered ⊆ assignment.binding.scope
  /-- The policy certifies the claim and its evidence. -/
  certificate : policy.certifies claim

/-- The local consumer first confirms the begin, then pulls the bound stream,
then offers the parent one verified claim. -/
public inductive Phase (assignment : Assignment Profile Name Source) (Outcome Evidence : Type) where
  /-- The start consumer is establishing its exact binding. -/
  | starting (phase : AuthorityCall.Phase EvaluationStart.Reply)
  /-- The consumer reads pages after a successful begin or replay. -/
  | reading (phase : EvaluationPages.Phase (Binding Name Source) Outcome)
  /-- The consumer has issued a scoped claim backed by the retained cursor. -/
  | published (cursor : Cursor (Binding Name Source) Outcome) (claim : Claim Name Outcome Evidence)

/-- A page can advance the scoped session only when each report is attributed
within the assignment. Transport observations carry no new report. -/
@[expose] public def scopedMessage (reportNames : Report → Set Name) (scope : Set Name)
    {before after : EvaluationPages.Phase (Binding Name Source) Outcome} :
    EvaluationPages.Message Report before after → Prop
  | .more _ _ page _ _ | .finish _ _ page _ _ => ∀ entry ∈ page.reports, reportNames entry.report ⊆ scope
  | _ => True

/-- This consumer runs the existing exact begin and page sessions. Only the
final coverage publication requires a successful and drained child stream. -/
public inductive Message (assignment : Assignment Profile Name Source)
    (policy : Policy assignment Report Outcome Evidence) :
    Phase assignment Outcome Evidence → Phase assignment Outcome Evidence → Type where
  /-- Carry the existing bound start exchange. -/
  | start (message : AuthorityCall.Message (policy.observedBegin assignment.request)
      (EvaluationStart.retryable assignment.request) before after) :
      Message assignment policy (.starting before) (.starting after)
  /-- Start reading a new child at its initial cursor. -/
  | readNew : Message assignment policy (.starting (.answered (.accepted .admitted))) (.reading (.ready assignment.cursor))
  /-- Read the retained child after observing an exact replay. -/
  | readReplay : Message assignment policy (.starting (.answered (.accepted .existing))) (.reading (.ready assignment.cursor))
  /-- Advance the page session with reports whose names lie within the scope. -/
  | page (message : EvaluationPages.Message Report before after)
      (inScope : scopedMessage policy.reportNames assignment.binding.scope message) :
      Message assignment policy (.reading before) (.reading after)
  /-- Offer the parent an authorized claim after reaching the journal end. -/
  | publish (allowed : claim.Authorized policy cursor) :
      Message assignment policy (.reading (.ended cursor)) (.published cursor claim)

variable {assignment : Assignment Profile Name Source} {policy : Policy assignment Report Outcome Evidence}

/-- The reachable role-local states of a single scoped child session. -/
public abbrev Path (policy : Policy assignment Report Outcome Evidence)
    (before after : Phase assignment Outcome Evidence) : Prop :=
  Relation.ReflTransGen (fun previous next => Nonempty (Message assignment policy previous next)) before after

private def accounted (policy : Policy assignment Report Outcome Evidence) :
    Phase assignment Outcome Evidence → Prop
  | .starting _ => True
  | .reading phase => EvaluationPages.Path Report (.ready assignment.cursor) phase
  | .published cursor claim =>
      EvaluationPages.Path Report (.ready assignment.cursor) (.ended cursor) ∧ claim.Authorized policy cursor

private theorem accounted_step {before after : Phase assignment Outcome Evidence}
    (message : Message assignment policy before after) (prior : accounted policy before) :
    accounted policy after := by
  cases message with
  | start => trivial
  | readNew | readReplay => exact .refl
  | page message => exact prior.tail ⟨message⟩
  | publish allowed => exact ⟨prior, allowed⟩

private theorem accounted_path {phase : Phase assignment Outcome Evidence}
    (path : Path policy (.starting .ready) phase) : accounted policy phase := by
  induction path with
  | refl => trivial
  | tail _ edge ih =>
    obtain ⟨message⟩ := edge
    exact accounted_step message ih

/-- Every published claim reached from an initial consumer cites the assigned
child and its original parent/scope/input binding, consumes the cited count,
and carries successful scoped evidence. Switching to another attempt requires
another session. A terminal received early cannot publish coverage by itself. -/
public theorem Path.publication {cursor : Cursor (Binding Name Source) Outcome}
    {claim : Claim Name Outcome Evidence}
    (path : Path policy (.starting .ready) (.published cursor claim)) :
    cursor.attempt = assignment.child ∧ cursor.source = assignment.binding ∧
      cursor.ordinal = claim.terminal.reportCount ∧ claim.Authorized policy cursor := by
  obtain ⟨pages, allowed⟩ := accounted_path path
  obtain ⟨sameAttempt, sameSource⟩ := EvaluationPages.Path.ended_original_binding pages
  obtain ⟨terminal, known, consumed⟩ := cursor.drained_iff.mp (EvaluationPages.Path.ended_drained pages)
  have sameTerminal := Option.some.inj (known.symm.trans allowed.sameTerminal)
  exact ⟨sameAttempt, sameSource, consumed.trans (congrArg Terminal.reportCount sameTerminal), allowed⟩

/-- A successful process status cannot settle a shard with an unread report. -/
public theorem Path.no_publication_before_count {cursor : Cursor (Binding Name Source) Outcome}
    {claim : Claim Name Outcome Evidence} (unread : cursor.ordinal < claim.terminal.reportCount) :
    ¬ Path policy (.starting .ready) (.published cursor claim) :=
  fun path => (Nat.ne_of_lt unread) (path.publication.2.2.1)

/-- Exhausting the known report ordinals of a failed child does not grant the
negative knowledge carried by coverage. -/
public theorem Path.no_publication_on_failure {cursor : Cursor (Binding Name Source) Outcome}
    {claim : Claim Name Outcome Evidence} (failed : ¬ policy.successful claim.terminal.outcome) :
    ¬ Path policy (.starting .ready) (.published cursor claim) :=
  fun path => failed path.publication.2.2.2.success

/-- The consumer and the authority assembling the parent discovery. The begin
and page exchanges use the consumer and the child journal instead. -/
public inductive Role where
  /-- The consumer publishing a verified shard claim. -/
  | consumer
  /-- The parent authority receiving the claim. -/
  | parent
  deriving DecidableEq

/-- Publication cites the logical scope and exact worker attempt together. -/
public abbrev Publication (Profile Name Source Outcome Evidence : Type) :=
  Assignment Profile Name Source × Claim Name Outcome Evidence

open _root_.Hydra.Sessions

/-- Transcript specification for consumer-to-parent shard claim publication. -/
@[expose] public def spec (Profile Name Source Outcome Evidence : Type) :
    Transcript.Spec Role (Publication Profile Name Source Outcome Evidence) where
  roles _ := (.consumer, .parent)
  distinct _ := by decide
  hub := .consumer
  viaHub _ := .inl rfl

/-- After checking the child journal, hand the claim to the parent. This
communication conveys evidence and does not specify the parent's durable
merge or the response to a conflict among shards. -/
@[expose] public def exchange (publication : Publication Profile Name Source Outcome Evidence) :
    Languages.Mech.Choreography Role
      (Transcript.sig Role (Publication Profile Name Source Outcome Evidence)) Empty Empty :=
  (spec Profile Name Source Outcome Evidence).exchange [publication]

/-- The projected endpoint programs for handing off one checked claim. -/
@[expose] public def endpoints (publication : Publication Profile Name Source Outcome Evidence) (role : Role) :
    Process Role (Transcript.localSig (Publication Profile Name Source Outcome Evidence)) Empty Empty :=
  (spec Profile Name Source Outcome Evidence).endpoint [publication] role

/-- A finite communication of the verified claim to the parent, with both
projected roles then finished. This is a synchronous network claim. -/
public theorem publication_trace {cursor : Cursor (Binding Name Source) Outcome}
    {claim : Claim Name Outcome Evidence}
    (path : Path policy (.starting .ready) (.published cursor claim)) :
    let publication := (assignment, claim)
    let lts := (Cfg.lts :
      LTS (Cfg Role (Transcript.sig Role (Publication Profile Name Source Outcome Evidence)) Empty Empty)
        (Cfg.TrLabel.{0} Role Empty))
    ∃ final, lts.MTr ⟨endpoints publication, fun _ _ => publication⟩
        [.com .consumer .parent publication] final ∧
      final.store .parent () = publication ∧ (∀ role, final.net role = .nil) ∧
      cursor.ordinal = claim.terminal.reportCount ∧ claim.Authorized policy cursor := by
  let publication := (assignment, claim)
  obtain ⟨final, run, storeEq, done⟩ :=
    (spec Profile Name Source Outcome Evidence).trace [publication] (fun _ _ => publication)
  exact ⟨final, run, by rw [storeEq]; rfl, done, path.publication.2.2⟩

end Hydra.Protocol.EvaluationShard
