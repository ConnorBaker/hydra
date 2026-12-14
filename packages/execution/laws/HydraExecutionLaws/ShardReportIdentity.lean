module

public import HydraExecutionLaws.RealizationRegistration
public import Mathlib.Logic.Relation

/-!
# Citations from replacement shards

One positive answer belongs to a parent evaluation and a full name. The
first accepted answer fixes its citation. A replacement may report the same
fact from another journal, while the first citation remains the evidence for
all realizations selected from that answer.

The admission guard is the authority's check at the effect. It covers the
current assignment, scope, and effective input. A historical receipt can
be read without a current assignment. It supplies no authority for a fresh
event or for dispatch. The supplied producer identity names the exact journal,
including distinctions between authorities and replacement attempts.
-/

namespace Hydra.Evaluation.ShardReportIdentity

open Hydra.Realization.Registration (Intent)

/-- An attributed positive report. The fact is the normalized answer under
its accepted input context. Producer-local details stay in its citation. -/
public structure Report (Parent Name Producer Fact : Type*) where
  /-- The parent invocation bound to the producer. -/
  parent : Parent
  /-- The full job name in the parent's namespace. -/
  name : Name
  /-- The immutable identity of this producer's journal. -/
  producer : Producer
  /-- A committed position within that journal. -/
  ordinal : Nat
  /-- The normalized positive observation. -/
  fact : Fact
  deriving DecidableEq, Repr

variable {Parent Name Producer Fact : Type*}

/-- The key at which a parent observes a positive answer. -/
public def Report.logicalKey (report : Report Parent Name Producer Fact) : Parent × Name :=
  (report.parent, report.name)

/-- The key at which the receiver observes a report receipt. -/
public def Report.address (report : Report Parent Name Producer Fact) : Producer × Nat :=
  (report.producer, report.ordinal)

/-- Construct a realization intent using the canonical citation. All selected
names for one job are attributed to this same positive report. -/
public def Report.intent {Selection : Type*} (canonical : Report Parent Name Producer Fact)
    (selection : Selection) : Intent Parent Name Selection (Report Parent Name Producer Fact) :=
  ⟨⟨canonical.parent, canonical.name, selection⟩, canonical.ordinal, canonical⟩

/-- What was presented at a physical position and which canonical answer was
returned for it. Both values survive exact retry. -/
public structure Receipt (Parent Name Producer Fact : Type*) where
  /-- The report committed at the physical position. -/
  submitted : Report Parent Name Producer Fact
  /-- The original report selected by the parent. -/
  canonical : Report Parent Name Producer Fact
  deriving DecidableEq, Repr

/-- The report decision, independently of any work selection or grant. -/
public inductive Reply (Parent Name Producer Fact : Type*) where
  /-- The parent retained this original report. -/
  | accepted (canonical : Report Parent Name Producer Fact)
  /-- A stored position or known name disagrees with this submission. -/
  | conflict
  /-- An unrecorded submission has lost its authority or fails the guard. -/
  | unauthorized
  deriving DecidableEq, Repr

/-- The parent's observations and the receipts used to replay them. -/
public structure State (Parent Name Producer Fact : Type*) where
  /-- The first accepted answer at each logical report key. -/
  canonical : Parent × Name → Option (Report Parent Name Producer Fact)
  /-- The exact accepted receipt at each physical report address. -/
  receipts : Producer × Nat → Option (Receipt Parent Name Producer Fact)

namespace State

/-- A parent with no observed reports and an empty physical history. -/
public def empty : State Parent Name Producer Fact := ⟨fun _ => none, fun _ => none⟩

variable [DecidableEq Parent] [DecidableEq Name] [DecidableEq Producer] [DecidableEq Fact]

/-- Recover an exact historical receipt before consulting the guard. A newly
authorized and compatible report installs its own receipt. Only the first
report at the logical key installs the canonical answer. -/
public def admit (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (authorized : Bool) :
    Reply Parent Name Producer Fact × State Parent Name Producer Fact :=
  match state.receipts report.address with
  | some prior =>
    if prior.submitted = report then (.accepted prior.canonical, state)
    else (.conflict, state)
  | none =>
    if !authorized then (.unauthorized, state)
    else
      match state.canonical report.logicalKey with
      | some prior =>
        if prior.fact = report.fact then
          (.accepted prior,
            ⟨state.canonical, Function.update state.receipts report.address (some ⟨report, prior⟩)⟩)
        else (.conflict, state)
      | none =>
        (.accepted report,
          ⟨Function.update state.canonical report.logicalKey (some report),
            Function.update state.receipts report.address (some ⟨report, report⟩)⟩)

/-- An exact receipt replays without changing authority or observations. -/
public theorem admit_exact_replay (state : State Parent Name Producer Fact)
    (report canonical : Report Parent Name Producer Fact) (authorized : Bool)
    (recorded : state.receipts report.address = some ⟨report, canonical⟩) :
    state.admit report authorized = (.accepted canonical, state) := by
  simp [admit, recorded]

/-- The receiver rejects a changed submission at an occupied physical address. -/
public theorem admit_address_conflict (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (prior : Receipt Parent Name Producer Fact)
    (authorized : Bool) (recorded : state.receipts report.address = some prior)
    (different : prior.submitted ≠ report) :
    state.admit report authorized = (.conflict, state) := by
  simp [admit, recorded, different]

/-- A new physical event without current authority changes neither map. -/
public theorem admit_unauthorized (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (unseen : state.receipts report.address = none) :
    state.admit report false = (.unauthorized, state) := by
  simp [admit, unseen]

/-- A first authorized report fixes the canonical citation and returns it. -/
public theorem admit_first (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (fresh : state.receipts report.address = none)
    (unknown : state.canonical report.logicalKey = none) :
    let next := state.admit report true
    next.1 = .accepted report ∧
      next.2.canonical report.logicalKey = some report ∧
      next.2.receipts report.address = some ⟨report, report⟩ := by
  simp [admit, fresh, unknown]

/-- A compatible replacement returns the first citation and records a separate
physical receipt for the replacement. -/
public theorem admit_compatible (state : State Parent Name Producer Fact)
    (report canonical : Report Parent Name Producer Fact)
    (fresh : state.receipts report.address = none)
    (known : state.canonical report.logicalKey = some canonical) (agrees : canonical.fact = report.fact) :
    let next := state.admit report true
    next.1 = .accepted canonical ∧ next.2.canonical = state.canonical ∧
      next.2.receipts report.address = some ⟨report, canonical⟩ := by
  simp [admit, fresh, known, agrees]

/-- A different fact at the same logical key cannot replace an accepted report. -/
public theorem admit_fact_conflict (state : State Parent Name Producer Fact)
    (report canonical : Report Parent Name Producer Fact)
    (fresh : state.receipts report.address = none)
    (known : state.canonical report.logicalKey = some canonical) (disagrees : canonical.fact ≠ report.fact) :
    state.admit report true = (.conflict, state) := by
  simp [admit, fresh, known, disagrees]

/-- A canonical report is stored under its logical key and has its original
physical receipt. Each receipt links its exact addressed submission to the
canonical report for that same fact. -/
public def Valid (state : State Parent Name Producer Fact) : Prop :=
  (∀ key canonical, state.canonical key = some canonical →
    canonical.logicalKey = key ∧ state.receipts canonical.address = some ⟨canonical, canonical⟩) ∧
  ∀ address receipt, state.receipts address = some receipt →
    receipt.submitted.address = address ∧
      state.canonical receipt.submitted.logicalKey = some receipt.canonical ∧
      receipt.canonical.fact = receipt.submitted.fact

omit [DecidableEq Parent] [DecidableEq Name] [DecidableEq Producer] [DecidableEq Fact] in
public theorem valid_empty : (empty : State Parent Name Producer Fact).Valid := by
  simp [Valid, empty]

/-- Every previously accepted logical or physical observation stays readable. -/
public def Extends (before after : State Parent Name Producer Fact) : Prop :=
  (∀ key report, before.canonical key = some report → after.canonical key = some report) ∧
  ∀ key receipt, before.receipts key = some receipt → after.receipts key = some receipt

omit [DecidableEq Parent] [DecidableEq Name] [DecidableEq Producer] [DecidableEq Fact] in
public theorem Extends.trans {first middle last : State Parent Name Producer Fact}
    (left : first.Extends middle) (right : middle.Extends last) : first.Extends last :=
  ⟨fun key value known => right.1 key value (left.1 key value known),
    fun key value known => right.2 key value (left.2 key value known)⟩

/-- Guarded admission only adds previously absent observations. -/
public theorem admit_extends (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (authorized : Bool) :
    state.Extends (state.admit report authorized).2 := by
  have same : state.Extends state :=
    ⟨fun _ _ known => known, fun _ _ known => known⟩
  have keepReceipt (fresh : state.receipts report.address = none) (receipt : Receipt Parent Name Producer Fact)
      (key : Producer × Nat) (old : Receipt Parent Name Producer Fact) (known : state.receipts key = some old) :
      Function.update state.receipts report.address (some receipt) key = some old := by
    have different : key ≠ report.address := by
      rintro rfl
      simp [fresh] at known
    rwa [Function.update_of_ne different]
  cases prior : state.receipts report.address with
  | some receipt =>
    by_cases exactReport : receipt.submitted = report
    all_goals simpa [admit, prior, exactReport] using same
  | none =>
    cases authorized
    · simpa [admit, prior] using same
    · cases known : state.canonical report.logicalKey with
      | some canonical =>
        by_cases agrees : canonical.fact = report.fact
        · simp [admit, prior, known, agrees]
          exact ⟨fun _ _ old => old, keepReceipt prior _⟩
        · simpa [admit, prior, known, agrees] using same
      | none =>
        simp [admit, prior, known]
        refine ⟨?_, keepReceipt prior _⟩
        intro key old oldKnown
        have different : key ≠ report.logicalKey := by
          rintro rfl
          simp [known] at oldKnown
        change Function.update state.canonical report.logicalKey (some report) key = some old
        rwa [Function.update_of_ne different]

/-- Admission preserves the interpretation of both indexes and their common
citation. In particular, a held receipt cannot point at a later replacement. -/
public theorem admit_preserves_valid (state : State Parent Name Producer Fact)
    (report : Report Parent Name Producer Fact) (authorized : Bool) (valid : state.Valid) :
    (state.admit report authorized).2.Valid := by
  cases occupied : state.receipts report.address with
  | some prior =>
    by_cases exactReport : prior.submitted = report
    all_goals simpa [admit, occupied, exactReport] using valid
  | none =>
    cases authorized
    · simpa [admit, occupied] using valid
    · have extension := state.admit_extends report true
      cases recalled : state.canonical report.logicalKey with
      | some canonical =>
        by_cases agrees : canonical.fact = report.fact
        · simp only [admit, occupied, recalled, agrees, Bool.not_true, Bool.false_eq_true, ite_false,
            ite_true] at extension ⊢
          constructor
          · intro key original recorded
            obtain ⟨sameKey, firstReceipt⟩ := valid.1 key original recorded
            exact ⟨sameKey, extension.2 _ _ firstReceipt⟩
          · intro address receipt recorded
            change Function.update state.receipts report.address (some ⟨report, canonical⟩) address =
              some receipt at recorded
            by_cases same : address = report.address
            · subst address
              simp only [Function.update_self, Option.some.injEq] at recorded
              subst receipt
              exact ⟨rfl, recalled, agrees⟩
            · rw [Function.update_of_ne same] at recorded
              exact valid.2 address receipt recorded
        · simpa [admit, occupied, recalled, agrees] using valid
      | none =>
        simp only [admit, occupied, recalled, Bool.not_true, Bool.false_eq_true, ite_false]
          at extension ⊢
        constructor
        · intro key canonical recorded
          change Function.update state.canonical report.logicalKey (some report) key =
            some canonical at recorded
          by_cases same : key = report.logicalKey
          · subst key
            simp only [Function.update_self, Option.some.injEq] at recorded
            subst canonical
            exact ⟨rfl, Function.update_self _ _ _⟩
          · rw [Function.update_of_ne same] at recorded
            obtain ⟨sameKey, firstReceipt⟩ := valid.1 key canonical recorded
            exact ⟨sameKey, extension.2 _ _ firstReceipt⟩
        · intro address receipt recorded
          change Function.update state.receipts report.address (some ⟨report, report⟩) address =
            some receipt at recorded
          by_cases same : address = report.address
          · subst address
            simp only [Function.update_self, Option.some.injEq] at recorded
            subst receipt
            exact ⟨rfl, Function.update_self _ _ _, rfl⟩
          · rw [Function.update_of_ne same] at recorded
            obtain ⟨sameAddress, canonical, sameFact⟩ := valid.2 address receipt recorded
            exact ⟨sameAddress, extension.1 _ _ canonical, sameFact⟩

/-- An accepted reply cites the observed first report for its input fact.
The new receipt and the original receipt can both be recovered by address. -/
public theorem accepted_cites (state : State Parent Name Producer Fact)
    (report canonical : Report Parent Name Producer Fact) (authorized : Bool)
    (valid : state.Valid) (accepted : (state.admit report authorized).1 = .accepted canonical) :
    canonical.logicalKey = report.logicalKey ∧ canonical.fact = report.fact ∧
      (state.admit report authorized).2.canonical report.logicalKey = some canonical ∧
      (state.admit report authorized).2.receipts report.address = some ⟨report, canonical⟩ ∧
      (state.admit report authorized).2.receipts canonical.address = some ⟨canonical, canonical⟩ := by
  have receipt : (state.admit report authorized).2.receipts report.address = some ⟨report, canonical⟩ := by
    cases occupied : state.receipts report.address with
    | some prior =>
      by_cases exactReport : prior.submitted = report
      · have same : prior.canonical = canonical := by
          simpa [admit, occupied, exactReport] using accepted
        simpa [admit, occupied, exactReport, same] using
          show state.receipts report.address = some ⟨prior.submitted, prior.canonical⟩ from occupied
      · simp [admit, occupied, exactReport] at accepted
    | none =>
      cases authorized
      · simp [admit, occupied] at accepted
      · cases recalled : state.canonical report.logicalKey with
        | none =>
          have same : report = canonical := by simpa [admit, occupied, recalled] using accepted
          rw [← same]
          exact (state.admit_first report occupied recalled).2.2
        | some original =>
          by_cases agrees : original.fact = report.fact
          · have same : original = canonical := by simpa [admit, occupied, recalled, agrees] using accepted
            rw [← same]
            exact (state.admit_compatible report original occupied recalled agrees).2.2
          · simp [admit, occupied, recalled, agrees] at accepted
  have nextValid := state.admit_preserves_valid report authorized valid
  obtain ⟨_, observed, agrees⟩ := nextValid.2 _ _ receipt
  obtain ⟨sameKey, firstReceipt⟩ := nextValid.1 _ _ observed
  exact ⟨sameKey, agrees, observed, receipt, firstReceipt⟩

/-- A transition records one observation under the guard evaluated at that effect. -/
public inductive Step : State Parent Name Producer Fact → State Parent Name Producer Fact → Prop
  | admit (state : State Parent Name Producer Fact) (report : Report Parent Name Producer Fact)
      (authorized : Bool) : Step state (state.admit report authorized).2

/-- Later accepted or rejected reports preserve all earlier observations. The
guard can change along the history, for example when a producer is replaced. -/
public theorem extends_of_steps {before after : State Parent Name Producer Fact}
    (steps : Relation.ReflTransGen Step before after) : before.Extends after := by
  induction steps with
  | refl => exact ⟨fun _ _ known => known, fun _ _ known => known⟩
  | tail _ step ih =>
    cases step with
    | admit report authorized => exact ih.trans (admit_extends _ report authorized)

/-- Well-formed histories remain well-formed over any finite changes of
authority and reports. -/
public theorem valid_of_steps {before after : State Parent Name Producer Fact}
    (steps : Relation.ReflTransGen Step before after) (valid : before.Valid) : after.Valid := by
  induction steps with
  | refl => exact valid
  | tail _ step ih =>
    cases step with
    | admit report authorized => exact admit_preserves_valid _ report authorized ih

/-- A producer can recover its original receipt after a lost reply, even when
a replacement has already supplied other accepted events. -/
public theorem replay_after_replacement {before after : State Parent Name Producer Fact}
    (steps : Relation.ReflTransGen Step before after)
    (report canonical : Report Parent Name Producer Fact)
    (recorded : before.receipts report.address = some ⟨report, canonical⟩) :
    after.admit report false = (.accepted canonical, after) :=
  after.admit_exact_replay report canonical false ((extends_of_steps steps).2 _ _ recorded)

/-- A compatible replacement reuses the original realization key by submitting
the canonical evidence to the existing registration interface. Passing the
replacement's physical citation as the selected intent would conflict. -/
public theorem compatible_reuses_registration {Selection : Type*} [DecidableEq Selection]
    (state : State Parent Name Producer Fact)
    (registry : Hydra.Realization.Registration.State Parent Name Selection (Report Parent Name Producer Fact))
    (upper : Nat) (report canonical : Report Parent Name Producer Fact) (selection : Selection)
    (key : Hydra.Completion.Key)
    (fresh : state.receipts report.address = none)
    (known : state.canonical report.logicalKey = some canonical)
    (agrees : canonical.fact = report.fact)
    (valid : state.Valid)
    (different : canonical ≠ report)
    (registered : registry.bindings (canonical.intent selection).origin =
      some ⟨canonical.ordinal, canonical, key⟩) :
    (state.admit report true).1 = .accepted canonical ∧
      registry.ensure upper (canonical.intent selection) = (.registered key, registry) ∧
      registry.ensure upper (report.intent selection) = (.conflict, registry) := by
  refine ⟨(state.admit_compatible report canonical fresh known agrees).1,
    registry.ensure_replay upper (canonical.intent selection) key registered, ?_⟩
  have sameOrigin := (valid.1 _ _ known).1
  have sameIntentOrigin : (canonical.intent selection).origin = (report.intent selection).origin := by
    have sameParent := congrArg Prod.fst sameOrigin
    have sameName := congrArg Prod.snd sameOrigin
    change canonical.parent = report.parent at sameParent
    change canonical.name = report.name at sameName
    simp [Report.intent, sameParent, sameName]
  apply registry.ensure_conflict upper (report.intent selection) ⟨canonical.ordinal, canonical, key⟩
  · rwa [← sameIntentOrigin]
  · exact fun same => different same.2

end State

/-- An authorized replacement may start its journal at the same ordinal as
its predecessor. The physical receipts remain distinct and both return the
first citation. A new event from the old
producer is refused, and changing the parent at an occupied address conflicts. -/
public theorem replacement_example :
    let first : Report Nat (List String) Nat Nat := ⟨10, ["ci", "job"], 2, 0, 12⟩
    let replacement := { first with producer := 3 }
    let stale := { first with ordinal := 1 }
    let altered := { first with parent := 20 }
    let initial : State Nat (List String) Nat Nat := .empty
    let offered := initial.admit first true
    let moved := offered.2.admit replacement true
    moved.1 = .accepted first ∧
      (moved.2.admit first false).1 = .accepted first ∧
      (moved.2.admit replacement false).1 = .accepted first ∧
      (moved.2.admit stale false).1 = .unauthorized ∧
      (moved.2.admit altered true).1 = .conflict := by
  decide

end Hydra.Evaluation.ShardReportIdentity
