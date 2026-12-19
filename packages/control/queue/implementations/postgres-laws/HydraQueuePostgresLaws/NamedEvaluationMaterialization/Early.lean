module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Early
public import HydraQueuePostgres.NamedEvaluationMaterialization
public import HydraQueuePostgres.NamedEvaluationConsumer
public import HydraQueue.NamedEvaluationMaterialization.Codec
public import HydraRegistryPostgres.RealizationRegistration
public import HydraEvaluation.IetsJournal.Reader
import all HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
public import HydraQueuePostgresLaws.NamedEvaluationConsumer
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.Identity

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
  Hydra.WP Std.WP

open ReportMaterialization (observeJob)

open RealizationHandoff (SelectedIntent)

local notation "Config" => PostgresAdmission.Identity.Config

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

local notation "Token" => World

/-- The actual guarded registration returned this key. The checkpoint
operation immediately following it appends only for an empty predecessor. -/
public def Recorded (source writer : Tx) (c : Config) (rule : Rule) (g : Grant)
    (page : Page) (item : SelectedIntent) (key : Key) (needed : Bool) (s t : Token) : Prop :=
  ∃ v u, accept (ledger source writer c) (policy c rule) g (predecessor needed) page item.evidence s = .ok () v ∧
    ensure source c item v = .ok (.registered key) u ∧
    finish (ledger source writer c) (policy c rule) g (predecessor needed) page item.evidence u = .ok () t

section
set_option experimental.vcgen true

public theorem confirmed {source : Tx} {c item key a b}
    (ok : confirm source c item a = .ok key b) :
    ensure source c item a = .ok (.registered key) b := by
  apply Triple.of_ok ok
  unfold confirm
  vcgen
  grind

/-- An admitted child candidate has a confirmed receipt on the selected
intent, followed by exact first-row readback and retained enrollment. -/
public theorem delivered {source writer : Tx} {c rule render g} {id : JournalAuthority.Id}
    {route : Protected ε id} {a item child b}
    (ok : deliver source writer c rule render g route a = .ok (item, child) b) :
    ∃ work u observedPage v offer w page q needed x y p z,
      prepare source writer c rule g route a = .ok work u ∧
      Remote.pollFresh (IetsJournal.reader route.reader.reader) work.attempt work.source
        0 none 1 u = .ok (.ok observedPage) v ∧
      classify g rule render observedPage = .ok item ∧
      validateOffer c rule item v = .ok offer w ∧
      originalPage (ledger source writer c) (policy c rule) g observedPage item.evidence w = .ok page q ∧
      needsAppend source writer c rule g item page q = .ok needed x ∧
      Recorded source writer c rule g page item child.key needed x y ∧
      retained source writer c rule g page y = .ok (some p) z ∧
      child = ⟨child.key, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩ ∧
      PostgresAdmission.Identity.retain source writer c child
        ⟨.realization item, offer.id, offer.worker⟩ z = .ok () b := by
  apply Triple.of_ok ok
  unfold deliver Delivery.deliverM
  vcgen
  subst_vars
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (_, _) = (_, child))
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (by assumption : Option.isSome _ = true)
  have hret := (by assumption : retained source writer c rule g _ _ = EST.Out.ok _ _)
  rw [hp] at hret
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption, ⟨_, _, by assumption, confirmed (by assumption), by assumption⟩,
    hret, rfl, by assumption⟩

/-- Pair the original registered attempt with the protected endpoint,
selection and scoped checkpoint. A released grant remains readable. -/
public theorem prepared {source writer : Tx} {c rule g} {id : JournalAuthority.Id}
    {route : Protected ε id} {a work b}
    (ok : prepare source writer c rule g route a = .ok work b) :
    g.work = .ok work ∧
    ∃ endpoint item u scope request binding v pos,
      NamedEvaluationConsumer.Postgres.select #[.bound route] g.call g.assignment = .ok endpoint ∧
      PostgresAdmission.Identity.recover source writer c g.call a = .ok (some item) u ∧
      item.entry = .evaluation scope request binding work.attempt ∧
      verifySelections binding #[rule] = .ok () ∧
      (PostgresAdmission.Identity.port source writer c 1).check g.call u = .ok true v ∧
      cursor source writer c rule g v = .ok pos b := by
  apply Triple.of_ok ok
  unfold prepare prepareAgainst
  vcgen
  all_goals try (exfalso; grind)
  · grind
  · subst_vars
    exact ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by grind,
      by assumption, by unfold cursor; assumption⟩

end

/-- The checkpoint query on the source-bound ledger returned this
snapshot of the first ordinals. -/
public def Observed (source writer : Tx) (c : Config) (rule : Rule) (g : Grant)
    (count : Nat) (p : Position) (rows : Rows) (a b : Token) : Prop :=
  ∃ sql reply, statement (policy c rule) g 0 count = .ok sql ∧
    ledger source writer c sql true a = .ok reply b ∧ parse reply = .ok ⟨p, rows⟩

/-- The readback after a receipt includes the original bytes at every
observed ordinal, with matching grant, source and producer coordinates. -/
public theorem observed {source writer : Tx} {c rule g page a p b}
    (ok : retained source writer c rule g page a = .ok (some p) b) :
    ∃ work, g.work = .ok work ∧ page.attempt = work.attempt ∧ page.source = work.source ∧
      page.start = 0 ∧ page.reports.size ≤ p.next ∧
      Observed source writer c rule g page.reports.size p
        (page.reports.toList.map fun row => (row.ordinal, row.report.2.toUTF8)) a b := by
  unfold retained at ok
  obtain ⟨w, sql, reply, rows, decoded, _, _, valid, formed, ran, parsed, matched⟩ :=
    readback_iff.mp ok
  obtain ⟨attempt, binding, start, same, _, bound, _⟩ := Range.retained valid matched
  subst rows
  simp only [Range.after, Nat.zero_add] at bound formed
  exact ⟨w, decoded, attempt, binding, start, bound, sql, reply, formed, ran, parsed⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Early
